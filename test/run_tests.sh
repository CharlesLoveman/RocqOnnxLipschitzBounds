#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

CLI="_build/default/extraction/lipschitz_cli.exe"
if [ ! -x "$CLI" ]; then
  echo "ERROR: $CLI not found. Build first with: opam exec --switch=rocq-9.1.0-lipschitz -- dune build"
  exit 1
fi

echo "=== Generating test models ==="
python3 test/generate_test_models.py

check_exact() {
  local model="$1"
  local norm="$2"
  local expected="$3"
  local out
  out="$("$CLI" --norm "$norm" "$model")"
  echo "  [$norm] $model -> $out"
  if ! grep -q "Lipschitz bound: ${expected} (" <<< "$out"; then
    echo "FAIL: expected exact rational '${expected}', got: $out"
    exit 1
  fi
}

check_reject() {
  local model="$1"
  local desc="$2"
  set +e
  local out
  out="$("$CLI" --norm linf "$model" 2>&1)"
  local rc=$?
  set -e
  if [ "$rc" -eq 0 ]; then
    echo "FAIL: expected rejection for $model ($desc), but succeeded with: $out"
    exit 1
  fi
  echo "  [REJECT OK] $model ($desc) -> $(echo "$out" | head -n 1)"
}

echo ""
echo "=== Exact rational bound tests ==="
check_exact "test/models/mlp2_exact.onnx" linf "18"
check_exact "test/models/mlp2_exact.onnx" l1 "14"
check_exact "test/models/mlp2_alpha_beta_notrans.onnx" linf "12"
check_exact "test/models/mlp2_alpha_beta_notrans.onnx" l1 "9"
check_exact "test/models/residual_dag.onnx" linf "5/2"
check_exact "test/models/residual_dag.onnx" l1 "5/2"

echo ""
echo "=== Real PyTorch weights test (cartpole_opset23.onnx) ==="
CARTPOLE_OUT="$("$CLI" --norm both "test/models/cartpole_opset23.onnx")"
echo "$CARTPOLE_OUT"

python3 - "$CARTPOLE_OUT" <<'PY'
import re, sys, struct, random, subprocess

out = sys.argv[1]
m_inf = re.search(r"L_inf Lipschitz bound: (\d+)(?:/(\d+))?", out)
m_l1  = re.search(r"L_1 Lipschitz bound: (\d+)(?:/(\d+))?", out)
assert m_inf and m_l1, f"Could not parse bounds from:\n{out}"

L_inf = int(m_inf.group(1)) / int(m_inf.group(2) or 1)
L_1   = int(m_l1.group(1))  / int(m_l1.group(2)  or 1)

# Decode weights from cartpole_opset23.onnx using protoc
dec = subprocess.run(
    ["protoc", "--decode=onnx.ModelProto", "vendor/onnx-formalization/data/onnx.proto"],
    input=open("test/models/cartpole_opset23.onnx", "rb").read(),
    stdout=subprocess.PIPE, check=True
).stdout.decode("utf-8")

def extract_raw(name):
    import ast
    m = re.search(r'name:\s*"' + re.escape(name) + r'"\s*raw_data:\s*"((?:\\.|[^"\\])*)"', dec)
    assert m, f"Missing initializer {name}"
    raw = ast.literal_eval('b"' + m.group(1) + '"')
    return list(struct.unpack("<" + "f" * (len(raw) // 4), raw))

w0 = extract_raw("net.0.weight")  # 4x4, transB=1
b0 = extract_raw("net.0.bias")    # 4
w2 = extract_raw("net.2.weight")  # 2x4, transB=1
b2 = extract_raw("net.2.bias")    # 2

def eval_net(x):
    h = [max(0.0, sum(x[j] * w0[i*4 + j] for j in range(4)) + b0[i]) for i in range(4)]
    y = [sum(h[j] * w2[i*4 + j] for j in range(4)) + b2[i] for i in range(2)]
    return y

rng = random.Random(42)
max_ratio_inf = 0.0
max_ratio_l1 = 0.0
for _ in range(2000):
    x1 = [rng.uniform(-5.0, 5.0) for _ in range(4)]
    x2 = [rng.uniform(-5.0, 5.0) for _ in range(4)]
    y1, y2 = eval_net(x1), eval_net(x2)
    dx_inf = max(abs(a - b) for a, b in zip(x1, x2))
    dy_inf = max(abs(a - b) for a, b in zip(y1, y2))
    dx_l1  = sum(abs(a - b) for a, b in zip(x1, x2))
    dy_l1  = sum(abs(a - b) for a, b in zip(y1, y2))
    if dx_inf > 0:
        max_ratio_inf = max(max_ratio_inf, dy_inf / dx_inf)
    if dx_l1 > 0:
        max_ratio_l1 = max(max_ratio_l1, dy_l1 / dx_l1)

print(f"  Empirical max L_inf ratio: {max_ratio_inf:.6f} <= verified bound {L_inf:.6f}")
print(f"  Empirical max L_1   ratio: {max_ratio_l1:.6f} <= verified bound {L_1:.6f}")
assert max_ratio_inf <= L_inf + 1e-12, "Empirical L_inf exceeded bound!"
assert max_ratio_l1  <= L_1   + 1e-12, "Empirical L_1 exceeded bound!"
PY

echo ""
echo "=== Negative rejection tests ==="
check_reject "vendor/onnx-formalization/data/cartpole.onnx" "opset 9 (requires opset 23)"
check_reject "test/models/bad_sigmoid.onnx" "unsupported Sigmoid op"
check_reject "test/models/bad_bilinear_gemm.onnx" "non-affine Gemm (both A and B variable)"
check_reject "test/models/bad_nan_weight.onnx" "NaN float32 weight"

echo ""
echo "ALL TESTS PASSED!"
