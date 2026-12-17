(* Verified ONNX ReLU Neural Network Lipschitz Constant CLI
 *
 * By default, decodes binary `.onnx` protobuf files directly in OCaml via
 * `Onnx_binary_decoder` (using `pbrt`) into the extracted Rocq `modelProto`,
 * then invokes the formally verified `Rocq_lipschitz.lipschitz_model`.
 *
 * Pass `--protoc` to use the legacy `protoc --decode` + Rocq text-proto parser
 * path instead.
 *)

let default_proto_path () =
  let candidates = [
    "vendor/onnx-formalization/data/onnx.proto";
    Filename.concat (Filename.dirname Sys.executable_name)
      "../../../vendor/onnx-formalization/data/onnx.proto";
  ] in
  match List.find_opt Sys.file_exists candidates with
  | Some p -> p
  | None -> "vendor/onnx-formalization/data/onnx.proto"

let decode_via_protoc (protobuf_schema : string) (input_file : string)
  : (Rocq_lipschitz.modelProto, string) result =
  if not (Sys.file_exists protobuf_schema) then
    Error (Printf.sprintf "ONNX schema not found at: %s (pass --proto <path>)" protobuf_schema)
  else if not (Sys.file_exists input_file) then
    Error (Printf.sprintf "Input ONNX model not found at: %s" input_file)
  else
    let proto_dir = Filename.dirname protobuf_schema in
    let cmd =
      Printf.sprintf "protoc --decode=onnx.ModelProto -I %s %s < %s"
        (Filename.quote proto_dir)
        (Filename.quote protobuf_schema)
        (Filename.quote input_file)
    in
    Lipschitz_log.log "Decoding binary ONNX via protoc: %s" input_file;
    try
      let ic = Unix.open_process_in cmd in
      let text_proto = In_channel.input_all ic in
      match Unix.close_process_in ic with
      | Unix.WEXITED 0 ->
          Lipschitz_log.log "Decoded text proto (%d bytes); parsing into ModelProto..."
            (String.length text_proto);
          (match Rocq_lipschitz.onnx_converter_to_onnx_model text_proto with
           | Rocq_lipschitz.Error e -> Error ("ONNX parse error: " ^ e)
           | Rocq_lipschitz.Success raw_model ->
               Lipschitz_log.log "Normalizing raw_data initializer payloads...";
               (match Rocq_lipschitz.normalize_model_raw_data raw_model with
                | Rocq_lipschitz.Error e -> Error ("ONNX raw_data decode error: " ^ e)
                | Rocq_lipschitz.Success model -> Ok model))
      | Unix.WEXITED code ->
          Error (Printf.sprintf "protoc exited with status %d while decoding %s" code input_file)
      | Unix.WSIGNALED sig_num ->
          Error (Printf.sprintf "protoc killed by signal %d" sig_num)
      | Unix.WSTOPPED sig_num ->
          Error (Printf.sprintf "protoc stopped by signal %d" sig_num)
    with e ->
      Error (Printf.sprintf "Failed to run protoc: %s" (Printexc.to_string e))

(* Exact conversion from extracted Rocq positive / Z / Q to Zarith Z.t *)
let rec z_of_positive (p : Rocq_lipschitz.positive) : Z.t =
  match p with
  | Rocq_lipschitz.XH -> Z.one
  | Rocq_lipschitz.XO p' -> Z.shift_left (z_of_positive p') 1
  | Rocq_lipschitz.XI p' -> Z.succ (Z.shift_left (z_of_positive p') 1)

let z_of_coq_z (z : Rocq_lipschitz.z) : Z.t =
  match z with
  | Rocq_lipschitz.Z0 -> Z.zero
  | Rocq_lipschitz.Zpos p -> z_of_positive p
  | Rocq_lipschitz.Zneg p -> Z.neg (z_of_positive p)

let reduced_q (q : Rocq_lipschitz.q) : Z.t * Z.t =
  let n = z_of_coq_z q.qnum in
  let d = z_of_positive q.qden in
  let g = Z.gcd n d in
  (Z.divexact n g, Z.divexact d g)

let format_exact_rational (n : Z.t) (d : Z.t) : string =
  if Z.equal d Z.one then Z.to_string n
  else Printf.sprintf "%s/%s" (Z.to_string n) (Z.to_string d)

(* Exact decimal upper bound rounded up to [decimals] fractional digits *)
let format_decimal_upper_bound ?(decimals = 6) (n : Z.t) (d : Z.t) : string =
  let scale = Z.pow (Z.of_int 10) decimals in
  let scaled_num = Z.mul n scale in
  let ceil_val =
    if Z.geq scaled_num Z.zero then
      Z.div (Z.add scaled_num (Z.pred d)) d
    else
      Z.div scaled_num d
  in
  let int_part = Z.div ceil_val scale in
  let frac_part = Z.abs (Z.rem ceil_val scale) in
  let frac_str = Z.to_string frac_part in
  let pad = String.make (max 0 (decimals - String.length frac_str)) '0' in
  Printf.sprintf "%s.%s%s" (Z.to_string int_part) pad frac_str

type norm_choice = NormLInf | NormL1 | NormBoth

let usage () =
  Printf.eprintf
    "Usage: %s [-v|--verbose] [--norm linf|l1|both] [--protoc] [--proto <path/to/onnx.proto>] <model.onnx>\n"
    Sys.argv.(0);
  Printf.eprintf "Computes a Rocq-verified upper bound on the Lipschitz constant of a ReLU ONNX network.\n"

let parse_args () =
  let norm = ref NormBoth in
  let proto = ref None in
  let model = ref None in
  let verbose = ref false in
  let use_protoc = ref false in
  let i = ref 1 in
  let n = Array.length Sys.argv in
  while !i < n do
    match Sys.argv.(!i) with
    | "-h" | "--help" ->
        usage ();
        exit 0
    | "-v" | "--verbose" ->
        verbose := true;
        i := !i + 1
    | "--protoc" ->
        use_protoc := true;
        i := !i + 1
    | "--norm" ->
        if !i + 1 >= n then (usage (); exit 2);
        (match String.lowercase_ascii Sys.argv.(!i + 1) with
         | "linf" | "inf" | "l_inf" -> norm := NormLInf
         | "l1" | "1" | "l_1" -> norm := NormL1
         | "both" -> norm := NormBoth
         | other ->
             Printf.eprintf "Error: unknown norm '%s' (expected linf, l1, or both)\n" other;
             exit 2);
        i := !i + 2
    | "--proto" ->
        if !i + 1 >= n then (usage (); exit 2);
        proto := Some Sys.argv.(!i + 1);
        i := !i + 2
    | arg when String.length arg > 0 && arg.[0] = '-' ->
        Printf.eprintf "Error: unknown option '%s'\n" arg;
        usage ();
        exit 2
    | arg ->
        (match !model with
         | None -> model := Some arg
         | Some _ ->
             Printf.eprintf "Error: unexpected extra argument '%s'\n" arg;
             usage ();
             exit 2);
        i := !i + 1
  done;
  match !model with
  | None ->
      usage ();
      exit 2
  | Some m ->
      let p = match !proto with Some p -> p | None -> default_proto_path () in
      (!verbose, !use_protoc, !norm, p, m)

let run_one (label : string) (nk : Rocq_lipschitz.norm_kind) (model : Rocq_lipschitz.modelProto) : bool =
  Lipschitz_log.log "=== Computing %s Lipschitz bound ===" label;
  match Rocq_lipschitz.lipschitz_model nk model with
  | Rocq_lipschitz.Success q ->
      let (num, den) = reduced_q q in
      Lipschitz_log.log "Finished %s bound." label;
      Printf.printf "%s Lipschitz bound: %s (<= %s)\n%!"
        label
        (format_exact_rational num den)
        (format_decimal_upper_bound ~decimals:6 num den);
      true
  | Rocq_lipschitz.Error msg ->
      Printf.eprintf "%s Error: %s\n%!" label msg;
      false

let () =
  let (verbose, use_protoc, norm_choice, proto_path, model_path) = parse_args () in
  Lipschitz_log.verbose := verbose;
  Lipschitz_log.reset_timer ();
  let decoded =
    if use_protoc then decode_via_protoc proto_path model_path
    else Onnx_binary_decoder.decode_file model_path
  in
  match decoded with
  | Error msg ->
      Printf.eprintf "Error: %s\n%!" msg;
      exit 1
  | Ok model ->
      let ok =
        match norm_choice with
        | NormLInf -> run_one "L_inf" Rocq_lipschitz.LInf model
        | NormL1 -> run_one "L_1" Rocq_lipschitz.L1 model
        | NormBoth ->
            let ok1 = run_one "L_inf" Rocq_lipschitz.LInf model in
            let ok2 = run_one "L_1" Rocq_lipschitz.L1 model in
            ok1 && ok2
      in
      Lipschitz_log.log "Done.";
      if not ok then exit 1
