(* Progress logging helper used by both lipschitz_cli and extracted Rocq code. *)

let verbose = ref false
let start_time = ref (Unix.gettimeofday ())

let reset_timer () =
  start_time := Unix.gettimeofday ()

let log fmt =
  Printf.ksprintf (fun msg ->
    if !verbose then
      let elapsed = Unix.gettimeofday () -. !start_time in
      Printf.eprintf "[%7.3fs] %s\n%!" elapsed msg
  ) fmt

let trace_step (msg : string) (f : unit -> 'a) : 'a =
  if !verbose then log "%s" msg;
  f ()
