(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

type refusal = { r_file : string; r_library : string; r_segment : string; r_reason : string }

exception Load_refused of refusal

let refusal_text r =
  Printf.sprintf "Corrupted file \"%s\": library %s, segment %s: %s. Try to rebuild it."
    r.r_file r.r_library r.r_segment r.r_reason

(* One [Pp.str]: no break hint, so the refusal prints on one line. *)
let () = CErrors.register_handler (function
  | Load_refused r -> Some (Pp.str (refusal_text r))
  | _ -> None)

let is_load_refusal = function
  | Load_refused _ -> true
  | _ -> false

let text s = System.bounded_text ~escape:true CheckNames.text_bound s

let refuse ~file ~library ~segment reason =
  raise (Load_refused { r_file = file; r_library = text (Names.DirPath.to_string library);
                        r_segment = segment; r_reason = reason })
