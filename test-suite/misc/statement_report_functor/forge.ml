(* Give Emp.vo the empty input of row E2 of misc/statement_report_functor.sh:
   the body of the sealed functor FTh, which declares Axiom a and
   Definition q := a in the honest Emp.v, loses its field q. FTh's type,
   ST, still declares q, and so does the type of FThZ := FTh Z, so the
   statement e2 := FThZ.q still names a declaration of the environment, and
   the body that FThZ applies holds no field q. coqc never writes such a
   functor; an admitted library can hold one, since rocqchk does not check
   it. The file is rewritten in place.

   The helpers, and the value layouts they rely on, are those of
   misc/rocqchk_forge_lib.ml. This file adds checker/values.ml's layouts of
   a module's implementation: Algebraic (tag 0) [expression], which FThZ
   has, and Struct (tag 1) [delta resolver; structure], which FTh has, the
   structure being the functor's body. Each block is checked to have the
   expected shape before it is used.

   Command:
     forge.ml EMP.vo *)

#use "./misc/rocqchk_forge_lib.ml";;

(* [struc] without its field [name], which it must hold exactly once. Only
   the list cells in front of that field are copied. *)
let rec without struc name =
  if Obj.is_int struc then fail "no field %s" name
  else
    let item = field struc 0 and rest = field struc 1 in
    if String.equal (item_label item) name then begin
      if List.exists (fun it -> String.equal (item_label it) name) (list_of rest) then
        fail "two fields %s" name;
      rest
    end
    else block 0 [| item; without rest name |]

let forge disk =
  let root = root_struc disk in
  let app = impl_of (module_of root "FThZ") in
  if not (is_block app) || tag app <> 0 then
    fail "FThZ's implementation is %s, not Algebraic" (impl_kind app);
  let impl = impl_of (module_of root "FTh") in
  expect ~size:2 "FTh's implementation (Struct)" 1 impl;
  ignore (constant_of (field impl 1) "q");
  (* The fields 0 of SFBmodule, of module_body and of the implementation
     wrapper, then the structure, field 1 of Struct. *)
  let root =
    struc_update root "FTh" (upd 0 (upd 0 (upd 0 (fun i -> set 1 (without (field i 1) "q") i))))
  in
  say "forge: the body of FTh has no field q";
  set_root_struc disk root;
  disk

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ file ] -> rewrite_vo ~src:file ~dst:file [ "library", forge ]
  | _ ->
    prerr_endline "usage: forge.ml EMP.vo";
    exit 2
