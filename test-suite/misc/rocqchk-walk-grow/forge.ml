(* Give Grow.vo one of the shapes coqc refuses to write. Grow.v says which
   modules each shape changes:
     grow-pair      Gg's body: Grow := Fg A
     missing-chain  each Pk: G := Missing; for k > 0, Pk := P(k-1).F
   The file is rewritten in place. The helpers, and the value layouts they
   rely on, are those of misc/rocqchk_forge_lib.ml and of
   misc/rocqchk-walk-stop/forge.ml: a module_body's field 0 is its
   implementation wrapper, whose field 0 is Algebraic (tag 0) [expression]
   or FullStruct (the immediate 1), and its field 1 is its type, here
   NoFunctor (tag 0) [structure] or MoreFunctor (tag 1) [bound name; type;
   body]; an expression MENoFunctor (tag 0) [algebraic expression]; an
   algebraic expression MEident (tag 0) [module path] | MEapply (tag 1)
   [algebraic expression; module path]; a module path MPfile (tag 0)
   [dirpath] | MPdot (tag 2) [module path; label]. Each block is checked to
   have the expected shape before it is used.

   Command:
     forge.ml SHAPE GROW.vo *)

#use "./misc/rocqchk_forge_lib.ml";;

let dot mp label = block 2 [| mp; Obj.repr label |]

let expression what mb =
  let wrapper = field mb 0 in
  expect ~size:1 (what ^ "'s implementation wrapper") 0 wrapper;
  let impl = field wrapper 0 in
  expect ~size:1 (what ^ "'s implementation (Algebraic)") 0 impl;
  field impl 0

let no_functor what e =
  expect ~size:1 (what ^ " (MENoFunctor)") 0 e;
  field e 0

let ident what a =
  expect ~size:1 (what ^ " (MEident)") 0 a;
  field a 0

let apply what a =
  expect ~size:2 (what ^ " (MEapply)") 1 a;
  field a 0, field a 1

let me_no_functor a = block 0 [| a |]
let me_ident mp = block 0 [| mp |]
let me_apply head mp = block 1 [| head; mp |]

(* [struc] with the module [name]'s implementation made Algebraic [e]. *)
let set_expression struc name e = struc_update struc name (upd 0 (upd 0 (set 0 (block 0 [| e |]))))

(* [struc] with the alias [name] made an alias of [target]. *)
let alias struc name target =
  ignore (ident (name ^ "'s expression")
            (no_functor (name ^ "'s expression") (expression name (module_of struc name))));
  set_expression struc name (me_no_functor (me_ident target))

(* The structure of the body of the functor [name] of [struc], declared
   without a type: its implementation is FullStruct, and its type is
   MoreFunctor (one parameter) over NoFunctor [structure]. *)
let functor_struc struc name =
  let mb = module_of struc name in
  let i = impl_of mb in
  if is_block i || to_int i <> 1 then fail "%s's implementation is %s" name (impl_kind i);
  let ty = field mb 1 in
  expect ~size:3 (name ^ "'s type (MoreFunctor)") 1 ty;
  nofunctor (name ^ "'s body") (field ty 2)

let set_functor_struc struc name body = struc_update struc name (upd 0 (upd 1 (upd 2 (set 0 body))))

let set_sig_struc struc name s = struc_update struc name (upd 0 (upd 1 (set 0 s)))

let forge shape disk =
  let root = root_struc disk in
  (* The library's path, the root of A's, which RGrow's expression names. *)
  let _, a = apply "RGrow's expression" (no_functor "RGrow's expression" (expression "RGrow" (module_of root "RGrow"))) in
  expect ~size:2 "A's path (MPdot)" 2 a;
  let file = field a 0 in
  expect ~size:1 "the library's path (MPfile)" 0 file;
  let root =
    match shape with
    | "grow-pair" ->
      let body = functor_struc root "Gg" in
      ignore (ident "Gg's Grow" (no_functor "Gg's Grow" (expression "Grow" (module_of body "Grow"))));
      let body = set_expression body "Grow" (me_no_functor (me_apply (me_ident (dot file "Fg")) a)) in
      set_functor_struc root "Gg" body
    | "missing-chain" ->
      let root = ref root in
      for k = 0 to 30 do
        let name = Printf.sprintf "P%d" k in
        let i = impl_of (module_of !root name) in
        if is_block i || to_int i <> 1 then fail "%s's implementation is %s" name (impl_kind i);
        let s = alias (sig_struc !root name) "G" (dot file "Missing") in
        root := set_sig_struc !root name s;
        if k > 0 then
          root := set_expression !root name
              (me_no_functor (me_ident (dot (dot file (Printf.sprintf "P%d" (k - 1))) "F")))
      done;
      !root
    | _ -> fail "unknown shape %s" shape
  in
  say "forge: %s" shape;
  set_root_struc disk root;
  disk

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ shape; file ] -> rewrite_vo ~src:file ~dst:file [ "library", forge shape ]
  | _ ->
    prerr_endline "usage: forge.ml SHAPE GROW.vo";
    exit 2
