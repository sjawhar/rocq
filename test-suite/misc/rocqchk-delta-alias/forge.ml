(* Replace a declaration in B by an incompatible declaration from another
   compiled copy of the same logical library, while retaining the target's
   resolver that aliases B's declaration to A's. *)

#use "./misc/vo_rewrite.ml";;

let find_declaration expected_tag kind module_body name =
  let body = find_field name (structure_of_module module_body) in
  if Obj.is_int body || Obj.tag body <> expected_tag || Obj.size body <> 1 then
    failwith (name ^ " is not " ^ kind);
  body

let root_module data =
  let disk = Obj.repr (Marshal.from_string data 0) in
  disk, structure_of_module (field (field disk 0) 1)

let module_from root name =
  let body = find_field name root in
  if Obj.is_int body || Obj.tag body <> 3 || Obj.size body <> 1 then
    failwith (name ^ " is not a module");
  field body 0

let poison_library mode data donor_data =
  let disk, root = root_module data in
  let _, donor_root = root_module donor_data in
  let name, tag, kind = match mode with
    | "constant" -> "x", 0, "a constant"
    | "inductive" -> "inhabited", 1, "an inductive"
    | _ -> failwith "expected mutation kind constant or inductive"
  in
  let target = find_declaration tag kind (module_from root "B") name in
  let donor = find_declaration tag kind (module_from donor_root "B") name in
  Obj.set_field target 0 (field donor 0);
  Marshal.to_string (Obj.obj disk) []

let library_data file =
  let input = open_in_bin file in
  let segments = read_segments input in
  let rec find i =
    if i = Array.length segments then failwith "missing library segment"
    else if String.equal segments.(i).name "library" then segments.(i)
    else find (i + 1)
  in
  let segment = find 0 in
  LargeFile.seek_in input segment.pos;
  let data = really_input_string input (Int64.to_int segment.len) in
  close_in input;
  data

let () =
  let file = Sys.argv.(1) in
  let donor_data = library_data Sys.argv.(2) in
  let mode = Sys.argv.(3) in
  rewrite_library file (fun data -> poison_library mode data donor_data)
