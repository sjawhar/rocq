(* Rewrite Attack.vo in place so that one name of a stored term of an
   inductive block gets the user part of another declaration and keeps its
   canonical part. Run from test-suite as ocaml forge.ml MODE Attack.vo, where
   MODE is
   - user_lc: the Const g of K's type in T's mind_user_lc gets the user part
     A.g (g O is True, A.g O is False);
   - nf_lc: the same Const in T's mind_nf_lc, and True becomes False in boom's
     type and in its return clause, so that boom is a closed proof of False if
     the name is read by its user part;
   - record: the Const g of the type of R's field f gets the user part A.g,
     and True becomes False in the type of boom_r := (Build_R I).(f), so that
     boom_r is a closed proof of False if the field type is read by its user
     part;
   - inductive, construct: the Ind T, the Construct O of K's type in T's
     mind_nf_lc gets the user part False;
   - params_ctxt, arity_ctxt, user_arity: the Const g of the type of P's
     parameter in that slot gets the user part A.g;
   - case, proj: the match on O, the projection (Build_R I).(f) of KP's type
     in P's mind_nf_lc gets the user part False for its inductive. *)

#use "./misc/vo_rewrite.ml";;

let modes =
  [ "user_lc"; "nf_lc"; "record"; "inductive"; "construct"; "params_ctxt";
    "arity_ctxt"; "user_arity"; "case"; "proj" ]

let usage = "usage: ocaml forge.ml (" ^ String.concat "|" modes ^ ") Attack.vo"

(* [o] with field [i] mapped by [f], copied only when it changes: terms are
   hash-consed, so a node may also belong to a term that must stay as it is. *)
let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o = Obj.dup o in
    Obj.set_field o i y;
    o
  end

let map_fields f a =
  let r = ref a in
  for i = 0 to Obj.size a - 1 do r := upd i f !r done;
  !r

(* A rel_context, here a list of LocalAssum [| name; type |]. *)
let rec map_context f l =
  if Obj.is_int l then l else l |> upd 0 (upd 1 f) |> upd 1 (map_context f)

(* [c] with each Const (tag 10), Ind (11), Construct (12), Case (13) and Proj
   (16) node [n] replaced by [named n], after its subterms. The terms mapped
   here have no other nodes than these and Rel (0), Sort (4), Prod (6),
   Lambda (7) and App (9). A Case is [| info; instance; params; ((names,
   return clause), relevance); invert; scrutinee; branches |], a Proj
   [| projection; relevance; term |]. *)
let rec map_names named c =
  let m = map_names named in
  match Obj.tag c with
  | 0 | 4 -> c
  | 6 | 7 -> c |> upd 1 m |> upd 2 m
  | 9 -> c |> upd 0 m |> upd 1 (map_fields m)
  | 10 | 11 | 12 -> named c
  | 13 ->
    named
      (c |> upd 2 (map_fields m) |> upd 3 (upd 0 (upd 1 m)) |> upd 5 m
       |> upd 6 (map_fields (upd 1 m)))
  | 16 -> named (upd 2 m c)
  | t -> failwith (Printf.sprintf "unexpected term with tag %d" t)

let names c =
  let acc = ref [] in
  ignore (map_names (fun n -> acc := n :: !acc; n) c);
  !acc

(* A constant or inductive name is Same [| kn |] (tag 0) or
   Dual [| user; canonical |] (tag 1); a kn is [| modpath; label; hash |]. *)
let user name = field name 0
let canonical name = field name (Obj.size name - 1)
let label kn : string = Obj.obj (field kn 1)

(* The name of a node is its field 0, [depth] times over: Const
   [| (name, _) |], Ind [| ((name, _), _) |], Construct [| (((name, _), _), _) |],
   Case [| case_info ((name, _), ...); ... |], Proj
   [| projection (((name, _), _, _), _); ... |]. *)
let depth n =
  match Obj.tag n with
  | 10 -> 2
  | 11 | 13 -> 3
  | 12 | 16 -> 4
  | t -> failwith (Printf.sprintf "no name in a node with tag %d" t)

let name n =
  let rec go d o = if d = 0 then o else go (d - 1) (field o 0) in
  go (depth n) n

(* The node [n] with the user part [u] and its own canonical part. *)
let with_user u n =
  let rec go d o =
    if d > 0 then upd 0 (go (d - 1)) o
    else begin
      let dual = Obj.new_block 1 2 in
      Obj.set_field dual 0 u;
      Obj.set_field dual 1 (canonical o);
      dual
    end
  in
  go (depth n) n

let forge_library mode data =
  let disk = Obj.repr (Marshal.from_string data 0) in
  let root = structure_of_module (field (field disk 0) 1) in
  (* SFBconst [| constant_body |], whose field 2 is Def [| body |] (tag 1)
     and field 3 the type; SFBmind [| mutual_inductive_body |], whose field 0
     is the packets and field 6 mind_params_ctxt *)
  let constant l = field (find_field l root) 0 in
  let mutual l = field (find_field l root) 0 in
  let packet l = field (field (mutual l) 0) 0 in
  let ref_Ag = names (field (field (constant "ref_Ag") 2) 0) in
  let find tag l = List.find (fun n -> Obj.tag n = tag && label (user (name n)) = l) ref_Ag in
  let a_g = find 10 "g" and false_ind = find 11 "False" in
  let forged = ref 0 in
  (* each node of tag [tag] whose name is labelled [l] gets the user part of
     the name of [by] *)
  let reuser tag l by =
    map_names (fun n ->
        if Obj.tag n <> tag || label (user (name n)) <> l then n
        else (incr forged; with_user (user (name by)) n))
  in
  let trues = ref 0 in
  let to_false =
    map_names (fun n ->
        if Obj.tag n = 11 && label (user (name n)) = "True" then (incr trues; false_ind) else n)
  in
  (* field [i] of [o], an array of one entry or Def [| body |], with its only
     field mapped by [f] *)
  let map_sole_entry i o f = let a = field o i in Obj.set_field a 0 (f (field a 0)) in
  (* an entry of mind_nf_lc, (context, conclusion), mapped by [f] *)
  let nf f entry = entry |> upd 0 (map_context f) |> upd 1 f in
  (* a packet's field 1 is mind_arity_ctxt, 3 mind_user_arity, 4 mind_record,
     6 mind_user_lc and 10 mind_nf_lc *)
  let t = packet "T" and p = packet "P" in
  begin match mode with
  | "user_lc" -> map_sole_entry 6 t (reuser 10 "g" a_g)
  | "nf_lc" ->
    map_sole_entry 10 t (nf (reuser 10 "g" a_g));
    let boom = constant "boom" in
    Obj.set_field boom 3 (to_false (field boom 3));
    map_sole_entry 2 boom to_false;
    if !trues <> 2 then failwith "expected True in boom's type and return clause"
  | "record" ->
    (* R's mind_record is PrimRecord [| id; projections; relevances; tys; has_eta |] *)
    let record = field (packet "R") 4 in
    if Obj.is_int record then failwith "R is not a primitive record";
    map_sole_entry 3 record (reuser 10 "g" a_g);
    let boom = constant "boom_r" in
    Obj.set_field boom 3 (to_false (field boom 3));
    if !trues <> 1 then failwith "expected True as boom_r's type"
  | "inductive" -> map_sole_entry 10 t (nf (reuser 11 "T" false_ind))
  | "construct" -> map_sole_entry 10 t (nf (reuser 12 "nat" false_ind))
  | "params_ctxt" ->
    let mib = mutual "P" in
    Obj.set_field mib 6 (map_context (reuser 10 "g" a_g) (field mib 6))
  | "arity_ctxt" -> Obj.set_field p 1 (map_context (reuser 10 "g" a_g) (field p 1))
  | "user_arity" -> Obj.set_field p 3 (reuser 10 "g" a_g (field p 3))
  | "case" -> map_sole_entry 10 p (nf (reuser 13 "nat" false_ind))
  | "proj" -> map_sole_entry 10 p (nf (reuser 16 "R" false_ind))
  | _ -> failwith usage
  end;
  if !forged <> 1 then failwith "expected one name to forge";
  Marshal.to_string (Obj.obj disk) []

let () =
  match Sys.argv with
  | [| _; mode; file |] when List.mem mode modes -> rewrite_library file (forge_library mode)
  | _ -> failwith usage
