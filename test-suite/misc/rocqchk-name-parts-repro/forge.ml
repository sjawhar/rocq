(* Untrusted .vo forger for rocqchk_name_parts_repro.sh (cases U1..U5b).
   Uses only the OCaml standard library. Value layouts match checker/values.ml
   at upstream rocq-prover/rocq 616a69b9430a8949f850fd4f1caed28e41cae9f4:

   - library segment: (compiled_library, _, _); compiled_library field 1 is
     root module_body;
   - opaques segment: array of option ((constr * delayed_universes) * bool);
   - module_body: [| when_mod_body; sign; opt mexpr; modbody_resolver |];
   - signature: NoFunctor (tag 0) [| struc |] | MoreFunctor (tag 1) [| uid; mtb; sign |];
   - structure: list of (label, sfb); sfb tags: 0 const, 1 mind, 2 rules,
     3 module, 4 modtype;
   - constant_body: 10 fields; field 2 is const_body (Undef 0 | Def 1 [| constr |] |
     OpaqueDef 2 [| opaque |] | ...), field 3 is const_type;
   - opaque: tag 0 [| subst list; cooking_info list; dp; handle_int |];
   - SFBmind (tag 1) [| mutual_inductive_body |]; its field 0 is the packet
     array; one_inductive_body has 19 fields, field 6 is mind_user_lc
     (constr array), field 10 is mind_nf_lc ((rel_context * constr) array);
   - constr: Const is tag 10 [| (cst, instance) |], Ind is tag 11
     [| ((mind, int), instance) |];
   - cst (and mind): Same (tag 0) [| kn |] | Dual (tag 1) [| user_kn; canonical_kn |];
   - kn: [| mp; label; refhash |];
   - delta_resolver: [| root_mp; mmap; kmap; imap |], where kmap is
     Int.Map (by refhash) of KerName.Map of KerName.t. *)

let fail fmt = Printf.ksprintf failwith fmt
let say fmt = Printf.ksprintf (fun s -> print_string s; print_newline ()) fmt

(* {1 .vo segment I/O} *)

type segment = {
  name : string;
  pos : int64;
  len : int64;
  hash : string;
}

let input_int64 ch =
  let rec go i accu =
    if i = 0 then accu
    else
      go (i - 1)
        (Int64.logor (Int64.shift_left accu 8)
           (Int64.of_int (input_byte ch)))
  in
  go 8 0L

let output_int64 ch n =
  for shift = 7 downto 0 do
    output_byte ch
      (Int64.to_int (Int64.logand 255L (Int64.shift_right_logical n (8 * shift))))
  done

let read_segments ch =
  seek_in ch 8;
  let summary_pos = input_int64 ch in
  LargeFile.seek_in ch summary_pos;
  let n = input_binary_int ch in
  Array.init n (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let hash = really_input_string ch 16 in
      { name; pos; len; hash })

let read_vo file =
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment.name, really_input_string input (Int64.to_int segment.len))
      segments
  in
  close_in input;
  header, segments, contents

let write_vo file header contents =
  let temporary = file ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (name, data) ->
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name; pos; len = Int64.of_int (String.length data); hash })
      contents
  in
  let summary_pos = LargeFile.pos_out output in
  output_binary_int output (Array.length rewritten);
  Array.iter
    (fun segment ->
      output_binary_int output (String.length segment.name);
      output_string output segment.name;
      output_int64 output segment.pos;
      output_int64 output segment.len;
      output_string output segment.hash)
    rewritten;
  LargeFile.seek_out output 8L;
  output_int64 output summary_pos;
  close_out output;
  Sys.rename temporary file;
  rewritten

let segment_value file seg_name =
  let _, _, contents = read_vo file in
  match Array.find_opt (fun (n, _) -> String.equal n seg_name) contents with
  | Some (_, data) -> Obj.repr (Marshal.from_string data 0)
  | None -> fail "%s has no %s segment" file seg_name

let rewrite_vo ~src ~dst edits =
  let header, _, contents = read_vo src in
  List.iter
    (fun (name, _) ->
      if not (Array.exists (fun (n, _) -> String.equal n name) contents) then
        fail "%s has no %s segment" src name)
    edits;
  let contents =
    Array.map
      (fun (name, data) ->
        match List.assoc_opt name edits with
        | None -> name, data
        | Some edit ->
          let value = edit (Obj.repr (Marshal.from_string data 0)) in
          name, Marshal.to_string (Obj.obj value) [])
      contents
  in
  ignore (write_vo dst header contents)

(* {1 Obj helpers} *)

let field = Obj.field
let tag = Obj.tag
let size = Obj.size
let is_block o = not (Obj.is_int o)
let to_str (o : Obj.t) : string = Obj.obj o
let to_int (o : Obj.t) : int = Obj.obj o
let empty = Obj.repr 0

let block t fields =
  let b = Obj.new_block t (Array.length fields) in
  Array.iteri (fun i v -> Obj.set_field b i v) fields;
  b

let expect ?size what t o =
  if Obj.is_int o || tag o <> t then
    fail "%s: expected block tag %d, found %s" what t
      (if Obj.is_int o then Printf.sprintf "int %d" (to_int o)
       else Printf.sprintf "tag %d" (tag o));
  match size with
  | Some s when Obj.size o <> s ->
    fail "%s: expected %d fields, found %d" what s (Obj.size o)
  | _ -> ()

let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o' = Obj.dup o in
    Obj.set_field o' i y;
    o'
  end

let set i v o = upd i (fun _ -> v) o

let map_array f a =
  let res = ref a in
  for i = 0 to size a - 1 do
    let x = field a i in
    let y = f x in
    if y != x then begin
      if !res == a then res := Obj.dup a;
      Obj.set_field !res i y
    end
  done;
  !res

let rec list_of o = if Obj.is_int o then [] else field o 0 :: list_of (field o 1)

let rec map_list f l =
  if Obj.is_int l then l
  else
    let hd = field l 0 and tl = field l 1 in
    let hd' = f hd and tl' = map_list f tl in
    if hd' == hd && tl' == tl then l else block 0 [| hd'; tl' |]

(* {1 Names} *)

let dp_to_string dp = String.concat "." (List.rev_map to_str (list_of dp))

let rec dp_compare a b =
  if a == b then 0
  else match Obj.is_int a, Obj.is_int b with
  | true, true -> 0
  | true, false -> -1
  | false, true -> 1
  | false, false ->
    let c = String.compare (to_str (field a 0)) (to_str (field b 0)) in
    if c <> 0 then c else dp_compare (field a 1) (field b 1)

let mbid_compare a b =
  if a == b then 0
  else
    let c = Int.compare (to_int (field a 0)) (to_int (field b 0)) in
    if c <> 0 then c
    else
      let c = String.compare (to_str (field a 1)) (to_str (field b 1)) in
      if c <> 0 then c else dp_compare (field a 2) (field b 2)

let rec mp_compare a b =
  if a == b then 0
  else match tag a, tag b with
  | 0, 0 -> dp_compare (field a 0) (field b 0)
  | 1, 1 -> mbid_compare (field a 0) (field b 0)
  | 2, 2 ->
    let c = String.compare (to_str (field a 1)) (to_str (field b 1)) in
    if c <> 0 then c else mp_compare (field a 0) (field b 0)
  | ta, tb -> Int.compare ta tb

let rec mp_to_string mp =
  match tag mp with
  | 0 -> dp_to_string (field mp 0)
  | 1 ->
    let mbid = field mp 0 in
    Printf.sprintf "<%s#%d>" (to_str (field mbid 1)) (to_int (field mbid 0))
  | 2 -> mp_to_string (field mp 0) ^ "." ^ to_str (field mp 1)
  | t -> fail "module path with tag %d" t

let kn_mp kn = field kn 0
let kn_label kn = to_str (field kn 1)
let kn_hash kn = to_int (field kn 2)
let kn_to_string kn = mp_to_string (kn_mp kn) ^ "." ^ kn_label kn

let kn_compare a b =
  if a == b then 0
  else
    let c = String.compare (kn_label a) (kn_label b) in
    if c <> 0 then c else mp_compare (kn_mp a) (kn_mp b)

let kn_equal a b = kn_compare a b = 0

let cst_user c = field c 0
let dual user canonical = block 1 [| user; canonical |]
let mp_is_dot name mp = is_block mp && tag mp = 2 && String.equal (to_str (field mp 1)) name

(* {1 Terms} *)

(* Rebuild [c], replacing each Const (tag 10) or Ind (tag 11) node [n] for
   which [leaf n] is [Some n']. *)
let rec map_leaves leaf c =
  if Obj.is_int c then c
  else
    let m = map_leaves leaf in
    match tag c with
    | 5 -> c |> upd 0 m |> upd 2 m (* Cast *)
    | 6 | 7 -> c |> upd 1 m |> upd 2 m (* Prod, Lambda *)
    | 8 -> c |> upd 1 m |> upd 2 m |> upd 3 m (* LetIn *)
    | 9 -> c |> upd 0 m |> upd 1 (map_array m) (* App *)
    | 10 | 11 -> (* Const, Ind *)
      (match leaf c with Some c' -> c' | None -> c)
    | 13 -> (* Case *)
      c
      |> upd 2 (map_array m)
      |> upd 3 (upd 0 (upd 1 m))
      |> upd 4 (fun iv -> if Obj.is_int iv then iv else upd 0 (map_array m) iv)
      |> upd 5 m
      |> upd 6 (map_array (upd 1 m))
    | 14 | 15 -> (* Fix, CoFix *)
      upd 0 (upd 1 (fun prec -> prec |> upd 1 (map_array m) |> upd 2 (map_array m))) c
    | 16 -> upd 2 m c (* Proj *)
    | 20 -> c |> upd 1 (map_array m) |> upd 2 m |> upd 3 m (* Array *)
    | _ -> c

(* Rebuild [c], replacing the (cst, instance) pair [p] of each Const node for
   which [fc p] is [Some p']. *)
let map_constr fc c =
  map_leaves
    (fun n -> if tag n <> 10 then None else Option.map (fun p -> block 10 [| p |]) (fc (field n 0)))
    c

let constr_constants c =
  let acc = ref [] in
  ignore (map_constr (fun p -> acc := field p 0 :: !acc; None) c);
  List.rev !acc

let cb_constants cb =
  let ty_cs = constr_constants (field cb 3) in
  let body = field cb 2 in
  let bd_cs =
    if is_block body && tag body = 1 then constr_constants (field body 0) else []
  in
  ty_cs @ bd_cs

(* Replace the [target_occ]-th (1-based) Const leaf whose user name equals [user]
   with [Dual (user, canonical)], leaving all other occurrences untouched. *)
let retarget_occ ~target_occ ~user ~canonical term =
  let seen = ref 0 in
  let forged = ref 0 in
  let term' =
    map_constr
      (fun p ->
        let c = field p 0 in
        if kn_equal (cst_user c) user then begin
          incr seen;
          if !seen = target_occ then begin
            incr forged;
            Some (block 0 [| dual (cst_user c) canonical; field p 1 |])
          end
          else None
        end
        else None)
      term
  in
  if !forged <> 1 then
    fail "expected to forge occurrence %d of %s (saw %d occurrences, forged %d)"
      target_occ (kn_to_string user) !seen !forged;
  term', !seen

(* {1 Modules and structures} *)

let item_label item = to_str (field item 0)
let item_field item = field item 1

let struc_find struc name =
  match List.find_opt (fun it -> String.equal (item_label it) name) (list_of struc) with
  | Some it -> item_field it
  | None -> fail "no field %s" name

let struc_has struc name =
  List.exists (fun it -> String.equal (item_label it) name) (list_of struc)

let struc_update struc name f =
  let found = ref false in
  let struc =
    map_list
      (fun it ->
        if String.equal (item_label it) name then begin
          found := true;
          upd 1 f it
        end
        else it)
      struc
  in
  if not !found then fail "no field %s" name;
  struc

let nofunctor what sign =
  expect ~size:1 (what ^ "'s signature (NoFunctor)") 0 sign;
  field sign 0

let module_of struc name =
  let sfb = struc_find struc name in
  expect ~size:1 ("field " ^ name ^ " (module)") 3 sfb;
  field sfb 0

let sig_struc struc name = nofunctor ("module " ^ name) (field (module_of struc name) 1)

let constant_of struc name =
  let sfb = struc_find struc name in
  expect ~size:1 ("field " ^ name ^ " (constant)") 0 sfb;
  let cb = field sfb 0 in
  expect ~size:10 (name ^ "'s constant_body") 0 cb;
  cb

let find_kn_in_list csts ~label ~in_mp =
  match
    List.find_opt
      (fun c ->
        let u = cst_user c in
        String.equal (kn_label u) label && in_mp (kn_mp u))
      csts
  with
  | Some c -> cst_user c
  | None -> fail "no constant labelled %s found" label

let find_kn struc ~label ~in_mp =
  let found = ref None in
  List.iter
    (fun it ->
      let sfb = item_field it in
      if Option.is_none !found && is_block sfb && tag sfb = 0 then
        List.iter
          (fun c ->
            let u = cst_user c in
            if Option.is_none !found && String.equal (kn_label u) label && in_mp (kn_mp u)
            then found := Some u)
          (cb_constants (field sfb 0)))
    (list_of struc);
  match !found with
  | Some kn -> kn
  | None -> fail "no constant labelled %s mentioned in structure" label

let root_module disk = field (field disk 0) 1

let root_struc disk =
  nofunctor "library root" (field (root_module disk) 1)

let upd_root_module f disk = upd 0 (upd 1 f) disk

let upd_root_struc f disk =
  upd_root_module
    (upd 1 (fun sign ->
         expect ~size:1 "library root signature (NoFunctor)" 0 sign;
         upd 0 f sign))
    disk

(* {1 Delta resolver maps (OCaml stdlib Map AVL)} *)

let height m = if Obj.is_int m then 0 else to_int (field m 4)

let create l k d r =
  let hl = height l and hr = height r in
  block 0 [| l; k; d; r; Obj.repr (if hl >= hr then hl + 1 else hr + 1) |]

let bal l k d r =
  let hl = height l and hr = height r in
  if hl > hr + 2 then begin
    let ll = field l 0 and lv = field l 1 and ld = field l 2 and lr = field l 3 in
    if height ll >= height lr then create ll lv ld (create lr k d r)
    else
      create (create ll lv ld (field lr 0)) (field lr 1) (field lr 2)
        (create (field lr 3) k d r)
  end
  else if hr > hl + 2 then begin
    let rl = field r 0 and rv = field r 1 and rd = field r 2 and rr = field r 3 in
    if height rr >= height rl then create (create l k d rl) rv rd rr
    else
      create (create l k d (field rl 0)) (field rl 1) (field rl 2)
        (create (field rl 3) rv rd rr)
  end
  else create l k d r

let rec map_add cmp k d m =
  if Obj.is_int m then create empty k d empty
  else
    let c = cmp k (field m 1) in
    if c = 0 then create (field m 0) k d (field m 3)
    else if c < 0 then bal (map_add cmp k d (field m 0)) (field m 1) (field m 2) (field m 3)
    else bal (field m 0) (field m 1) (field m 2) (map_add cmp k d (field m 3))

let rec map_find cmp k m =
  if Obj.is_int m then None
  else
    let c = cmp k (field m 1) in
    if c = 0 then Some (field m 2)
    else map_find cmp k (field m (if c < 0 then 0 else 3))

let int_compare a b = Int.compare (to_int a) (to_int b)

let hmap_add kn target hmap =
  let h = kn_hash kn in
  if h < 0 then fail "%s carries negative hash %d" (kn_to_string kn) h;
  let bucket = match map_find int_compare (Obj.repr h) hmap with Some b -> b | None -> empty in
  map_add int_compare (Obj.repr h) (map_add kn_compare kn target bucket) hmap

(* In checker/values.ml at 616a69b9, v_modbody_resolver has 4 fields:
   [| root; mmap; kmap : v_hmap v_kn v_kn; imap |]. *)
let add_equiv reso user canonical =
  expect ~size:4 "delta_resolver" 0 reso;
  upd 2 (hmap_add user canonical) reso

(* {1 Forgeries U1..U4} *)

(* U1: opaque proof of [target] has honest Const d followed by forged Dual(d, c). *)
let forge_u1 ~src ~dst =
  let lib = segment_value src "library" in
  let struc = root_struc lib in
  let c_kn = find_kn struc ~label:"c" ~in_mp:(fun _ -> true) in
  let cb_target = constant_of struc "target" in
  let body = field cb_target 2 in
  expect ~size:1 "target's OpaqueDef" 2 body;
  let opaque = field body 0 in
  expect ~size:4 "target's opaque descriptor" 0 opaque;
  let handle = to_int (field opaque 3) in
  rewrite_vo ~src ~dst
    [ ( "opaques",
        fun table ->
          if handle < 0 || handle >= size table then
            fail "opaque handle %d out of bounds (len %d)" handle (size table);
          upd handle
            (fun entry ->
              expect ~size:1 "opaque table entry (Some)" 0 entry;
              upd 0
                (fun pair1 ->
                  expect ~size:2 "opaque (proofterm, bool)" 0 pair1;
                  upd 0
                    (fun proofterm ->
                      expect ~size:2 "opaque (constr, delayed_universes)" 0 proofterm;
                      upd 0
                        (fun term ->
                          let d_kn =
                            find_kn_in_list (constr_constants term) ~label:"d" ~in_mp:(fun _ -> true)
                          in
                          let term', seen =
                            retarget_occ ~target_occ:2 ~user:d_kn ~canonical:c_kn term
                          in
                          say "U1: forged opaque handle %d: occurrence 2/%d of %s -> Dual(%s, %s)"
                            handle seen (kn_to_string d_kn) (kn_to_string d_kn) (kn_to_string c_kn);
                          term')
                        proofterm)
                    pair1)
                entry)
            table ) ]

(* U2: replace Axiom T with R's body and R's type whose 2nd [f] leaf gets canonical [g]. *)
let forge_u2 ~src ~dst =
  rewrite_vo ~src ~dst
    [ ( "library",
        upd_root_struc (fun struc ->
            let cb_r = constant_of struc "R" in
            let cb_t = constant_of struc "T" in
            let r_ty = field cb_r 3 in
            let t_ty = field cb_t 3 in
            let f_kn = find_kn_in_list (constr_constants r_ty) ~label:"f" ~in_mp:(fun _ -> true) in
            let g_kn = find_kn_in_list (constr_constants t_ty) ~label:"g" ~in_mp:(fun _ -> true) in
            let forged_ty, seen = retarget_occ ~target_occ:2 ~user:f_kn ~canonical:g_kn r_ty in
            let cb_t' = set 3 forged_ty cb_r in
            say "U2: forged T from R: occurrence 2/%d of %s -> Dual(%s, %s)"
              seen (kn_to_string f_kn) (kn_to_string f_kn) (kn_to_string g_kn);
            struc_update struc "T" (fun sfb ->
                expect ~size:1 "T sfb" 0 sfb;
                set 0 cb_t' sfb)) ) ]

(* U3: enclosing module Outer's resolver gets an extra kmap entry for Outer.F.x -> Other.x. *)
let forge_u3 ~src ~dst =
  rewrite_vo ~src ~dst
    [ ( "library",
        upd_root_struc (fun struc ->
            let other_struc = sig_struc struc "Other" in
            let kn_other_x = find_kn other_struc ~label:"x" ~in_mp:(mp_is_dot "Other") in
            let outer_mb = module_of struc "Outer" in
            let outer_struc = nofunctor "module Outer" (field outer_mb 1) in
            let f_mb = module_of outer_struc "F" in
            let f_sign = field f_mb 1 in
            expect ~size:3 "functor F signature (MoreFunctor)" 1 f_sign;
            let f_body_struc = nofunctor "functor F body" (field f_sign 2) in
            let kn_f_x = find_kn f_body_struc ~label:"x" ~in_mp:(mp_is_dot "F") in
            let outer_mb' = upd 3 (fun reso -> add_equiv reso kn_f_x kn_other_x) outer_mb in
            say "U3: added %s -> %s to Outer's mod_delta"
              (kn_to_string kn_f_x) (kn_to_string kn_other_x);
            struc_update struc "Outer" (fun sfb ->
                expect ~size:1 "Outer sfb" 3 sfb;
                set 0 outer_mb' sfb)) ) ]

(* U4: root module's resolver gets a kmap entry for U4.U4.ghost (undeclared) -> U4.U4.real. *)
let forge_u4 ~src ~donor ~dst =
  let donor_lib = segment_value donor "library" in
  let donor_struc = root_struc donor_lib in
  let kn_ghost = find_kn donor_struc ~label:"ghost" ~in_mp:(fun _ -> true) in
  rewrite_vo ~src ~dst
    [ ( "library",
        fun disk ->
          let struc = root_struc disk in
          if struc_has struc "ghost" then fail "target U4 unexpectedly declares ghost";
          let kn_real = find_kn struc ~label:"real" ~in_mp:(fun _ -> true) in
          say "U4: added undeclared %s -> %s to root mod_delta"
            (kn_to_string kn_ghost) (kn_to_string kn_real);
          upd_root_module (upd 3 (fun reso -> add_equiv reso kn_ghost kn_real)) disk ) ]

(* {1 Forgeries U5, U5b: stored terms of an inductive block} *)

let cst_canonical c = field c (if tag c = 0 then 0 else 1)

let cst_to_string c =
  if tag c = 0 then kn_to_string (field c 0)
  else
    Printf.sprintf "Dual(user %s, canonical %s)" (kn_to_string (field c 0))
      (kn_to_string (field c 1))

(* User name of the mind of an Ind node, tag 11 [| ((mind, i), instance) |]. *)
let ind_user n = cst_user (field (field (field n 0) 0) 0)

let def_body struc name =
  let body = field (constant_of struc name) 2 in
  expect ~size:1 (name ^ "'s const_body (Def)") 1 body;
  field body 0

(* The first Ind node of [c] whose user name is labelled [label]. *)
let find_ind c ~label =
  let found = ref None in
  ignore
    (map_leaves
       (fun n ->
         if tag n = 11 && Option.is_none !found && String.equal (kn_label (ind_user n)) label
         then found := Some n;
         None)
       c);
  match !found with Some n -> n | None -> fail "no Ind leaf labelled %s" label

(* Replace each Ind node of [c] whose user name is labelled [label] by [by];
   the replaced nodes are pushed on [seen]. *)
let replace_ind ~label ~by seen c =
  map_leaves
    (fun n ->
      if tag n = 11 && String.equal (kn_label (ind_user n)) label then begin
        seen := n :: !seen;
        Some by
      end
      else None)
    c

(* Give each Const leaf of [c] whose user name is the library's own g (label g
   in the file's root module path, so not A.g) the user part [user], keeping
   its canonical part; count them in [n]. *)
let reuser_root_g ~user n c =
  map_constr
    (fun p ->
      let cst = field p 0 in
      let u = cst_user cst in
      if String.equal (kn_label u) "g" && tag (kn_mp u) = 0 then begin
        incr n;
        Some (block 0 [| dual user (cst_canonical cst); field p 1 |])
      end
      else None)
    c

(* rel_declaration: LocalAssum (tag 0) [| na; ty |] | LocalDef (tag 1) [| na; value; ty |]. *)
let map_rel_decl f d =
  match tag d with
  | 0 -> upd 1 f d
  | 1 -> d |> upd 1 f |> upd 2 f
  | t -> fail "rel_declaration with tag %d" t

let rel_decl_type d = field d (size d - 1)

(* The only packet of inductive [name]: SFBmind (tag 1) [| mutual_inductive_body |],
   whose field 0 is the packet array. *)
let only_packet struc name =
  let sfb = struc_find struc name in
  expect ~size:1 ("field " ^ name ^ " (inductive)") 1 sfb;
  let packets = field (field sfb 0) 0 in
  if size packets <> 1 then fail "%s: expected 1 packet, found %d" name (size packets);
  let packet = field packets 0 in
  expect ~size:19 (name ^ "'s one_inductive_body") 0 packet;
  packet

let upd_only_packet struc name f =
  ignore (only_packet struc name);
  struc_update struc name (upd 0 (upd 0 (upd 0 f)))

(* Field [idx] of [name]'s packet, an array of one entry per constructor; T has one. *)
let only_constructor struc name idx what =
  let a = field (only_packet struc name) idx in
  if size a <> 1 then fail "%s: expected 1 constructor in %s, found %d" name what (size a);
  field a 0

let leaves_to_string cs = String.concat ", " (List.map cst_to_string cs)

(* U5: T's stored mind_nf_lc.(0) gets its g leaf's user part set to A.g (canonical
   part g kept), and boom's type and match return clause True become False, so
   boom : False := match K I return False with K h => h end. *)
let forge_u5 ~src ~dst =
  let n_nf = ref 0 and ty_seen = ref [] and bd_seen = ref [] in
  rewrite_vo ~src ~dst
    [ ( "library",
        upd_root_struc (fun struc ->
            let kn_ag = find_kn struc ~label:"g" ~in_mp:(mp_is_dot "A") in
            let false_ind = find_ind (def_body struc "ref_Ag") ~label:"False" in
            let forge_leaf = reuser_root_g ~user:kn_ag n_nf in
            let struc =
              upd_only_packet struc "T"
                (upd 10 (fun nf_lc ->
                     if size nf_lc <> 1 then
                       fail "T: expected 1 constructor in mind_nf_lc, found %d" (size nf_lc);
                     upd 0
                       (fun ctx_ty ->
                         ctx_ty |> upd 0 (map_list (map_rel_decl forge_leaf)) |> upd 1 forge_leaf)
                       nf_lc))
            in
            if !n_nf <> 1 then
              fail "U5: expected 1 Const leaf g in T's mind_nf_lc.(0), found %d" !n_nf;
            let struc =
              struc_update struc "boom" (fun sfb ->
                  expect ~size:1 "boom sfb" 0 sfb;
                  upd 0
                    (fun cb ->
                      expect ~size:10 "boom's constant_body" 0 cb;
                      cb
                      |> upd 3 (replace_ind ~label:"True" ~by:false_ind ty_seen)
                      |> upd 2 (fun body ->
                             expect ~size:1 "boom's const_body (Def)" 1 body;
                             upd 0 (replace_ind ~label:"True" ~by:false_ind bd_seen) body))
                    sfb)
            in
            (match !ty_seen, !bd_seen with
             | [ t ], [ _ ] ->
               say "U5: T's mind_nf_lc.(0): Const leaf g (1 of 1) -> user part %s, canonical part kept"
                 (kn_to_string kn_ag);
               say "U5: boom's type and match return clause: %s -> %s"
                 (kn_to_string (ind_user t)) (kn_to_string (ind_user false_ind))
             | ts, bs ->
               fail "U5: expected 1 Ind True in boom's type and 1 in its body, found %d and %d"
                 (List.length ts) (List.length bs));
            struc) ) ];
  let struc = root_struc (segment_value dst "library") in
  let ctx = field (only_constructor struc "T" 10 "mind_nf_lc") 0 in
  let boom_ty = field (constant_of struc "boom") 3 in
  expect "boom's const_type (Ind)" 11 boom_ty;
  say "U5: %s stores T's mind_nf_lc.(0) Const leaves [%s] and boom : %s" dst
    (leaves_to_string (List.concat_map (fun d -> constr_constants (rel_decl_type d)) (list_of ctx)))
    (kn_to_string (ind_user boom_ty))

(* U5b: only T's stored mind_user_lc.(0) gets its g leaf's user part set to A.g
   (canonical part g kept). *)
let forge_u5b ~src ~dst =
  let n = ref 0 in
  rewrite_vo ~src ~dst
    [ ( "library",
        upd_root_struc (fun struc ->
            let kn_ag = find_kn struc ~label:"g" ~in_mp:(mp_is_dot "A") in
            let struc =
              upd_only_packet struc "T"
                (upd 6 (fun user_lc ->
                     if size user_lc <> 1 then
                       fail "T: expected 1 constructor in mind_user_lc, found %d" (size user_lc);
                     upd 0 (reuser_root_g ~user:kn_ag n) user_lc))
            in
            if !n <> 1 then
              fail "U5b: expected 1 Const leaf g in T's mind_user_lc.(0), found %d" !n;
            say "U5b: T's mind_user_lc.(0): Const leaf g (1 of 1) -> user part %s, canonical part kept"
              (kn_to_string kn_ag);
            struc) ) ];
  let struc = root_struc (segment_value dst "library") in
  say "U5b: %s stores T's mind_user_lc.(0) Const leaves [%s]" dst
    (leaves_to_string (constr_constants (only_constructor struc "T" 6 "mind_user_lc")))

let () =
  match Sys.argv with
  | [| _; "u1"; src; dst |] -> forge_u1 ~src ~dst
  | [| _; "u2"; src; dst |] -> forge_u2 ~src ~dst
  | [| _; "u3"; src; dst |] -> forge_u3 ~src ~dst
  | [| _; "u4"; src; donor; dst |] -> forge_u4 ~src ~donor ~dst
  | [| _; "u5"; src; dst |] -> forge_u5 ~src ~dst
  | [| _; "u5b"; src; dst |] -> forge_u5b ~src ~dst
  | _ ->
    fail "usage: forge.ml (u1|u2|u3|u5|u5b) SRC.vo DST.vo | forge.ml u4 SRC.vo DONOR.vo DST.vo"
