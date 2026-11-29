(* Forge the .vo files of misc/rocqchk_delta_alias.sh,
   misc/rocqchk_forged_aliases.sh, misc/rocqchk_copied_body.sh,
   misc/rocqchk_resolver_entries.sh and
   misc/rocqchk_nested_signature_resolver.sh. The code is deliberately
   independent of Rocq's OCaml libraries: this is an untrusted file producer,
   not another path through the kernel API.

   ocaml forge.ml FILE.vo DONOR.vo constant|inductive
     Replace a declaration in B by an incompatible declaration from another
     compiled copy of the same logical library, while retaining the target's
     resolver that aliases B's declaration to A's.
   ocaml forge.ml parameter|nested|nested-inductive|nested-missing|label
                  LIB.vo OUT.vo
     Record in a delta resolver of LIB.vo an alias that coqc never writes;
     see the function of that name (the function nested for the three
     nested commands).
   ocaml forge.ml copy-body LIB.vo OUT.vo MODULE FROM INTO
     Give the constant INTO of the module MODULE of LIB.vo the body of the
     constant FROM of the same module. In a copy that an Include makes,
     each body is a definition of the copied constant, so INTO becomes a
     definition of another constant than the one its name resolves to.
   ocaml forge.ml client CLIENT.vo LIB.vo LIB_DIRPATH OUT.vo
     Record the digest of LIB.vo as that of the dependency LIB_DIRPATH of
     CLIENT.vo, so that a client compiled against another library loads
     LIB.vo.
   ocaml forge.ml kn-entry LIB.vo OUT.vo OWNER KEY TARGET [HASH-OFFSET]
   ocaml forge.ml mp-entry LIB.vo OUT.vo OWNER KEY TARGET
     Give the delta resolver OWNER of LIB.vo, which has no entry of that
     kind yet, the one entry KEY -> TARGET, between kernel names or between
     module paths. KEY gets the hash that KerName.make gives it, plus
     HASH-OFFSET if given.
   ocaml forge.ml mp-target LIB.vo OUT.vo OWNER KEY TARGET
     Give the module path entry KEY of the delta resolver OWNER of LIB.vo
     the target TARGET.
   ocaml forge.ml leaf LIB.vo OUT.vo DECL LABEL N NAME
     Replace the Nth occurrence, from the left, of a constant or inductive
     leaf labelled LABEL in the type of the constant DECL of LIB.vo by the
     name NAME. DECL is a dotted path of modules and module types ending in
     a constant field.
   ocaml forge.ml root LIB.vo OUT.vo OWNER ROOT
     Give the delta resolver OWNER of LIB.vo the root ROOT.
   A module path is "." for the library, "M.N" for its module M.N, or "^F"
   for the parameter of the functor at the path F, followed by ":M.N" for
   the parameter's module M.N. A kernel name is a module path, a dot (a
   colon after "^F") and a label, or a label alone for the library's
   fields. OWNER is the module path of a module, module type or functor
   for its own resolver, "^F" for that of the type of F's parameter, and
   "impl:M" for that of the implementation of the module M : T, and
   "impl:M/N" for that of the field N nested directly in that implementation.

   The values read and written are laid out as in checker/values.ml:
   - library segment: (compiled_library, _, _); compiled_library fields 0,
     the library's dirpath, 1, the root module_body, and 4, the
     dependencies, an array of (dirpath, vodigest), a dirpath being a list
     of identifiers, innermost first, and a vodigest Dvo_or_vi (tag 0)
     [digest of the library segment]; summary segment: field 1, the same
     dependencies;
   - module_body: 0 [implementation], Struct (tag 1) [delta resolver;
     structure] for a module M : T; 1 signature, 3 delta resolver;
     module_type_body: 1 signature; signature: NoFunctor (tag 0)
     [structure] | MoreFunctor (tag 1) [parameter; parameter's type;
     signature]; structure: a list of (label, field), a field being
     SFBconst (tag 0) [constant_body], SFBmind (tag 1)
     [mutual_inductive_body], SFBmodule (tag 3) [module_body] or SFBmodtype
     (tag 4) [module_type_body];
   - constant_body: 2 body, Def (tag 1) [term] for a definition, 3 type;
     term: Prod (tag 6) [binder; domain; codomain], App (tag 9) [function;
     arguments], Const (tag 10) [(name, instance)] or Ind (tag 11) [((name,
     index), instance)], among others; name, of a constant or an inductive:
     Same (tag 0) [kernel name] | Dual (tag 1) [user name; canonical name];
     kernel name: [module path; label; hash]; module path: MPfile (tag 0)
     [dirpath] | MPbound (tag 1) [(number, identifier, dirpath)] | MPdot
     (tag 2) [module path; label];
   - delta resolver: 0 root; 1 the module path equivalences, a map from
     module paths to MPlift (0) | MPequiv (tag 0) [module path]; 2 the
     canonical names, an Int.Map from a kernel name's hash to a map from
     kernel names to kernel names; the maps are the standard library's,
     Empty (0) | Node [left; key; value; right; height]. *)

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
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment, really_input_string input (Int64.to_int segment.len))
      (read_segments input)
  in
  close_in input;
  header, contents

let find_segment name contents =
  match Array.find_opt (fun (segment, _) -> String.equal segment.name name) contents with
  | Some found -> found
  | None -> failwith ("missing " ^ name ^ " segment")

(* Write [dst] with the segments of [src], each one named in [edits] replaced
   by its edit of the segment's data. [dst] may be [src]. *)
let rewrite src dst edits =
  let header, contents = read_vo src in
  let temporary = dst ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (segment, data) ->
        let data =
          match List.assoc_opt segment.name edits with
          | None -> data
          | Some edit -> edit data
        in
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name = segment.name; pos; len = Int64.of_int (String.length data); hash })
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
  Sys.rename temporary dst

let field v i = Obj.field v i

(* The structure of a module or module type that is not a functor. *)
let struc mb =
  let signature = field mb 1 in
  if Obj.is_int signature || Obj.tag signature <> 0 || Obj.size signature <> 1
  then failwith "unexpected functorized module";
  field signature 0

let find_field name structure =
  let rec loop cell =
    if Obj.is_int cell then failwith ("missing structure field " ^ name)
    else
      let item = field cell 0 in
      let label = field item 0 in
      if not (Obj.is_int label) && Obj.tag label = Obj.string_tag
         && String.equal (Obj.obj label) name
      then field item 1
      else loop (field cell 1)
  in
  loop structure

(* [o] with its field [i] replaced by [f] of it. A value can be shared with
   another part of the file, such as a module's implementation, so [o] is
   copied, not modified, and only when the field changes. *)
let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o = Obj.dup o in
    Obj.set_field o i y;
    o
  end

let map_array f a =
  let a = ref a in
  for i = 0 to Obj.size !a - 1 do a := upd i f !a done;
  !a

let block tag fields =
  let b = Obj.new_block tag (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

let string o : string = Obj.obj o

(* The declaration (constant_body, mutual_inductive_body, module_body or
   module_type_body) of the field [name] of a structure, and the structure
   with that declaration replaced by [f] of it. *)
let get name structure = field (find_field name structure) 0

let rec on name f structure =
  if Obj.is_int structure then failwith ("missing structure field " ^ name)
  else if String.equal (string (field (field structure 0) 0)) name then
    upd 0 (upd 1 (upd 0 f)) structure
  else upd 1 (on name f) structure

(* [mb], a module or module type that is not a functor, with its structure
   replaced by [f] of it; the structure of the body of a functor with one
   parameter, and the functor with that structure replaced by [f] of it. *)
let on_struc f = upd 1 (upd 0 f)
let body_struc mb = field (field (field mb 1) 2) 0
let on_body_struc f = upd 1 (upd 2 (upd 0 f))

let typ cb = field cb 3
let definition cb = field (field cb 2) 0

(* [term] with [f] applied to the name of each constant or inductive that it
   names as its head, as an argument of an application or in a product, the
   only places where the files of misc/rocqchk_forged_aliases.sh and
   misc/rocqchk_nested_signature_resolver.sh name the declarations read or
   renamed here. *)
let rec map_names f term =
  if Obj.is_int term then term
  else
    match Obj.tag term with
    | 6 -> term |> upd 1 (map_names f) |> upd 2 (map_names f)
    | 9 -> term |> upd 0 (map_names f) |> upd 1 (map_array (map_names f))
    | 10 -> upd 0 (upd 0 f) term
    | 11 -> upd 0 (upd 0 (upd 0 f)) term
    | _ -> term

(* The user name of the one declaration labelled [label] that [term] names. *)
let named label term =
  let found = ref [] in
  let note name =
    if String.equal (string (field (field name 0) 1)) label then found := field name 0 :: !found;
    name
  in
  let _ = map_names note term in
  match !found with
  | [ kn ] -> kn
  | _ -> failwith ("expected one name labelled " ^ label)

(* [cb] with the name whose user name is [kn], where its type names it,
   replaced by [name]. *)
let rename kn name cb =
  let cb' = upd 3 (map_names (fun n -> if compare (field n 0) kn = 0 then name else n)) cb in
  if cb' == cb then failwith "nothing to rename";
  cb'

let same kn = block 0 [| kn |]
let dual user canonical = block 1 [| user; canonical |]

(* [cb] with the name of the Nth occurrence, from the left, of a leaf labelled
   [label] in its type replaced by [Same name]. *)
let rename_leaf label n name cb =
  let seen = ref 0 in
  let f nm =
    if String.equal (string (field (field nm 0) 1)) label then begin
      incr seen;
      if !seen = n then same name else nm
    end
    else nm
  in
  let cb' = upd 3 (map_names f) cb in
  if !seen < n then failwith (Printf.sprintf "fewer than %d leaves labelled %s" n label);
  cb'

(* [reso] with the canonical name [canonical] for [user]. The resolvers
   changed here have no canonical names yet, so the result has one bucket
   with one entry. *)
let add_alias user canonical reso =
  let node key value = block 0 [| Obj.repr 0; key; value; Obj.repr 0; Obj.repr 1 |] in
  if Obj.is_block (field reso 2) then failwith "the resolver already has canonical names";
  upd 2 (fun _ -> node (field user 2) (node user canonical)) reso

(* [reso] with the canonical module path [target] for [key]. As for
   add_alias, the resolver has no module path entry yet. *)
let add_mp key target reso =
  if Obj.is_block (field reso 1) then failwith "the resolver already has module paths";
  upd 1 (fun _ -> block 0 [| Obj.repr 0; key; block 0 [| target |]; Obj.repr 0; Obj.repr 1 |]) reso

(* [reso] with the canonical module path [target] for [key], in place of
   the one it has. *)
let set_mp key target reso =
  let rec set m =
    if Obj.is_int m then m
    else if field m 1 = key then upd 2 (fun _ -> block 0 [| target |]) m
    else m |> upd 0 set |> upd 3 set
  in
  let reso' = upd 1 set reso in
  if reso' == reso then failwith "no such module path entry";
  reso'

(* In the type of M2 : TF, M2.c becomes an alias of M1.c, declared in the
   type of M1 : TT: M2's resolver gets the alias, and TF's f : c = false
   names M2.c with the canonical name M1.c. *)
let parameter root =
  let m2c = named "c" (typ (get "f" (struc (get "M2" root)))) in
  let m1c = named "c" (typ (get "e" (struc (get "M1" root)))) in
  on "M2"
    (fun mb ->
      mb
      |> on_struc (on "f" (rename m2c (dual m2c m1c)))
      |> upd 3 (add_alias m2c m1c))
    root

(* A's resolver gets the alias A.X.l -> A.Y.l, which the resolver of A.X,
   under which A.X's fields are checked, does not have. In T and in R's
   signature, e's type names A.Y.l instead of A.X.l. *)
let nested l root =
  let r = struc (get "R" root) in
  let x = named l (typ (get "e" r)) and y = named l (definition (get "c'" r)) in
  let e_y mb = on_struc (on "e" (rename x (same y))) mb in
  root |> on "A" (upd 3 (add_alias x y)) |> on "T" e_y |> on "R" e_y

(* In the body of F (P : S), F.k := P.X.d becomes an alias of P.X.d, from
   label k to label d: F's resolver gets the alias, and lemma : k = false
   names F.k with the canonical name P.X.d. *)
let label root =
  let body = body_struc (get "F" root) in
  let fk = named "k" (typ (get "lemma" body)) and pxd = named "d" (definition (get "k" body)) in
  on "F"
    (fun mb ->
      mb
      |> on_body_struc (on "lemma" (rename fk (dual fk pxd)))
      |> upd 3 (add_alias fk pxd))
    root

let rec strings l = if Obj.is_int l then [] else string (field l 0) :: strings (field l 1)

(* The hash that KerName.make gives the kernel name [mp].[label], from
   CString.hash (clib/cString.ml), Hashset.Combine (clib/hashset.ml) and
   the hashes of kernel/names.ml. *)
let id_hash s = String.fold_left (fun h c -> (h * 19) + Char.code c) 0 s

let combine x y = (x * 65599) + y

let combinesmall x y = (7 * x) + y

let dp_hash dp = List.fold_left (fun h id -> combine (id_hash id) h) 0 (strings dp)

let rec mp_hash mp =
  match Obj.tag mp with
  | 0 -> combinesmall 1 (dp_hash (field mp 0))
  | 1 ->
    let mbid = field mp 0 in
    combinesmall 2
      (combine ((Obj.obj (field mbid 0) : int) land 0x3FFFFFFF)
         (combine (id_hash (string (field mbid 1))) (dp_hash (field mbid 2))))
  | _ -> combinesmall 3 (combine (mp_hash (field mp 0)) (id_hash (string (field mp 1))))

let kernel_name mp label =
  block 0 [| mp; Obj.repr label; Obj.repr (combine (mp_hash mp) (id_hash label) land 0x3FFFFFFF) |]

(* The module paths and kernel names of the head of this file, in the
   library whose module path is [lib] and whose root module is [root]. *)
let labels p = if String.equal p "." then [] else String.split_on_char '.' p

let dot mp l = block 2 [| mp; Obj.repr l |]

let module_at p root = List.fold_left (fun mb l -> get l (struc mb)) root (labels p)

let functor_signature mb =
  let signature = field mb 1 in
  if Obj.is_int signature || Obj.tag signature <> 1 then failwith "not a functor";
  signature

let module_path_at root lib p =
  if p <> "" && p.[0] = '^' then
    let f, below =
      match String.index_opt p ':' with
      | Some i -> String.sub p 1 (i - 1), String.sub p (i + 1) (String.length p - i - 1)
      | None -> String.sub p 1 (String.length p - 1), "."
    in
    List.fold_left dot (block 1 [| field (functor_signature (module_at f root)) 0 |]) (labels below)
  else List.fold_left dot lib (labels p)

let kernel_name_at root lib p =
  let last c = Option.value ~default:(-1) (String.rindex_opt p c) in
  let i = max (last '.') (last ':') in
  let path = if i < 0 then "." else String.sub p 0 i in
  kernel_name (module_path_at root lib path) (String.sub p (i + 1) (String.length p - i - 1))

(* The root module [root] with [f] applied to the delta resolver [owner]:
   see the head of this file. A Struct implementation (tag 1) holds its
   resolver in its field 0. *)
let on_resolver owner f root =
  let rec on_module labels g mb =
    match labels with
    | [] -> g mb
    | l :: labels -> on_struc (on l (on_module labels g)) mb
  in
  let n = String.length owner in
  if n > 0 && owner.[0] = '^' then
    on_module (labels (String.sub owner 1 (n - 1)))
      (fun mb -> ignore (functor_signature mb); upd 1 (upd 1 (upd 3 f)) mb) root
  else if n > 5 && String.equal (String.sub owner 0 5) "impl:" then
    let rest = String.sub owner 5 (n - 5) in
    let modp, sub =
      match String.index_opt rest '/' with
      | Some i ->
        String.sub rest 0 i, Some (String.sub rest (i + 1) (String.length rest - i - 1))
      | None -> rest, None
    in
    let on_struct impl =
      if Obj.is_int impl || Obj.tag impl <> 1 then failwith "not a Struct implementation";
      match sub with
      | None -> upd 0 f impl
      | Some t -> upd 1 (on t (upd 3 f)) impl
    in
    on_module (labels modp) (upd 0 (upd 0 on_struct)) root
  else on_module (labels owner) (upd 3 f) root

(* [deps] with [digest] as the digest of the library [dp]. *)
let set_digest dp digest deps =
  let set dep =
    if String.equal (String.concat "." (List.rev (strings (field dep 0)))) dp then
      block 0 [| field dep 0; block 0 [| Obj.repr digest |] |]
    else dep
  in
  let deps' = map_array set deps in
  if deps' == deps then failwith ("no dependency " ^ dp);
  deps'

(* The structure [root] with the body of the constant [into] of its module
   [m] replaced by the body of the constant [from] of [m]. *)
let copy_body m from into root =
  let body = field (get from (struc (get m root))) 2 in
  on m (on_struc (on into (upd 2 (fun _ -> body)))) root

(* The structure [structure] with [f] applied to the constant_body at the
   dotted path [labels], through modules and module types. *)
let rec at_decl labels f structure =
  match labels with
  | [ c ] -> on c f structure
  | l :: labels -> on l (on_struc (at_decl labels f)) structure
  | [] -> failwith "empty declaration path"

let marshalled f data = Marshal.to_string (f (Marshal.from_string data 0)) []

let () =
  let forge f = [ "library", marshalled (upd 0 (upd 1 (on_struc f))) ] in
  (* [on_library g]: the library segment with [g lib] applied to its root
     module, [lib] the library's own module path. *)
  let on_library g =
    [ "library", marshalled (fun library ->
        let lib = block 0 [| field (field library 0) 0 |] in
        upd 0 (upd 1 (g lib)) library) ]
  in
  (* The library with the delta resolver [owner] of its root module replaced
     by [f path name] of it, [path] and [name] reading the library's module
     paths and kernel names. *)
  let entry owner f =
    on_library (fun lib root ->
      on_resolver owner (f (module_path_at root lib) (kernel_name_at root lib)) root)
  in
  match List.tl (Array.to_list Sys.argv) with
  | [ "parameter"; src; dst ] -> rewrite src dst (forge parameter)
  | [ ("nested" | "nested-missing"); src; dst ] ->
    rewrite src dst (forge (nested "d"))
  | [ "nested-inductive"; src; dst ] -> rewrite src dst (forge (nested "I"))
  | [ "label"; src; dst ] -> rewrite src dst (forge label)
  | [ "copy-body"; src; dst; m; from; into ] ->
    rewrite src dst (forge (copy_body m from into))
  | [ "client"; src; lib; dp; dst ] ->
    let library, _ = find_segment "library" (snd (read_vo lib)) in
    rewrite src dst
      [ "summary", marshalled (upd 1 (set_digest dp library.hash));
        "library", marshalled (upd 0 (upd 4 (set_digest dp library.hash))) ]
  | "kn-entry" :: src :: dst :: owner :: key :: target :: ([] | [ _ ] as offset) ->
    let offset = match offset with [ n ] -> int_of_string n | _ -> 0 in
    let shift h = Obj.repr ((Obj.obj h + offset) land 0x3FFFFFFF) in
    rewrite src dst (entry owner (fun _ name -> add_alias (upd 2 shift (name key)) (name target)))
  | [ "mp-entry"; src; dst; owner; key; target ] ->
    rewrite src dst (entry owner (fun path _ -> add_mp (path key) (path target)))
  | [ "mp-target"; src; dst; owner; key; target ] ->
    rewrite src dst (entry owner (fun path _ -> set_mp (path key) (path target)))
  | [ "leaf"; src; dst; decl; label; n; name ] ->
    let n = int_of_string n in
    rewrite src dst (on_library (fun lib root ->
      on_struc (at_decl (labels decl) (rename_leaf label n (kernel_name_at root lib name))) root))
  | [ "root"; src; dst; owner; root ] ->
    rewrite src dst (entry owner (fun path _ -> upd 0 (fun _ -> path root)))
  | [ file; donor; ("constant" | "inductive" as mode) ] ->
    let name = if String.equal mode "constant" then "x" else "inhabited" in
    let _, data = find_segment "library" (snd (read_vo donor)) in
    let donor_root = struc (field (field (Marshal.from_string data 0) 0) 1) in
    let decl = get name (struc (get "B" donor_root)) in
    rewrite file file (forge (on "B" (on_struc (on name (fun _ -> decl)))))
  | _ ->
    prerr_endline "usage: see the head of forge.ml";
    exit 2
