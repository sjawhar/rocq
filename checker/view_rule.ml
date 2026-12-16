(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** {6 The view rule}

    Which view each reference of a declaration read in the implementation
    view is read in, by the rule check_closure.mli states, and the
    declaration of a constant or an inductive block that a term read in a
    view uses. It asks [Module_reading] where each module is read (its
    resolutions, fields, links and implementations), and [Module_reading]
    calls nothing here: the reading of modules does not depend on the
    views. [Check_closure] reaches it through [lookup_constant],
    [lookup_mind] and [reference_views] alone. *)

open Util
open Names
open Declarations
open Mod_declarations
open Field_index
open Closure_types
open Module_reading

module By_typing = Map.Make(ModPath.Set)

(* The module that the links ([link]) of the module at [m] lead to at
   their end, through its aliases and identity applications, or [m]; a
   link back to a module already followed, which only a crafted library
   holds, ends there.
   [typing_modules] asks it of the module whose declaration or scope is
   read and the modules its term was typed inside. A chain of n aliases
   asked link by link would otherwise follow n(n+1)/2 links in all.
   So the answer is kept ([st.link_ends]) for [m] and for each module the
   links pass on the way, with the modules whose links were followed from
   there: [trail] holds the modules followed so far, the last first, and
   [seen] those modules. A
   kept answer is taken only where the modules followed from it meet none
   of [seen]; else that module is read again, as a reading that follows
   a link it already followed ends where it first meets it. Nothing is kept
   from a reading that met a link it already followed, and everything is
   kept only where no taint counted while the reading ran
   ([Module_gate.keep_unless_tainted]): each kept answer then rests on the
   links alone, which a cold reading from that module follows again. *)
let link_end st m =
  let entries trail answer followed =
    snd (List.fold_left (fun (followed, kept) p ->
        let followed = ModPath.Set.add p followed in
        followed, (p, (answer, followed)) :: kept)
        (followed, []) trail)
  in
  let rec last trail seen m =
    match ModPath.Map.find_opt m st.link_ends with
    | Some (e, followed) when ModPath.Set.disjoint followed seen -> e, entries trail e followed
    | Some _ | None ->
      if ModPath.Set.mem m seen then m, []
      else match link st m with
        | Source s -> last (m :: trail) (ModPath.Set.add m seen) s
        | Application | No_link -> m, (m, (m, ModPath.Set.empty)) :: entries trail m ModPath.Set.empty
  in
  fst (Module_gate.keep_unless_tainted st (fun () -> last [] ModPath.Set.empty m)
         (fun (_, kept) ->
            List.iter (fun (p, a) -> st.link_ends <- ModPath.Map.add p a st.link_ends) kept))

(* The modules a term of the module at [mp] was typed inside: [mp], those
   [Mod_impl.implementation] finds, and the module each one's links lead
   to at their end ([link_end]), each once; a library or a functor
   parameter is none of them. A module above one of them encloses the term
   too ([encloses]). *)
let typing_modules st mp =
  let inside = (implementation st mp).inside in
  List.concat_map (fun m -> [m; link_end st m]) (mp :: inside)
  |> List.filter (function MPdot _ -> true | MPfile _ | MPbound _ -> false)
  |> List.fold_left (fun once m -> if List.exists (ModPath.equal m) once then once else m :: once) []
  |> List.rev

let encloses typing q = List.exists (ModPath.subpath q) typing

(* Whether a term typed inside the modules [typing] ([typing_modules]) was
   typed inside the module at [p], so that a reference to an object of [p]
   keeps the implementation view, by the rule check_closure.mli states. Two
   readings meet here, and the code cannot show why each is the one it is.
   [renamed], and [link_end] in [typing_modules], read the names the
   closure itself uses ([link],
   through [lookup_module_in_impl], which sees the aliases that
   strengthening creates), so that a reference the closure names through
   the route that reached the term is recognized as the object of the
   module the term was typed inside. [down] reads the implementation that
   declares each module ([Mod_impl.declared]), which sees a seal that the
   closure's names hide. [Mod_impl.declared]'s [Absent] (the walk of
   [Mod_impl.declared] finds no implementation that declares the module, or
   stops on the way) is seen: a module that only a type declares holds no
   object with a body, so it lies above no reference [reference_views] asks
   about, and a stop of that walk is a cycle that only a crafted library
   holds. What ends [down] below a module the term was typed inside is a
   seal, or an application that [Mod_impl.resolve] answers with a functor
   body or none, a stop of [Mod_impl.resolve]'s walk included, and so does,
   with [false], a module that holds one module twice among its prefixes
   ([Module_gate.refused]), as a link back to a module already followed does.
   [reference_views] asks it of each reference it reads, and a chain of n
   aliases below the module a term was typed inside, asked link by link, is
   followed again from each link, n^2/2 links in all. So the answer of each
   [typed] is kept ([st.typed_insides]) for its module path, beside the
   modules the term was typed inside and the modules whose links that
   reading tested against [seen] ([links]). A kept answer is taken only
   for the same modules the term was typed inside and where none of its
   [links] is in [seen], since [seen] changes a reading only through those
   tests: the cold reading would test the same modules and find none of
   them. Nothing is kept from a reading that met a link it already followed,
   and everything is kept only where no taint counted while the reading ran
   ([Module_gate.keep_unless_tainted]), as [link_end] keeps its answers. *)
let typed_inside st typing p =
  let encloses = encloses typing in
  let key = ModPath.Set.of_list typing in
  (* the modules whose links the innermost [typed] has tested against
     [seen] so far; whether one of them was in it; and the answers of the
     reading *)
  let links = ref ModPath.Set.empty in
  let met = ref false in
  let answers = ref [] in
  let unseen q seen =
    links := ModPath.Set.add q !links;
    let found = ModPath.Set.mem q seen in
    if found then met := true;
    not found
  in
  let kept p =
    Option.bind (ModPath.Map.find_opt p st.typed_insides) (By_typing.find_opt key)
  in
  (* [p] read through the first module on its path, from the root down,
     whose link leads to another module, and that module *)
  let renamed seen p =
    let rec first q = function
      | [] -> None
      | lab :: labs ->
        let q = MPdot (q, lab) in
        match link st q with
        | Source s when unseen q seen -> Some (q, extend_path s labs)
        | Source _ | Application | No_link -> first q labs
    in
    let root, labs = split_path p in
    first root labs
  in
  let rec named_from_route seen p =
    encloses p
    || match renamed seen p with
    | Some (q, p) -> named_from_route (ModPath.Set.add q seen) p
    | None -> false
  in
  let rec typed seen p =
    match kept p with
    | Some (answer, tested) when ModPath.Set.disjoint tested seen ->
      links := ModPath.Set.union tested !links;
      answer
    | Some _ | None ->
      let outer = !links in
      links := ModPath.Set.empty;
      let answer = read seen p in
      answers := (p, (answer, !links)) :: !answers;
      links := ModPath.Set.union outer !links;
      answer
  and read seen p =
    (* The modules of [typing] on [p]'s path each lie below the ones above
       them, and [down] from an outer one passes every module down to an
       inner one as enclosing, so it asks what [down] from the inner one
       asks: only the innermost one is asked, as asking each would repeat
       every question below it once for each. *)
    let at = List.fold_left (fun at m ->
        match labels_below m p, at with
        | None, _ -> at
        | Some labs, Some (_, inner) when List.length inner <= List.length labs -> at
        | Some labs, _ -> Some (m, labs))
        None typing
    in
    Option.cata (fun (m, labs) -> down seen m labs) false at
    || match renamed seen p with
    | Some (q, p') ->
      let seen = ModPath.Set.add q seen in
      (Option.is_empty at && typed seen p') || named_from_route seen p'
    | None -> false
  and down seen q = function
    | [] -> true
    | lab :: labs ->
      let q = MPdot (q, lab) in
      let leads target =
        unseen q seen && typed (ModPath.Set.add q seen) (extend_path target labs)
      in
      if encloses q then down seen q labs
      else if Module_gate.refused st q then false
      else match declared st q with
        | Mod_impl.Structure | Mod_impl.Absent -> down seen q labs
        | Mod_impl.Alias target -> leads target
        | Mod_impl.Expression ->
          (match resolution st q with
           | Mod_impl.Module { path = s; _ } -> leads s
           | Mod_impl.Functor_body _ | Mod_impl.No_body -> false)
        | Mod_impl.Sealed -> false
  in
  Module_gate.keep_unless_tainted st (fun () -> typed ModPath.Set.empty p)
    (fun _ ->
       if not !met then
         List.iter (fun (q, a) ->
             if Option.is_empty (kept q) then
               st.typed_insides <-
                 ModPath.Map.update q (fun e ->
                     Some (By_typing.add key a (Option.default By_typing.empty e)))
                   st.typed_insides)
           !answers)

(* The innermost module that is [p] or lies above it and encloses a term
   typed inside the modules [typing]: one of them or a module above one.
   [None] where no module on [p]'s path encloses the term. *)
let anchor typing p =
  let rec up = function
    | MPdot (enclosing, _) as q -> if encloses typing q then Some q else up enclosing
    | MPfile _ | MPbound _ -> None
  in
  up p

(* The index of the structure [struc] read at [q], kept for [q] with the
   structure it indexes ([st.indexes]), compared physically: a reading asks
   again for the structure of the module whose field it read before, once
   for each field of that module and for each module a term of which it
   reads, and rebuilding the index each time would make the closure
   quadratic in the module's fields. A structure read at [q] anew, as a
   strengthened one is, takes the place of the one kept. *)
let indexed st q struc =
  match ModPath.Map.find_opt q st.indexes with
  | Some (kept, index) when kept == struc -> index
  | Some _ | None ->
    let index = index_fields struc in
    st.indexes <- ModPath.Map.add q (struc, index) st.indexes;
    index

(* The declaration in scope, for a term typed inside the modules [typing],
   of the module at [q], which the structure above it gives as [mb]: its
   fields, and whether they are again an implementation ([implemented]
   says it of the structure above: the implementation of a module that
   encloses the term, or a structure in one). A structure with no type of
   its own ([Module E. ... End E.], whose type is its implementation) is
   read as it is; a sealed structure, a declared module and an alias as
   their type gives them, an alias's type being its target's declaration
   in scope where the kernel typed it, strengthened; an application as its
   type, the functor's result: its body, or its declared result type. An
   identity application, or another application that [Mod_impl.resolve]
   answers with a module, is read as that module's own declaration
   ([scope_module]), strengthened as an alias's. Below a type, each module
   is read as that type gives it. [None] for a functor, and where the
   module an application reaches cannot be placed or leads back to one
   already followed ([followed]). *)
let rec scope_declaration st typing followed implemented q mb =
  match mod_type mb, Mod_impl.read_entry mb with
  | MoreFunctor _, _ -> None
  | NoFunctor struc, Mod_impl.Plain _ -> Some (indexed st q struc, implemented)
  | NoFunctor struc, Mod_impl.Expr (MENoFunctor (MEapply _)) when implemented ->
    (match resolution st q with
     | Mod_impl.Module { path = s; _ } ->
       if ModPath.Set.mem s followed then None
       else
         Option.bind (scope_module st typing (ModPath.Set.add s followed) s) (fun mb ->
             match mod_type (Modops.strengthen_and_subst_module_body s mb q false) with
             | NoFunctor struc -> Some (index_fields struc, false)
             | MoreFunctor _ -> None)
     | Mod_impl.Functor_body _ | Mod_impl.No_body -> Some (indexed st q struc, false))
  | NoFunctor struc, (Mod_impl.Ascribed _ | Mod_impl.Declared_module | Mod_impl.Expr _) ->
    Some (indexed st q struc, false)

(* The module at [s] as its own declaration gives it in scope: as the
   module above it declares it in scope ([scope_walk]), where a module on
   that path encloses the term, else as the environment holds it. *)
and scope_module st typing followed s =
  let in_scope = match s with
    | MPdot (parent, lab) ->
      Option.map (fun e ->
          Option.bind (scope_walk st typing followed e parent) (fun (fields, _) ->
              find_module fields lab))
        (anchor typing parent)
    | MPfile _ | MPbound _ -> None
  in
  match in_scope with
  | Some found -> found
  | None ->
    match Environ.lookup_module s st.env with
    | mb -> Some mb
    | exception Not_found -> None

(* The declaration in scope of the module at [p], below the module [e] on
   its path that encloses the term: [e]'s implementation, the structure the
   term was typed inside, as the walk of [Mod_impl.implementation] reads it
   under [e]'s name inside an application ([body_fields]), through the
   aliases and identity applications that lead to it, and else as
   [fields_of_mp] reads it; and below it each module as
   [scope_declaration] gives it. The fields that [fields_of_mp] gives an
   alias or an identity application are its type, which can be a seal
   that encloses the term. *)
and scope_walk st typing followed e p =
  let rec down (fields, implemented) q = function
    | [] -> Some (fields, implemented)
    | lab :: labs ->
      let q = MPdot (q, lab) in
      Option.bind (find_module fields lab) (fun mb ->
          Option.bind (scope_declaration st typing followed implemented q mb)
            (fun read -> down read q labs))
  in
  let implementation = match body_fields st e with
    | Some fields -> Some fields
    | None -> (try Some (fields_of_mp st e) with Not_found -> None)
  in
  match implementation, labels_below e p with
  | Some fields, Some labs -> down (fields, true) e labs
  | None, _ | _, None -> None

(* Where [p] is or lies below an argument that the terms of the module at
   [m] name through a parameter of a functor whose body or result type
   they were typed in ([implementation]), the fields of the module at [p]
   as the argument's own declaration gives them, read where the application
   names the argument ([scope_module]: its seal or ascription for a sealed
   module, its target's declaration for an alias or an identity
   application, its functor's result for an application, its type for a
   declared module, and its own body for a plain structure), and down each
   module's type below it: [Some None] where that declaration does not
   reach [p]. [None] where [p] lies below no such argument. The innermost
   application's arguments come first. *)
let parameter_fields st m p =
  let arguments = (implementation st m).arguments in
  let typing = lazy (typing_modules st m) in
  List.find_map (fun arg ->
      Option.map (fun labs ->
          Option.bind (scope_module st (Lazy.force typing) ModPath.Set.empty arg)
            (fun mb -> match mod_type mb with
               | MoreFunctor _ -> None
               | NoFunctor struc ->
                 let rec down fields q = function
                   | [] -> Some fields
                   | lab :: labs ->
                     let q = MPdot (q, lab) in
                     Option.bind (find_module fields lab) (fun mb -> match mod_type mb with
                         | NoFunctor struc -> down (indexed st q struc) q labs
                         | MoreFunctor _ -> None)
                 in
                 down (indexed st arg struc) arg labs))
        (labels_below arg p))
    arguments

(* The argument that [parameter_fields] places [p] at or below: the module
   bound to the parameter a term of [m] names [p] through. [None] where [p]
   lies below no such argument. A reference below the argument is read in the
   view [Scope m], where [scoped] reads the argument's own declaration; only
   whether the walk classifies the argument ([Mod_impl.Absent] or not) and
   whether the declaration in scope gives the reference a body decide which
   views it is read in. *)
let parameter_argument st m p =
  let arguments = (implementation st m).arguments in
  List.find_map (fun arg -> Option.map (fun _ -> arg) (labels_below arg p)) arguments

(* The fields of the module at [p] as they were in scope where a term of
   the module at [m] was typed, and whether that declaration is [p]'s own
   implementation (a plain structure all the way down, [scope_walk]'s
   [implemented]; [false] through a parameter, whose argument
   [reference_views] classifies for itself), cached for the state where no
   taint decided it ([Module_gate.keep_unless_tainted]): as the
   own declaration of an argument the term names [p] through gives them
   ([parameter_fields]), else below the innermost module on [p]'s path
   that encloses that term ([anchor], [scope_walk]). [None] where neither
   places [p]. *)
let scoped st m p =
  let at_m = Option.default ModPath.Map.empty (ModPath.Map.find_opt m st.scopes) in
  match ModPath.Map.find_opt p at_m with
  | Some found -> found
  | None ->
    Module_gate.keep_unless_tainted st (fun () ->
        match parameter_fields st m p with
        | Some fields -> Option.map (fun fields -> (fields, false)) fields
        | None ->
          let typing = typing_modules st m in
          Option.bind (anchor typing p) (fun e -> scope_walk st typing ModPath.Set.empty e p))
      (fun found -> st.scopes <- ModPath.Map.add m (ModPath.Map.add p found at_m) st.scopes)

(* [get]'s answer for [kn] in the fields of its module ([fields_of_mp]), or,
   where those do not hold it, in the implementation the walk reads that
   module in, inside an application ([body_fields]): a field that the
   sealing type hides, such as a sibling of the module that names it, or a
   field of a sealed application of a functor declared with no body, with
   the type that functor gives it. *)
let in_impl st get kn =
  let mp, lab = KerName.repr kn in
  let found = match fields_of_mp st mp with
    | fields -> get fields lab
    | exception Not_found -> None
  in
  if Option.has_some found then found
  else Option.bind (body_fields st mp) (fun fields -> get fields lab)

(* Whether [c] names no constant of its own, a ground manifest: a transparent
   body that an alias or an identity application's type can give a field in
   place of the source module's implementation, which it hides. *)
let rec no_constant c = match Constr.kind c with
  | Constr.Const _ -> false
  | _ -> Constr.fold (fun named c -> named && no_constant c) true c

(* The field [kn] names in the implementation of the source module that the
   alias or the identity application [kn]'s module leads to ([resolution]),
   whose own implementation a ground manifest that link's type gives [kn]
   stands in place of. The source must lie under no functor application:
   where it does, its implementation is the functor's body, which this
   reading does not enter. [None] where [kn]'s module is no such link, where
   it leads to no module or to one under an application, or where that
   implementation does not declare [kn]. [lookup_constant] reads this behind
   the manifest only inside a reading that went through a functor
   application: where [kn]'s own module is read through one (the
   implementation view), or where [kn] is read in the scope of a module read
   through one (a view [Scope _] an application's reading made); a reference
   read under no application keeps its public manifest. *)
let manifest_source st kn =
  let mp, lab = KerName.repr kn in
  if not (algebraic st mp) then None
  else match resolution st mp with
    | Mod_impl.Module { path = source; _ }
      when not (ModPath.equal source mp) && not (through_application st source) ->
      (match fields_of_mp st source with
       | fields -> find_constant fields lab
       | exception Not_found -> None)
    | Mod_impl.Module _ | Mod_impl.Functor_body _ | Mod_impl.No_body -> None

(* The hidden source implementation behind a ground manifest [cb] that an
   alias or an identity application's type gives [kn] ([manifest_source]),
   read only inside a reading that went through a functor application: where
   the module [through] is read through one. [cb] must be a ground manifest
   ([no_constant]) in an algebraic module; [None] otherwise. *)
let manifest_behind st kn cb through =
  match cb.const_body with
  | Def c
    when algebraic st (KerName.modpath kn) && no_constant c
         && through_application st through ->
    manifest_source st kn
  | _ -> None

(* A public term uses its final-environment declaration. When that declaration
   has no body, its proof witness is the implementation. A term already
   reached from an implementation keeps that implementation view where an
   implementation declares the object, and takes the environment's
   declaration, in the public view, elsewhere. A term read in a view
   [Scope m] takes the declaration that was in scope where the terms of [m]
   were typed ([scoped]), and, where that declaration has no body, the
   implementation's as its proof witness. Which view a reference of a
   declaration is read in is [reference_views]'s decision alone, which
   gives [Scope m] only where [scoped] places the reference: a reference
   read in that view that it does not place is read as one in the
   implementation view. The user name, not its canonical target, selects a
   transparent Include alias. A state with no [earlier] state reads as
   [Earlier] does. *)
let rec lookup_constant st view kn =
  let impl () =
    match in_impl st find_constant (Constant.user kn) with
    | Some cb as found ->
      (* A ground manifest ([no_constant]) that an alias or an identity
         application's type gives [kn] stands in place of the source module's
         implementation; where [kn]'s module is read through a functor
         application, read that implementation, which it hides, so the view
         names what it reaches (check_closure.mli, the read-implementation
         rule). The source is read where [resolution] places it. *)
      (match manifest_behind st (Constant.user kn) cb (KerName.modpath (Constant.user kn)) with
       | Some _ as src -> src
       | None -> found)
    | None -> None
  in
  match st.earlier, view with
  | None, _ -> Earlier.lookup_constant st view kn
  | Some _, Public ->
    if Environ.mem_constant kn st.env then
      let cb = Environ.lookup_constant kn st.env in
      if Declareops.constant_has_body cb then Some (Public, cb)
      else match impl () with
        | Some cb -> Some (Implementation, cb)
        | None -> Some (Public, cb)
    else Option.map (fun cb -> (Implementation, cb)) (impl ())
  | Some _, Implementation ->
    (match impl () with
     | Some cb -> Some (Implementation, cb)
     | None -> Option.map (fun cb -> (Public, cb)) (Environ.lookup_constant_opt kn st.env))
  | Some _, Scope m ->
    let mp, lab = KerName.repr (Constant.user kn) in
    match Option.bind (scoped st m mp) (fun (fields, _) -> find_constant fields lab) with
    | Some cb when Declareops.constant_has_body cb ->
      (* where [m] is read through a functor application and the scoped
         declaration is a ground manifest an alias's type gives [kn], read the
         source implementation it hides, as the implementation view does. *)
      (match manifest_behind st (Constant.user kn) cb m with
       | Some src -> Some (view, src)
       | None -> Some (view, cb))
    | Some cb ->
      (match impl () with
       | Some cb -> Some (Implementation, cb)
       | None -> Some (view, cb))
    | None -> lookup_constant st Implementation kn

(* As [lookup_constant], for an inductive block. *)
let rec lookup_mind st view mind =
  let impl () = in_impl st find_mind (MutInd.user mind) in
  match st.earlier, view with
  | None, _ -> Earlier.lookup_mind st view mind
  | Some _, Public ->
    if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
    else Option.map (fun mib -> (Implementation, mib)) (impl ())
  | Some _, Implementation ->
    (match impl () with
     | Some mib -> Some (Implementation, mib)
     | None ->
       if Environ.mem_mind mind st.env then Some (Public, Environ.lookup_mind mind st.env)
       else None)
  | Some _, Scope m ->
    let mp, lab = KerName.repr (MutInd.user mind) in
    match Option.bind (scoped st m mp) (fun (fields, _) -> find_mind fields lab) with
    | Some mib -> Some (view, mib)
    | None -> lookup_mind st Implementation mind

(* The views the references [refs] of the declaration of an object of the
   module at [mp], selected in [declaration_view], are read in, by the rule
   check_closure.mli states:
   [lookup_constant] and [lookup_mind] then read each reference in each view
   this gives it, and a reference can be given two views, so the walk names
   what each reaches. A reference of a declaration read in the implementation
   view keeps that view unless an application is read, at [mp] or at the
   reference's own module ([through_application]); then,
   where a module above it encloses the term ([anchor]) and the term was
   typed inside the reference's module ([typed_inside]) with the
   implementation reading ([in_impl]) declaring it, it reads the
   implementation view, with the public declaration where a sealing type
   gives the reference a manifest body or a constructor type. A reference the
   term makes through a parameter of a
   functor whose body or result type it was typed in ([parameter_fields])
   takes the argument's own declaration ([Scope mp]), read where the
   application names the argument ([scoped]): its own body for a plain
   structure, its seal for a sealed module, its target for an alias, its
   functor's result for an application, its type for a declared module; the
   implementation is read with it, naming what each reaches, a plain
   structure's ([declared st arg] is [Mod_impl.Structure]) included, since a
   sealed submodule of it can hide a field's implementation behind a manifest
   body. Where the walk cannot classify the
   argument's declaration ([Absent]) or the declaration in scope does not
   declare the reference ([in_scope obj] is [None]), it reads that
   declaration, the environment's and the implementation, and names each
   (fail closed). A reference of a declaration read in the public view of a
   module an application reads ([through_application]) takes that same
   argument reading where the application makes it through a parameter, and
   keeps the public view otherwise, since no application is
   read at it. Any other reference of a declaration read in the implementation
   view, below a module that encloses the term, takes the declaration in scope
   ([Scope mp]) where [scoped] places it, with the implementation, and with the
   public declaration where the declaration in scope follows an alias or an
   identity application (not the reference's own implementation, a plain
   structure all the way down, [scoped]'s flag); or the implementation view
   where that declaration has no body or the term was typed inside the module;
   and a reference below no enclosing module takes the environment's
   declaration where that has a body. A declaration read in
   a view [Scope m] is one the terms of [m] were typed against: each of its
   references is read as one of a term of [m]. *)
let reference_views st declaration_view mp refs =
  let keep view = List.map (fun obj -> view, obj) (GlobRef.Set_env.elements refs) in
  match st.earlier, declaration_view with
  | None, view -> keep view
  | Some _, ((Public | Implementation | Scope _) as view) ->
    let m, asked = match view with
      | Scope m -> m, false
      | Public | Implementation -> mp, true
    in
    (* A public declaration whose module an application reads
       ([through_application]) is analysed too, but only a reference the
       application makes through a parameter (the argument's manifest) takes
       the implementation with the declaration; every other reference keeps
       the public view, since no application is read at it. *)
    let public_decl = match view with Public -> true | Implementation | Scope _ -> false in
    let typing = lazy (typing_modules st m) in
    let declaration_read = lazy (through_application st m) in
    let public_body = function
      | GlobRef.ConstRef c ->
        (match Environ.lookup_constant_opt c st.env with
         | Some cb -> Declareops.constant_has_body cb
         | None -> false)
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Environ.mem_mind mind st.env
      | GlobRef.VarRef _ -> false
    in
    (* whether the declaration in scope declares [obj]; whether it has a
       body (a bodyless one is read as its proof witness, the implementation,
       as [lookup_constant] reads it in a view [Scope _]); and whether that
       declaration is [obj]'s own implementation (a plain structure all the
       way down, [scoped]'s flag), so that reading it alone already reads the
       implementation *)
    let in_scope = function
      | GlobRef.ConstRef c ->
        let p, lab = KerName.repr (Constant.user c) in
        Option.bind (scoped st m p) (fun (fields, impl) ->
            Option.map (fun cb -> (Declareops.constant_has_body cb, impl)) (find_constant fields lab))
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        let p, lab = KerName.repr (MutInd.user mind) in
        Option.bind (scoped st m p) (fun (fields, impl) ->
            Option.map (fun _ -> (true, impl)) (find_mind fields lab))
      | GlobRef.VarRef _ -> None
    in
    (* whether the implementation reading declares [obj] *)
    let implemented = function
      | GlobRef.ConstRef c -> Option.has_some (in_impl st find_constant (Constant.user c))
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Option.has_some (in_impl st find_mind (MutInd.user mind))
      | GlobRef.VarRef _ -> false
    in
    let module_of = function
      | GlobRef.ConstRef c -> Some (Constant.modpath c)
      | GlobRef.IndRef (mind, _) | GlobRef.ConstructRef ((mind, _), _) ->
        Some (MutInd.modpath mind)
      | GlobRef.VarRef _ -> None
    in
    let views obj = match module_of obj with
      | None -> [view]
      | Some p when asked && not (Lazy.force declaration_read || through_application st p) ->
        [view]
      | Some p ->
        let typing = Lazy.force typing in
        let inside = lazy (typed_inside st typing p) in
        let implemented = lazy (implemented obj) in
        let outside () =
          if public_body obj && not (Lazy.force inside) then [Public] else [Implementation]
        in
        (* Append the implementation view to a declaration view, where the
           report reads a declaration in place of [obj]'s implementation, so
           the walk names what each reaches; never added twice. *)
        let with_impl views =
          if List.exists (function Implementation -> true | _ -> false) views then views
          else views @ [Implementation]
        in
        let anchored = Option.has_some (anchor typing p) in
        if (not public_decl) && anchored && Lazy.force inside && Lazy.force implemented then
          (* the term was typed inside [obj]'s module, so the implementation
             is read; where a sealing type gives [obj] a manifest body or a
             constructor type (its public declaration), that declaration
             stands in place of the implementation and is read with it. *)
          (if public_body obj then [Public; Implementation] else [Implementation])
        else match parameter_argument st m p with
          | Some arg ->
            (* the argument's own declaration in scope ([Scope m]) stands in
               place of [obj]'s implementation, read where the application
               names the argument; the implementation is read with it, naming
               what each reaches. A plain structure's own body is its
               implementation for its own fields, but a sealed submodule of it
               hides one that a manifest field's body can reach, so the
               implementation is read there too. Where the walk cannot classify
               the argument's declaration ([Absent]) or the declaration in
               scope does not declare [obj] ([None]), the declaration, the
               environment's and the implementation are all read (fail
               closed). *)
            (match in_scope obj with
             | None -> Scope m :: with_impl (outside ())
             | Some (has_body, _) ->
               (match declared st arg with
                | Mod_impl.Absent -> Scope m :: with_impl (outside ())
                | Mod_impl.Structure | Mod_impl.Sealed | Mod_impl.Alias _
                | Mod_impl.Expression ->
                  if has_body then with_impl [Scope m] else with_impl (outside ())))
          | None ->
            if public_decl then [view]
            else if not anchored then outside ()
            else (match in_scope obj with
                | Some (true, is_impl) ->
                  if is_impl then [Scope m]
                  else (match link st p with
                        | Source _ -> Scope m :: with_impl (outside ())
                        | Application | No_link -> with_impl [Scope m])
                | Some (false, _) -> if Lazy.force implemented then [Implementation] else [Scope m]
                | None -> if Lazy.force inside then [Implementation] else [Public; Implementation])
    in
    let public, implementation, scope =
      GlobRef.Set_env.fold (fun obj sets ->
          List.fold_left (fun (public, implementation, scope) view ->
              match view with
              | Public -> GlobRef.Set_env.add obj public, implementation, scope
              | Implementation -> public, GlobRef.Set_env.add obj implementation, scope
              | Scope _ -> public, implementation, GlobRef.Set_env.add obj scope)
            sets (views obj))
        refs GlobRef.Set_env.(empty, empty, empty)
    in
    List.map (fun obj -> Public, obj) (GlobRef.Set_env.elements public)
    @ List.map (fun obj -> Implementation, obj) (GlobRef.Set_env.elements implementation)
    @ List.map (fun obj -> Scope m, obj) (GlobRef.Set_env.elements scope)
