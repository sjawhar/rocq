(* Rows U4 (u4) to U8 (u8), F37 (f37) and F38 (f38) of
   misc/statement_report_functor.sh, in the library T.Al: a module that a
   module alias or an identity functor makes another name for. U4 to U8
   read it at a submodule (U4, U5, U7) or at a target that no
   implementation leads to (U6, U8); F37 and F38 at an application. The
   report reads each where the module it names declares it: U4 names
   A.Sub's axiom, T.Al.A.Sub.ax, and its unguarded fixpoint as the alias
   holds it, T.Al.C.Sub.loop, where Print Assumptions names both under C;
   U5 and U7 are closed, as Print Assumptions says; U6 and U8 name the
   parameter of the declared module DM, T.Al.DM.Sub.x, where Print
   Assumptions names the sealed parameter of C6 and of E; F37 and F38 name
   the axiom of B's functor body, T.Al.B.a, where Print Assumptions names
   it under CB and EB. *)
Set Printing Fully Qualified.
Module Type S. Parameter x : nat. End S.
Module Type T. Declare Module Sub : S. End T.
Module A.
  Module Sub.
    Axiom ax : nat.
    #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n.
    Definition x := ax + (fun _ => 0) loop.
  End Sub.
End A.

(* U4: a submodule of a sealed alias *)
Module C : T := A.
Definition u4 := C.Sub.x.
Print Assumptions u4.

(* U5: a submodule of an alias in a sealed module's implementation *)
Module A5. Module Sub. Definition x := 0. End Sub. End A5.
Module Type OS. Parameter y : nat. End OS.
Module Outer : OS. Module C := A5. Definition y := C.Sub.x. End Outer.
Definition u5 := Outer.y.
Print Assumptions u5.

(* U6: an alias whose target is a submodule of a declared module *)
Declare Module DM : T.
Module C6 : S := DM.Sub.
Definition u6 := C6.x.
Print Assumptions u6.

(* U7: a sealed submodule of an unsealed alias, from an implementation
   body *)
Module A2. Module Sub : S. Definition x := 0. End Sub. End A2.
Module Ci := A2.
Module Sv : S. Definition x := Ci.Sub.x. End Sv.
Definition u7 := Sv.x.
Print Assumptions u7.

(* U8: an identity functor applied to a submodule of a declared module *)
Module Id (X : S) := X.
Module E : S := Id DM.Sub.
Definition u8 := E.x.
Print Assumptions u8.

(* F37: a sealed alias of an application; F38: a sealed identity
   application of it *)
Module Type ST. Parameter q : nat. End ST.
Module FTh (X : S) : ST. Axiom a : nat. Definition q := a. End FTh.
Module B := FTh A5.Sub.
Module CB : ST := B.
Definition f37 := CB.q.
Print Assumptions f37.
Module IdT (X : ST) := X.
Module EB : ST := IdT B.
Definition f38 := EB.q.
Print Assumptions f38.
