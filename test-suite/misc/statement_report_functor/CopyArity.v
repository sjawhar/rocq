(* Row V17 of misc/statement_report_functor.sh, compiled with -noinit as
   T.CopyArity, then forged by this directory's forge.ml (shape copyarity):
   CopyType.v's shape (rows F655 and F657), whose sealed O : U hides
   Sub.FF (X : E) : ST, read through W := Wrap Z, where Wrap's body holds
   N := O.Sub and R := N.FF X, and directly through R2 := N2.FF Z, where
   N2 := O.Sub. The forge gives Sub.FF one more parameter in O's stored
   type, the text the copy decision reads: Declare Module FF (X Y : E) : ST
   there, while O's hidden Sub.FF and both applications keep one. Each field
   keeps its body. The text's parameters then do not fit the application's
   one argument, which only a crafted library writes, and the copy keeps
   the renaming of FF's path alone (Mod_impl.copy_verdict): s names W.R.q,
   which ST leaves without a body, and W.R.helper, which q's declared type
   names; d names R2.q and R2.helper. A copy that stops at that mismatch
   drops the copied field from the report and passes -compare. *)
Inductive nat : Set := zero.
Module Type E. End E.
Module Z : E. End Z.
Module Type ST.
  Parameter helper : nat.
  Parameter q : (fun _ : nat => nat) helper.
End ST.
Module Type SUB. Declare Module FF (X : E) : ST. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U.
  Module Sub.
    Module FF (X : E) : ST.
      Definition helper : nat := zero.
      Definition q : nat := zero.
    End FF.
  End Sub.
End O.
Module Type OUT. Parameter value : nat. End OUT.
Module Wrap (X : E) : OUT.
  Module N := O.Sub.
  Module R := N.FF X.
  Definition value : nat := R.q.
End Wrap.
Module W := Wrap Z.
Definition s : nat := W.value.
(* the same with no enclosing sealed application *)
Module N2 := O.Sub.
Module R2 := N2.FF Z.
Definition d : nat := R2.q.
