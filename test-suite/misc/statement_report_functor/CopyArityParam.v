(* Row V18 of misc/statement_report_functor.sh, compiled with -noinit as
   T.CopyArityParam, then forged by this directory's forge.ml (shape
   copyarity_param): CopyArity.v's shape (row V17), except that E declares
   Parameter p : nat, Z defines p, and ST (X : E) declares helper and
   q : (fun _ : nat => nat) X.p, so that q's declared type names FF's
   parameter X. The forge gives Sub.FF one more parameter in O's stored
   type, Declare Module FF (X Y : E) : ST X, while O's hidden Sub.FF and
   both applications (R := N.FF X in Wrap's body behind W := Wrap Z, and
   R2 := N2.FF Z directly) keep one, and each field keeps its body. The
   text's parameters do not fit the one argument, so the copy keeps only
   the renaming of FF's path and binds no parameter; q's declared type then
   names X.p, a parameter that no argument binds. What row V18 asserts is
   in its header in misc/statement_report_functor.sh. helper is kept so
   that this library differs from CopyArity.v only in p, ST's parameter
   and q's type. *)
Inductive nat : Set := zero.
Module Type E. Parameter p : nat. End E.
Module Z : E. Definition p : nat := zero. End Z.
Module Type ST (X : E).
  Parameter helper : nat.
  Parameter q : (fun _ : nat => nat) X.p.
End ST.
Module Type SUB. Declare Module FF (X : E) : ST X. End SUB.
Module Type U. Declare Module Sub : SUB. End U.
Module O : U.
  Module Sub.
    Module FF (X : E) : ST X.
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
