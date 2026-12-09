(* Row Y9, compiled with -noinit and forged with c7:
   B.K := B and R := B.K.K.FF Z, keeping K's type and resolver.
   Unlike C7, ST gives q a closed body, so the verdict can name a refusal
   rather than an unpermitted copied assumption. Trigger answers R.Inner;
   its diagnostic algebraic lookup asks fields_of_mp R, whose walk_of R
   is expected to meet B.K.K's refusal in the copy decision. The later
   ordinary read of R.q asks through_application R and resolution R.
   The probe Job must confirm this order; it is not a measured trace. *)
Inductive unit : Set := tt.
Module Type FT. Parameter p : unit. End FT.
Module Z : FT. Definition p := tt. End Z.
Module Type LT. Definition c : Type := Prop. End LT.
Module Leaf : LT. Definition c : Type := Prop. End Leaf.
Module Type ST.
  Definition q : Type := Prop.
  Module Inner : LT := Leaf.
End ST.
Module Type BT. Declare Module FF (Y : FT) : ST. End BT.
Module P.
  Module FF (Y : FT) : ST.
    Definition q : Type := Prop. Module Inner : LT := Leaf.
  End FF.
End P.
Module B.
  Module FF (Y : FT) : ST.
    Definition q : Type := Prop. Module Inner : LT := Leaf.
  End FF.
  Module K : BT := P.
End B.
Module R := B.FF Z.
Module IdLeaf (X : LT) : LT := X.
Module Trigger := IdLeaf R.Inner.
Definition read_at : Type := Trigger.c.
Definition read_ba : Type := R.q.
Definition s : Type := (fun (_ _ : Type) => Prop) read_at read_ba.
