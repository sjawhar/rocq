Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type S. Parameter x : nat. End S.
Module A5. Module Sub. Definition x := 0. End Sub. End A5.
Module Type SInner0. Definition x : nat := 0. End SInner0.
Module Type SA0. Declare Module Inner : SInner0. End SA0.
Module Type SIG2. Declare Module A : SA0. End SIG2.
Module G2 (X : S) : SIG2.
  Module A.
    Module Inner. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End Inner.
  End A.
End G2.
Module RG := G2 A5.Sub.
Module Type SI. Declare Module Inner : S. End SI.
Module C : SI := RG.A.
Definition q := C.Inner.x.
Print Assumptions q.
