(* The closure of a theorem walks every declaration of the implementation of
   each sealed module that it reaches: the kernel checks a sealed module's
   signature in the environment of the whole implementation, so the
   signature can rest on a declaration that no term names. The task states
   thm and thm2. G is a sealed module of the task whose implementation hides
   a Parameter, which the config permits by name and which is still no
   declaration the task gives (bad-challenge-hidden). M0 is a sealed module
   of the task that holds the application A of a functor, whose inductive t
   the config permits by name and which is still no declaration the task
   gives (bad-unread-inductive). *)

Require Img.Logic Img.Lib.

Module Type SG.
  Parameter v : nat.
End SG.

Module G : SG.
  Parameter hidden : nat.
  Definition v : nat := 0.
End G.

Module Type EMPTY0.
End EMPTY0.

Module Empty0.
End Empty0.

Module FT0 (Z : EMPTY0).
  Inductive t : Set := tk : t.
End FT0.

Module Type ST0.
  Inductive t : Set := tk : t.
End ST0.

Module Type SM0.
  Declare Module A : ST0.
End SM0.

Module M0 : SM0.
  Module A := FT0 Empty0.
End M0.

Theorem thm : forall n : nat, n + 0 = n.
Proof.
Admitted.

Theorem thm2 : forall n : nat, 0 + n = n.
Proof.
Admitted.
