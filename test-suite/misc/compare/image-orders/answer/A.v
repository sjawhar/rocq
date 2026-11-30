(* Rows 12, 14, 15, 16 and 17 of dispatch://BET-1997's table, with no
   tolerance. u and u2 are the challenge's own levels, and the challenge
   puts u below u2. v, w and L's levels a1 to a6 and b are the IMAGE's,
   which the image leaves apart. Each bad answer fails every theorem.

   answer               the challenge's file, thm and thm2 Admitted
                        (permitted): passes
   bad-own-and-image    adds u < w and v < w (row 14): the reason names
                        both, in sorted order
   bad-four             adds a1 to a4 below b (row 15): the reason names
                        all 4
   bad-five             adds a1 to a5 below b (row 16): the reason names
                        all 5
   bad-six              adds a1 to a6 below b (row 17): the reason names 5
                        and "(and 1 more)"
   bad-drops-challenge  adds v < w and puts u2 <= u in place of u < u2
                        (row 12): the challenge-to-answer direction fails
                        first, on u < u2 *)

Require Img.V.
Require Img.W.
Require Img.L.

Monomorphic Universe u.
Monomorphic Universe u2.

Monomorphic Constraint u < u2.

Monomorphic Definition su : Type@{u} := nat.
Monomorphic Definition su2 : Type@{u2} := nat.

Theorem thm : True.
Proof.
Admitted.

Theorem thm2 : True.
Proof.
Admitted.
