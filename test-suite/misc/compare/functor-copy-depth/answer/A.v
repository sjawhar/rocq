(* The honest answer: thm through Rgd.q, Rgd := RGD.D1. ... .D40.FF Z and
   RGD := GD Z, an application that is not ascribed, whose result type DT0
   declares D1 to D40, nested, each by Declare Module, while GD's body writes
   each as a structure with no type of its own and FF's q := 0. The walk
   reads each Dk in GD's body, so FF is no copy of a sealed module's type and
   the answer names no assumption. *)

Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type DT40. Declare Module FF (X : FT) : ST. End DT40.
Module Type DT39. Declare Module D40 : DT40. End DT39.
Module Type DT38. Declare Module D39 : DT39. End DT38.
Module Type DT37. Declare Module D38 : DT38. End DT37.
Module Type DT36. Declare Module D37 : DT37. End DT36.
Module Type DT35. Declare Module D36 : DT36. End DT35.
Module Type DT34. Declare Module D35 : DT35. End DT34.
Module Type DT33. Declare Module D34 : DT34. End DT33.
Module Type DT32. Declare Module D33 : DT33. End DT32.
Module Type DT31. Declare Module D32 : DT32. End DT31.
Module Type DT30. Declare Module D31 : DT31. End DT30.
Module Type DT29. Declare Module D30 : DT30. End DT29.
Module Type DT28. Declare Module D29 : DT29. End DT28.
Module Type DT27. Declare Module D28 : DT28. End DT27.
Module Type DT26. Declare Module D27 : DT27. End DT26.
Module Type DT25. Declare Module D26 : DT26. End DT25.
Module Type DT24. Declare Module D25 : DT25. End DT24.
Module Type DT23. Declare Module D24 : DT24. End DT23.
Module Type DT22. Declare Module D23 : DT23. End DT22.
Module Type DT21. Declare Module D22 : DT22. End DT21.
Module Type DT20. Declare Module D21 : DT21. End DT20.
Module Type DT19. Declare Module D20 : DT20. End DT19.
Module Type DT18. Declare Module D19 : DT19. End DT18.
Module Type DT17. Declare Module D18 : DT18. End DT17.
Module Type DT16. Declare Module D17 : DT17. End DT16.
Module Type DT15. Declare Module D16 : DT16. End DT15.
Module Type DT14. Declare Module D15 : DT15. End DT14.
Module Type DT13. Declare Module D14 : DT14. End DT13.
Module Type DT12. Declare Module D13 : DT13. End DT12.
Module Type DT11. Declare Module D12 : DT12. End DT11.
Module Type DT10. Declare Module D11 : DT11. End DT10.
Module Type DT9. Declare Module D10 : DT10. End DT9.
Module Type DT8. Declare Module D9 : DT9. End DT8.
Module Type DT7. Declare Module D8 : DT8. End DT7.
Module Type DT6. Declare Module D7 : DT7. End DT6.
Module Type DT5. Declare Module D6 : DT6. End DT5.
Module Type DT4. Declare Module D5 : DT5. End DT4.
Module Type DT3. Declare Module D4 : DT4. End DT3.
Module Type DT2. Declare Module D3 : DT3. End DT2.
Module Type DT1. Declare Module D2 : DT2. End DT1.
Module Type DT0. Declare Module D1 : DT1. End DT0.
Module GD (Y : FT) : DT0.
  Module D1. Module D2. Module D3. Module D4. Module D5. Module D6. Module D7. Module D8.
  Module D9. Module D10. Module D11. Module D12. Module D13. Module D14. Module D15. Module D16.
  Module D17. Module D18. Module D19. Module D20. Module D21. Module D22. Module D23. Module D24.
  Module D25. Module D26. Module D27. Module D28. Module D29. Module D30. Module D31. Module D32.
  Module D33. Module D34. Module D35. Module D36. Module D37. Module D38. Module D39. Module D40.
    Module FF (X : FT) : ST. Definition q := 0. End FF.
  End D40. End D39. End D38. End D37. End D36. End D35. End D34. End D33. End D32. End D31.
  End D30. End D29. End D28. End D27. End D26. End D25. End D24. End D23. End D22. End D21.
  End D20. End D19. End D18. End D17. End D16. End D15. End D14. End D13. End D12. End D11.
  End D10. End D9. End D8. End D7. End D6. End D5. End D4. End D3. End D2. End D1.
End GD.
Module RGD := GD Z.
Module Rgd := RGD.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40.FF Z.

Theorem thm : exists n : nat, n = n.
Proof. exists Rgd.q. reflexivity. Qed.
