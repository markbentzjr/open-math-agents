import OMAStatements.S_oeis_a353890

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353890.main) := by
 rintro ⟨_, h⟩
 have e:=(h.2.1 29 (by decide) (by decide)).2
 rw [show 2^29+1=177*3033169 by decide,Nat.totient_mul (by decide : Nat.Coprime 177 3033169),show Nat.totient 177=116 by decide,show OMA.S_oeis_a353890.jacobsthal 29=178956971 by decide] at e
 have b:=Nat.totient_le 3033169
 omega
