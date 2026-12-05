import OMAStatements.S_oeis_a273770

open OMA.S_oeis_a273770

private theorem diagonal_stop (n p : ℕ) (hp : p.Prime) : p ∈ stops n p := by
  change ¬ (p + (2*n+1)*p + p^2).Prime
  rw [show p + (2*n+1)*p + p^2 = p*(1+(2*n+1)+p) by ring]
  exact Nat.not_prime_mul hp.ne_one (by have := hp.two_le; omega)

private theorem first_least (n p : ℕ) (hp : p.Prime) : IsLeast (stops n p) (first n p) :=
  ⟨Nat.sInf_mem ⟨_, diagonal_stop n p hp⟩, fun _ hx => Nat.sInf_le hx⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a273770.main := by
  constructor
  · intro n
    refine ⟨fun p hp _ => first_least n p hp, ?_⟩
    let S := {d : ℕ | ∃ p : ℕ, p.Prime ∧ p^10 < 10^(50+n) ∧ first n p = d}
    have bounded : BddAbove S := by
      refine ⟨10^(50+n), ?_⟩
      rintro d ⟨p,hp,hl,rfl⟩
      have hf := (first_least n p hp).2 (diagonal_stop n p hp)
      have hpow : p ≤ p^10 := Nat.le_self_pow (by decide) p
      omega
    apply bounded.exists_isGreatest_of_nonempty
    refine ⟨first n 2, 2, Nat.prime_two, ?_, rfl⟩
    calc
      2^10 < (10 : ℕ)^50 := by decide
      _ ≤ 10^(50+n) := Nat.pow_le_pow_right (by decide) (by omega)
  · intro hc n L
    let c := 2*n+1
    let H := (Finset.range (L+1)).image fun x => c*x+x^2
    have adm (m : ℕ) (hm : m.Prime) : ∃ t : ℕ, ∀ h ∈ H, ¬ m ∣ t+h := by
      letI : Fact m.Prime := ⟨hm⟩
      let f (z : ZMod m) := (c : ZMod m)*z+z^2
      have ns : ¬ Function.Surjective f := by
        intro hs
        have inj := Finite.injective_iff_surjective.mpr hs
        have eqn (z : ZMod m) : z = -(c : ZMod m)-z := inj (by dsimp [f]; ring)
        have hc0 : (c : ZMod m) = 0 := by linear_combination (eqn 0)
        have htwo : (2 : ZMod m) = 0 := by linear_combination (eqn 1) - hc0
        have hd : m ∣ c := (ZMod.natCast_eq_zero_iff c m).mp hc0
        have hd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp htwo
        rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with he|he
        · exact hm.ne_one he
        · subst m
          change 2 ∣ 2*n+1 at hd
          omega
      obtain ⟨b,hb⟩ : ∃ b, ∀ z, f z ≠ b := by simpa [Function.Surjective] using ns
      refine ⟨(-b).val, ?_⟩
      intro h hh hd
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hh
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      apply hb (x : ZMod m)
      dsimp [f]
      linear_combination hz
    obtain ⟨p,_,pr⟩ := hc H adm 0
    have hall (x : ℕ) (hx : x ≤ L) : (value n p x).Prime := by
      simpa only [value, c, Nat.add_assoc] using
        pr _ (Finset.mem_image_of_mem (fun t => c*t+t^2) (Finset.mem_range.mpr (by omega : x < L+1)))
    have hp : p.Prime := by simpa [value] using hall 0 (Nat.zero_le _)
    refine ⟨p,hp,?_,hall⟩
    by_contra! hl
    exact (first_least n p hp).1 (hall _ hl)
