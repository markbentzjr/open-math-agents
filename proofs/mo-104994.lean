import OMAStatements.S_mo_104994
import Mathlib

open Ideal OMA.S_mo_104994

private theorem radical_prime {R : Type} [CommRing R] {I : Ideal R}
    (hI : I ≠ ⊤) (h : DetectsSquare I) : I.radical.IsPrime := by
  apply Ideal.isPrime_iff.mpr
  refine ⟨fun ht => hI (Ideal.radical_eq_top.mp ht), ?_⟩
  intro a b hab
  obtain ⟨k, hk⟩ := hab
  have hm : a^(k+k) * b^(k+k) ∈ I^2 := by
    have he : a^(k+k) * b^(k+k) = (a*b)^k * (a*b)^k := by
      simp only [pow_add, mul_pow]
      ac_rfl
    rw [he, pow_two]
    exact Ideal.mul_mem_mul hk hk
  exact (h _ _ hm).imp (fun ha => ⟨_, ha⟩)
    (fun hb => ⟨_, hb⟩)

private theorem detects_power {R : Type} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (hP : P.IsPrime) (hb : P ≠ ⊥) (n : ℕ) : DetectsSquare (P^n) := by
  intro a b hab
  let A : Ideal R := Ideal.span {a}
  let B : Ideal R := Ideal.span {b}
  have hd : P^(n+n) ∣ A*B := by
    rw [Ideal.dvd_iff_le, show A*B = Ideal.span {a*b} by
      simp [A, B, Ideal.span_singleton_mul_span_singleton], Ideal.span_singleton_le_iff_mem,
      pow_add, ← pow_two]
    exact hab
  have hm := pow_dvd_iff_le_emultiplicity.mp hd
  rw [emultiplicity_mul (Ideal.prime_of_isPrime hb hP)] at hm
  have ht : P^n ∣ A ∨ P^n ∣ B := by
    by_contra! h
    have hA : emultiplicity P A < (n : ℕ∞) :=
      lt_of_not_ge fun hA => h.1 (pow_dvd_iff_le_emultiplicity.mpr hA)
    have hB : emultiplicity P B < (n : ℕ∞) :=
      lt_of_not_ge fun hB => h.2 (pow_dvd_iff_le_emultiplicity.mpr hB)
    have hlt := ENat.add_lt_add hA hB
    exact (not_lt_of_ge hm) (by simpa using hlt)
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le] at ht
  exact ht.imp (fun ha => (Ideal.span_singleton_le_iff_mem _).mp ha)
    (fun hb => (Ideal.span_singleton_le_iff_mem _).mp hb)

theorem OMA.solution : type_of% @OMA.S_mo_104994.main := by
  refine ⟨fun R _ I ht h => radical_prime ht h, ?_⟩
  intro R _ _ I h0 ht
  constructor
  · intro h
    let P := I.radical
    have hP : P.IsPrime := radical_prime ht h
    have hP0 : P ≠ ⊥ := by
      intro hp
      exact h0 (bot_unique (hp ▸ Ideal.le_radical))
    have : P.IsMaximal := hP.isMaximal hP0
    obtain ⟨Q, hjoin, hsplit⟩ := Ideal.eq_prime_pow_mul_coprime h0 P
    have hIQ : I ≤ Q := hsplit ▸ Ideal.mul_le_right
    have hQ : Q = ⊤ := by
      apply Ideal.radical_eq_top.mp
      exact top_unique (hjoin ▸ sup_le (Ideal.radical_mono hIQ) Ideal.le_radical)
    rw [hQ, Ideal.mul_top] at hsplit
    refine ⟨P, _, hP, ?_, hsplit⟩
    by_contra! hz
    exact ht (by simpa [Nat.eq_zero_of_le_zero hz] using hsplit)
  · rintro ⟨P, n, hP, hn, rfl⟩
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      exact h0 (by simp [hn.ne'])
    exact detects_power P hP hP0 n