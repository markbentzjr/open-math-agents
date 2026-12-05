import FormalConjectures.GreensOpenProblems.«44»

/-!
Disproof of `Green44.green_44`: take `N = 100000` and the 1000 smallest primes
`p i ∈ [20003, 30161]` (so `p 999 ^ 10 < N ^ 9`). Choosing `A i = {10002, ..., 10001 + p i / 2}`
leaves every `x ∈ [1, 10001]` unsieved, contradicting `10 * remaining.card ≤ N`.
-/

namespace Green44Disproof

def L := ((List.range 10159).map (· + 20003)).filter fun q =>
  (List.range 174).all fun m => m < 2 || q % m != 0

lemma L_len : L.length = 1000 := by decide +kernel

lemma mem_L {q : ℕ} (hq : q ∈ L) : 20003 ≤ q ∧ q ≤ 30161 ∧ q.Prime := by
  have hm := List.mem_filter.1 hq
  obtain ⟨k, hk, hkq⟩ := List.mem_map.1 hm.1
  rw [List.mem_range] at hk
  refine ⟨by omega, by omega, Nat.prime_def_le_sqrt.2 ⟨by omega, fun m hm2 hle hdvd => ?_⟩⟩
  have h174 : m < 174 := by have := Nat.le_sqrt.1 hle; nlinarith
  have hchk := List.all_eq_true.1 hm.2 m (List.mem_range.2 h174)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  exact (hchk.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)

def p (i : Fin 1000) : ℕ := L[i.1]'(by rw [L_len]; exact i.2)

lemma p_props (i : Fin 1000) : 20003 ≤ p i ∧ p i ≤ 30161 ∧ (p i).Prime :=
  mem_L (List.getElem_mem _)

lemma p_mono : StrictMono p := fun i j hij =>
  (List.pairwise_iff_getElem.1 <| (List.pairwise_lt_range.map (f := (· + 20003)) (fun _ _ h => by omega)).filter _)
    i.1 j.1 _ _ hij

lemma main (q : Fin 1000 → ℕ) (hprops : ∀ i, 20003 ≤ q i ∧ q i ≤ 30161 ∧ (q i).Prime)
    (hm : StrictMono q) : ¬ (type_of% @Green44.green_44) := by
  intro H
  let A (i : Fin 1000) : Finset (ZMod (q i)) :=
    (Finset.range (q i / 2)).image fun j => ((10002 + j : ℕ) : ZMod (q i))
  have hb : q 999 ^ 10 < 100000 ^ 9 :=
    (Nat.pow_le_pow_left (hprops 999).2.1 10).trans_lt (by norm_num)
  have hcard (i : Fin 1000) : (A i).card = q i / 2 := by
    have hlo := (hprops i).1
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have := (ZMod.natCast_eq_natCast_iff' ..).1 hab
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have h := H 100000 q A (fun i => (hprops i).2.2) hm hb hcard
  have hsub : Finset.Icc 1 10001 ⊆ (Finset.Icc 1 100000).filter fun x => ∀ i, (x : ZMod (q i)) ∉ A i := by
    intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hx.1, by omega⟩, fun i hi => ?_⟩
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range] at hj
    have hlo := (hprops i).1
    have := (ZMod.natCast_eq_natCast_iff' ..).1 hjx
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at hc; omega

end Green44Disproof

theorem OMA.disproof : ¬ (type_of% @Green44.green_44) :=
  Green44Disproof.main Green44Disproof.p Green44Disproof.p_props Green44Disproof.p_mono
