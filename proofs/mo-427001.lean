import OMAStatements.S_mo_427001
import Mathlib

open OMA.S_mo_427001

theorem OMA.solution : type_of% @OMA.S_mo_427001.main := by
  intro r
  classical
  let q := Nat.nth Nat.Prime r
  have hc : ((Finset.range q).filter Nat.Prime).card = r := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  constructor
  · refine ⟨↑(Finset.Ico (0 : ℤ) q), ⟨_, hc, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro a ha b hb hab p hprime hd
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hab))
      simp only [Int.natAbs_natCast] at hle
      have habs := Int.natAbs_eq (b-a)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rcases habs with h | h <;> omega), hprime⟩
    · rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
      simp [q]
  · rintro k ⟨S, ⟨P, hP, _, hs⟩, rfl⟩
    let T := (Finset.range (q+1)).filter Nat.Prime
    have hT : T.card = r+1 := by
      unfold T
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _
    obtain ⟨p, hp, hnot⟩ : ∃ p ∈ T, p ∉ P := by
      by_contra! h
      have := Finset.card_le_card (show T ⊆ P from h)
      omega
    obtain ⟨hpRange, hprime⟩ := Finset.mem_filter.mp hp
    have hpq' : p ≤ q := by simpa using Finset.mem_range.mp hpRange
    have : NeZero p := ⟨hprime.ne_zero⟩
    have hinj : Set.InjOn (fun x : ℤ => (x : ZMod p)) S := by
      intro a ha b hb heq
      by_contra hne
      exact hnot (hs a ha b hb hne p hprime ((ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp heq))
    have hle := Set.encard_le_encard_of_injOn (Set.mapsTo_univ _ _) hinj
    have H : S.encard ≤ (p : ENat) := by simpa [ENat.card_eq_coe_fintype_card, ZMod.card] using hle
    exact H.trans (by exact_mod_cast hpq')
