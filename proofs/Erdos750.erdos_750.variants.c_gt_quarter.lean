import FormalConjectures.ErdosProblems.«750»
open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @Erdos750.erdos_750.variants.c_gt_quarter := by
  classical
  intro c hc
  let V := ULift {p : ℕ × ℕ // p.1 < p.2}
  let G : SimpleGraph V := {
    Adj u v := u.down.1.2 = v.down.1.1 ∨ v.down.1.2 = u.down.1.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => u.down.2.ne (h.elim Eq.symm Eq.symm)⟩ }
  refine ⟨V, G, ?_, fun m S hm hSm => ?_⟩
  · by_contra h
    obtain ⟨k, ⟨col⟩⟩ := G.chromaticNumber_ne_top_iff_exists.mp h
    let pal (a : ℕ) : Set (Fin k) := {cl | ∃ b : ℕ, ∃ hab : a < b, col ⟨⟨(a, b), hab⟩⟩ = cl}
    have sep (a b : ℕ) (hab : a < b) : pal a ≠ pal b := fun he => by
      have hmb : col ⟨⟨(a, b), hab⟩⟩ ∈ pal b := by rw [← he]; exact ⟨b, hab, rfl⟩
      obtain ⟨d, hbd, e⟩ := hmb
      exact col.valid (v := ⟨⟨(b, d), hbd⟩⟩) (w := ⟨⟨(a, b), hab⟩⟩) (.inr rfl) e
    haveI : Finite ℕ := Finite.of_injective pal fun a b h => by
      rcases lt_trichotomy a b with h1 | rfl | h1
      · exact (sep a b h1 h).elim
      · rfl
      · exact (sep b a h1 h.symm).elim
    exact not_finite ℕ
  · have hf : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
    let s := hf.toFinset
    have hs : s.card = m := (Set.ncard_eq_toFinset_card S hf).symm.trans hSm
    let t := s.image (fun v => v.down.1.1) ∪ s.image (fun v => v.down.1.2)
    let cut (d : Finset ℕ) := s.filter fun v => v.down.1.1 ∈ d ∧ v.down.1.2 ∉ d
    have lm (v : V) (hv : v ∈ s) : v.down.1.1 ∈ t := mem_union_left _ (mem_image_of_mem _ hv)
    have rm (v : V) (hv : v ∈ s) : v.down.1.2 ∈ t := mem_union_right _ (mem_image_of_mem _ hv)
    have ht : 2 ≤ t.card := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < s.card)
      exact (card_pair v.down.2.ne).symm.trans_le (card_le_card fun x hx => by
        rcases mem_insert.mp hx with rfl | hx; · exact lm v hv
        · exact mem_singleton.mp hx ▸ rm v hv)
    have hcuts : ∀ {a b}, a ∈ t → b ∈ t → a ≠ b →
        (t.powerset.filter fun d => a ∈ d ∧ b ∉ d).card = 2 ^ (t.card - 2) := fun {a b} ha hb hab => by
      calc _ = ((t.erase a).erase b).powerset.card := card_bij (fun d _ => d.erase a)
            (fun d hd => by obtain ⟨hd, _, hdb⟩ := mem_filter.mp hd
                            exact mem_powerset.mpr (subset_erase.mpr ⟨erase_subset_erase a (mem_powerset.mp hd), notMem_mono (erase_subset a d) hdb⟩))
            (fun d hd e he h => by simpa [(mem_filter.mp hd).2.1, (mem_filter.mp he).2.1] using congrArg (insert a) h)
            (fun d hd => by obtain ⟨hdt, hdb⟩ := subset_erase.mp (mem_powerset.mp hd)
                            exact ⟨insert a d, mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (hdt.trans (erase_subset a t))),
                              mem_insert_self _ _, by simp [hab.symm, hdb]⟩, by simp [notMem_mono hdt (notMem_erase a t)]⟩)
        _ = _ := by rw [card_powerset, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, Nat.sub_sub]
    have hsum : ∑ d ∈ t.powerset, (cut d).card = m * 2 ^ (t.card - 2) := by
      calc _ = ∑ v ∈ s, (t.powerset.filter fun d => v.down.1.1 ∈ d ∧ v.down.1.2 ∉ d).card := by simp only [cut, card_filter]; rw [sum_comm]
        _ = ∑ _v ∈ s, 2 ^ (t.card - 2) := sum_congr rfl fun v hv => hcuts (lm v hv) (rm v hv) v.down.2.ne
        _ = _ := by simp [hs]
    have h4 : 2 ^ t.card = 4 * 2 ^ (t.card - 2) := by conv_lhs => rw [show t.card = 2 + (t.card - 2) by omega, pow_add]; norm_num
    obtain ⟨d, _, hdc⟩ : ∃ d ∈ t.powerset, m ≤ 4 * (cut d).card := exists_le_of_sum_le (powerset_nonempty _) <| by
      simp only [sum_const, card_powerset, nsmul_eq_mul, ← mul_sum, hsum, h4]; exact le_of_eq (by ac_rfl)
    refine ⟨(cut d : Set V), fun v hv => hf.mem_toFinset.mp (mem_filter.mp hv).1,
      fun u hu v hv _ hadj => by
        obtain ⟨_, hua, hub⟩ := mem_filter.mp hu; obtain ⟨_, hva, hvb⟩ := mem_filter.mp hv
        rcases hadj with h | h; exact hub (h ▸ hva); exact hvb (h ▸ hua), ?_⟩
    have hdc' : (m : ℝ) ≤ 4 * ((cut d).card : ℝ) := by exact_mod_cast hdc
    have hc' : (1 / 4 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    rw [tsub_le_iff_right, Set.ncard_coe_finset]
    exact_mod_cast (show (m : ℝ) / 2 ≤ ((cut d).card : ℝ) + (c : ℝ) * m by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc'.le) (Nat.cast_nonneg (α := ℝ) m)])
