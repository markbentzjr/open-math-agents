import OMAStatements.S_oeis_a000425

namespace A425W

open Finset Equiv

def ext {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) : Perm (Fin (n+1)) :=
  c.cycleRange.symm * (Perm.decomposeFin.symm (0, q)) * r.cycleRange

theorem ext_r {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) : ext r c q r = c := by
  simp [ext, Perm.mul_apply, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero]

theorem ext_sa {n : ℕ} (r c : Fin (n+1)) (q : Perm (Fin n)) (j : Fin n) :
    ext r c q (r.succAbove j) = c.succAbove (q j) := by
  simp [ext, Perm.mul_apply, Perm.decomposeFin_symm_apply_succ]

theorem ext_surj {n : ℕ} (r c : Fin (n+1)) (p : Perm (Fin (n+1))) (hp : p r = c) :
    ∃ q, ext r c q = p := by
  set X : Perm (Fin (n+1)) := c.cycleRange * p * r.cycleRange.symm with hX
  have hX0 : X 0 = 0 := by simp [hX, Perm.mul_apply, hp, Fin.cycleRange_self]
  refine ⟨(Perm.decomposeFin X).2, ?_⟩
  have h1 : (Perm.decomposeFin X).1 = 0 := by
    have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin X).1 (Perm.decomposeFin X).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
    rw [← this, hX0]
  have h2 : Perm.decomposeFin.symm (0, (Perm.decomposeFin X).2) = X := by
    rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]
  apply Equiv.ext
  intro x
  simp only [ext, Perm.mul_apply, h2]
  simp [hX, Perm.mul_apply]

theorem remove_card {n : ℕ} (r c : Fin (n+1)) (F : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel F] :
    (univ.filter (fun p : Perm (Fin (n+1)) => p r = c ∧ ∀ i, i ≠ r → ¬ F i (p i))).card =
    (univ.filter (fun q : Perm (Fin n) => ∀ i, ¬ F (r.succAbove i) (c.succAbove (q i)))).card := by
  symm
  apply Finset.card_bij (fun q _ => ext r c q)
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨ext_r r c q, ?_⟩
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [ext_sa]
    exact hq j
  · intro q1 _ q2 _ h
    apply Equiv.ext
    intro j
    have := congrArg (fun p : Perm (Fin (n+1)) => p (r.succAbove j)) h
    simp only [ext_sa] at this
    exact Fin.succAbove_right_injective this
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨q, hq⟩ := ext_surj r c p hp.1
    refine ⟨q, ?_, hq⟩
    simp only [mem_filter, mem_univ, true_and]
    intro j
    have := hp.2 (r.succAbove j) (Fin.succAbove_ne r j)
    rw [← hq, ext_sa] at this
    exact this


def Bd {m : ℕ} (x v : Fin m) : Prop := (v : ℕ) = x ∨ (v : ℕ) + 1 = x

instance {m : ℕ} : DecidableRel (@Bd m) := fun x v => by unfold Bd; infer_instance

def U (m : ℕ) : ℕ := (univ.filter (fun e : Perm (Fin m) => ∀ x, ¬ Bd x (e x))).card

def W (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => ∀ x, x ≠ k → ¬ Bd x (e x))).card

def T (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => Bd k (e k) ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def T0 (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => e k = k ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def Tm (m : ℕ) (k : Fin m) : ℕ :=
  (univ.filter (fun e : Perm (Fin m) => (e k : ℕ) + 1 = k ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card

def R0 (m k : ℕ) : ℕ :=
  (univ.filter (fun q : Perm (Fin m) =>
    ∀ i, ¬ ((q i : ℕ) = i ∨ ((q i : ℕ) + 1 = i ∧ (i : ℕ) ≠ k)))).card

def R1 (m j : ℕ) : ℕ :=
  (univ.filter (fun q : Perm (Fin m) =>
    ∀ i, ¬ ((q i : ℕ) + 1 = i ∨ ((q i : ℕ) = i ∧ (i : ℕ) ≠ j)))).card

theorem split_card {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] : (univ.filter P).card =
      (univ.filter (fun a => P a ∧ Q a)).card + (univ.filter (fun a => P a ∧ ¬ Q a)).card := by
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

theorem fcard_congr {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) : (univ.filter P).card = (univ.filter Q).card := by
  rw [filter_congr (fun a _ => h a)]

theorem sa_val {n : ℕ} (k : Fin (n+1)) (i : Fin n) :
    (k.succAbove i : ℕ) = if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (Fin.castSucc i) k with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    rw [Fin.le_def, Fin.val_castSucc] at h
    simp only [Fin.val_succ]
    split_ifs <;> omega

theorem W_split (m : ℕ) (k : Fin m) : W m k = U m + T m k := by
  unfold W U T
  rw [split_card _ (fun e : Perm (Fin m) => ¬ Bd k (e k))]
  congr 1
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨h1, h2⟩ x
      by_cases hx : x = k
      · subst hx; exact h2
      · exact h1 x hx
    · intro h; exact ⟨fun x _ => h x, h k⟩
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨not_not.mp h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, not_not.mpr h1⟩

theorem T_split (m : ℕ) (k : Fin m) : T m k = T0 m k + Tm m k := by
  unfold T T0 Tm
  rw [split_card _ (fun e : Perm (Fin m) => e k = k)]
  congr 1
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inl (by rw [h1]), h2⟩, h1⟩
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact absurd (Fin.ext h1) h3
      · exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Or.inr h1, h2⟩, ?_⟩
      intro h; rw [h] at h1; omega

theorem Tm_zero (m : ℕ) (k : Fin m) (hk : (k : ℕ) = 0) : Tm m k = 0 := by
  unfold Tm
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e _ h
  omega

theorem R0_fin (m : ℕ) (k : Fin m) : R0 m k = U m + Tm m k := by
  unfold R0 U Tm
  rw [split_card _ (fun e : Perm (Fin m) => ∀ x, ¬ Bd x (e x))]
  congr 1
  · apply fcard_congr
    intro e
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun i hi => h i ?_, h⟩
      unfold Bd; omega
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨h1, h2⟩
      have hk : (e k : ℕ) + 1 = k := by
        by_contra hc
        apply h2
        intro x
        unfold Bd
        have := h1 x
        by_cases hx : x = k
        · subst hx; omega
        · have : (x : ℕ) ≠ k := fun h => hx (Fin.ext h)
          omega
      refine ⟨hk, fun x hx => ?_⟩
      have := h1 x
      have : (x : ℕ) ≠ k := fun h => hx (Fin.ext h)
      unfold Bd; omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun h => ?_⟩
      · by_cases hi : i = k
        · subst hi; omega
        · have := h2 i hi
          unfold Bd at this; omega
      · have := h k; unfold Bd at this; omega

theorem R0_zero (m : ℕ) : R0 m 0 = U m := by
  unfold R0 U
  apply fcard_congr
  intro e
  unfold Bd
  constructor
  · intro h x; have := h x; omega
  · intro h x; have := h x; omega

theorem R0_top (m : ℕ) : R0 m m = U m := by
  unfold R0 U
  apply fcard_congr
  intro e
  unfold Bd
  constructor
  · intro h x; have := h x; have := x.2; omega
  · intro h x; have := h x; have := x.2; omega

theorem R1_fin (m : ℕ) (k : Fin m) : R1 m k = U m + T0 m k := by
  unfold R1 U T0
  rw [split_card _ (fun e : Perm (Fin m) => ∀ x, ¬ Bd x (e x))]
  congr 1
  · apply fcard_congr
    intro e
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun i hi => h i ?_, h⟩
      unfold Bd; omega
  · apply fcard_congr
    intro e
    constructor
    · rintro ⟨h1, h2⟩
      have hk : (e k : ℕ) = k := by
        by_contra hc
        apply h2
        intro x
        unfold Bd
        have := h1 x
        by_cases hx : x = k
        · subst hx; omega
        · have : (x : ℕ) ≠ k := fun h => hx (Fin.ext h)
          omega
      refine ⟨Fin.ext hk, fun x hx => ?_⟩
      have := h1 x
      have : (x : ℕ) ≠ k := fun h => hx (Fin.ext h)
      unfold Bd; omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun h => ?_⟩
      · by_cases hi : i = k
        · subst hi; rw [h1]; omega
        · have := h2 i hi
          unfold Bd at this; omega
      · have := h k; unfold Bd at this; rw [h1] at this; omega

theorem T0_rem (n : ℕ) (k : Fin (n+1)) : T0 (n+1) k = R0 n k := by
  unfold T0 R0
  rw [remove_card k k Bd]
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  apply not_congr
  unfold Bd
  rw [sa_val, sa_val]
  split_ifs <;> omega

theorem Tm_rem (n : ℕ) (j : Fin n) : Tm (n+1) j.succ = R1 n j := by
  unfold Tm R1
  calc _ = (univ.filter (fun p : Perm (Fin (n+1)) =>
        p j.succ = j.castSucc ∧ ∀ i, i ≠ j.succ → ¬ Bd i (p i))).card := by
          apply fcard_congr
          intro e
          rw [Fin.ext_iff]
          simp only [Fin.val_succ, Fin.val_castSucc]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    _ = _ := remove_card _ _ _
    _ = _ := by
          apply fcard_congr
          intro q
          apply forall_congr'
          intro i
          apply not_congr
          unfold Bd
          rw [sa_val, sa_val]
          simp only [Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega


theorem contr_iff {m : ℕ} (c : Fin m) (e : Perm (Fin m)) :
    (∀ x : Fin (m+1), ¬ Bd x (Perm.decomposeFin.symm (c.succ, e) x)) ↔
    ∀ y : Fin m, (e y = c → (y : ℕ) ≠ 0) ∧ (e y ≠ c → ¬ Bd y (e y)) := by
  rw [Fin.forall_fin_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  have h0 : ¬ Bd (0 : Fin (m+1)) c.succ := by
    unfold Bd; simp only [Fin.val_succ, Fin.val_zero]; omega
  have key : ∀ y : Fin m, (¬ Bd y.succ (swap 0 c.succ (e y).succ)) ↔
      ((e y = c → (y : ℕ) ≠ 0) ∧ (e y ≠ c → ¬ Bd y (e y))) := by
    intro y
    by_cases hc : e y = c
    · rw [hc, swap_apply_right]
      unfold Bd
      simp only [Fin.val_succ, Fin.val_zero]
      constructor
      · intro h; exact ⟨fun _ => by omega, fun h' => absurd rfl h'⟩
      · intro h; have := h.1 (by trivial); omega
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hc (Fin.succ_injective _ h))]
      unfold Bd
      simp only [Fin.val_succ]
      constructor
      · intro h; exact ⟨fun h' => absurd h' hc, fun _ => by omega⟩
      · intro h; have := h.2 hc; omega
  simp only [key]
  exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩

theorem contr (m : ℕ) : U (m+1) = ∑ e : Perm (Fin m),
    (univ.filter (fun k : Fin m => (k : ℕ) ≠ 0 ∧ ∀ x, x ≠ k → ¬ Bd x (e x))).card := by
  have h1 : U (m+1) = (univ.filter (fun ce : Fin m × Perm (Fin m) =>
      ∀ y : Fin m, (ce.2 y = ce.1 → (y : ℕ) ≠ 0) ∧ (ce.2 y ≠ ce.1 → ¬ Bd y (ce.2 y)))).card := by
    unfold U
    symm
    apply Finset.card_bij (fun ce _ => Perm.decomposeFin.symm (ce.1.succ, ce.2))
    · intro ce hce
      simp only [mem_filter, mem_univ, true_and] at hce ⊢
      exact (contr_iff ce.1 ce.2).2 hce
    · intro a _ b _ h
      have := Perm.decomposeFin.symm.injective h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Fin.succ_injective _ this.1) this.2
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      have hD : Perm.decomposeFin.symm (Perm.decomposeFin σ) = σ := Equiv.symm_apply_apply _ _
      have h0 : (Perm.decomposeFin σ).1 = σ 0 := by
        have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin σ).1 (Perm.decomposeFin σ).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
        exact this.symm
      have hne : σ 0 ≠ 0 := by
        intro h; apply hσ 0; unfold Bd; rw [h]; simp
      rw [← h0] at hne
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr hne
      refine ⟨(c, (Perm.decomposeFin σ).2), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        apply (contr_iff c _).1
        rw [hc, Prod.mk.eta, hD]; exact hσ
      · simp only; rw [hc, Prod.mk.eta, hD]
  rw [h1, card_filter, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro e _
  rw [← card_filter]
  symm
  apply Finset.card_equiv e
  intro k
  simp only [mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨h0, h⟩ y; exact ⟨fun hy => hy ▸ h0, fun hy => h y (fun h' => hy (h' ▸ rfl))⟩
  · intro h; exact ⟨(h k).1 rfl, fun x hx => (h x).2 (fun h' => hx (e.injective h'))⟩

theorem recA (n : ℕ) : U (n+2) = n * U (n+1) + ∑ j : Fin n, T (n+1) j.succ := by
  rw [contr]
  simp only [card_filter]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have h0 : (∑ e : Perm (Fin (n+1)),
      if ((0 : Fin (n+1)) : ℕ) ≠ 0 ∧ ∀ x, x ≠ 0 → ¬ Bd x (e x) then 1 else 0) = 0 := by
    apply sum_eq_zero; intro e _; simp
  have hs : ∀ j : Fin n, (∑ e : Perm (Fin (n+1)),
      if ((j.succ : Fin (n+1)) : ℕ) ≠ 0 ∧ ∀ x, x ≠ j.succ → ¬ Bd x (e x) then 1 else 0) =
      U (n+1) + T (n+1) j.succ := by
    intro j
    rw [← W_split, W, card_filter]
    apply sum_congr rfl
    intro e _
    simp
  rw [h0, zero_add, sum_congr rfl (fun j _ => hs j), sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

def E (m : ℕ) : ℕ := ∑ k : Fin m, T m k

theorem recB (n : ℕ) : ∑ j : Fin n, T (n+1) j.succ = 2 * n * U n + E n := by
  have h1 : ∀ j : Fin n, T (n+1) j.succ = R0 n ((j : ℕ) + 1) + R1 n j := by
    intro j; rw [T_split, T0_rem, Tm_rem, Fin.val_succ]
  have h2 : ∑ j : Fin n, R0 n ((j : ℕ) + 1) = ∑ j : Fin n, R0 n j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => R0 n (j+1)), Fin.sum_univ_eq_sum_range (fun j => R0 n j)]
    have := Finset.sum_range_succ' (fun j => R0 n j) n
    rw [Finset.sum_range_succ, R0_top, R0_zero] at this
    omega
  rw [sum_congr rfl (fun j _ => h1 j), sum_add_distrib, h2]
  unfold E
  simp only [R0_fin, R1_fin, T_split, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem recC (n : ℕ) : E (n+1) = U n + ∑ j : Fin n, T (n+1) j.succ := by
  unfold E
  rw [Fin.sum_univ_succ, T_split, T0_rem, Tm_zero _ _ (by simp), Fin.val_zero, R0_zero, add_zero]

theorem U_rec (n : ℕ) : U (n+3) = (n+2) * U (n+2) + (n+2) * U (n+1) + U n := by
  have a1 := recA (n+1)
  have a0 := recA n
  have b1 := recB (n+1)
  have c := recC n
  generalize ∑ j : Fin (n+1), T (n+1+1) j.succ = S2 at a1 b1
  generalize ∑ j : Fin n, T (n+1) j.succ = S1 at a0 c
  generalize E (n+1) = E1 at b1 c
  zify at a1 a0 b1 c ⊢
  linear_combination a1 + b1 + c - a0



end A425W

namespace A425W

open Finset Equiv OMA.S_oeis_a000425

theorem hit_iff {m : ℕ} (x y : Fin (m+1)) : y.val = (x.val + 1) % (m+1) ↔ y = x + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

def one {m : ℕ} (s : Perm (Fin (m+1))) (k : Fin (m+1)) : Prop :=
  ∀ i, (s i = i ∨ s i = i + 1) ↔ i = k

instance {m : ℕ} (s : Perm (Fin (m+1))) : DecidablePred (one s) := fun k => by
  unfold one; infer_instance

theorem a_sum (m : ℕ) :
    (univ.filter (fun s : Perm (Fin (m+1)) => hits s = 1)).card =
      ∑ k : Fin (m+1), (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← card_filter]
  set Hs := univ.filter (fun i : Fin (m+1) => s i = i ∨ (s i).val = (i.val + 1) % (m+1)) with hHs
  have hone : ∀ k, one s k ↔ Hs = {k} := by
    intro k
    rw [Finset.ext_iff]
    unfold one
    apply forall_congr'
    intro i
    rw [hHs, mem_filter, mem_singleton, hit_iff]
    simp
  have hh : hits s = Hs.card := rfl
  rw [hh]
  by_cases h : Hs.card = 1
  · rw [if_pos h]
    obtain ⟨k0, hk0⟩ := card_eq_one.mp h
    have : univ.filter (fun k => one s k) = {k0} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hone, hk0, singleton_inj]
      exact eq_comm
    rw [this, card_singleton]
  · rw [if_neg h, eq_comm, card_eq_zero, filter_eq_empty_iff]
    intro k _ hk
    rw [hone] at hk
    rw [hk, card_singleton] at h
    exact h rfl

theorem one_shift {m : ℕ} (s : Perm (Fin (m+1))) (k d : Fin (m+1)) :
    one s k ↔ one (permCongr (Equiv.addRight d) s) (k + d) := by
  have key : ∀ j, ((permCongr (Equiv.addRight d) s (j + d) = j + d ∨
      permCongr (Equiv.addRight d) s (j + d) = j + d + 1) ↔ j + d = k + d) ↔
      ((s j = j ∨ s j = j + 1) ↔ j = k) := by
    intro j
    have : (permCongr (Equiv.addRight d) s) (j + d) = s j + d := by simp
    rw [this, add_right_comm j d 1, add_left_inj, add_left_inj, add_left_inj]
  unfold one
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ : ∃ j, i = j + d := ⟨i - d, (sub_add_cancel i d).symm⟩
    exact (key j).2 (h j)
  · intro h j
    exact (key j).1 (h (j + d))

theorem one_card_eq {m : ℕ} (k : Fin (m+1)) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s k)).card =
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card := by
  apply Finset.card_equiv (Equiv.permCongr (Equiv.addRight (Fin.last m - k)))
  intro s
  simp only [mem_filter, mem_univ, true_and]
  have hk : k + (Fin.last m - k) = Fin.last m := by abel
  rw [one_shift s k (Fin.last m - k), hk]

theorem UA (m : ℕ) : U m = A000271 m := by
  unfold U A000271
  apply Finset.card_equiv (Equiv.inv (Perm (Fin m)))
  intro e
  simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply]
  unfold Bd
  constructor
  · intro h i
    have := h (e⁻¹ i)
    have e1 : e (e⁻¹ i) = i := by simp
    rw [e1] at this
    omega
  · intro h x
    have := h (e x)
    have e1 : e⁻¹ (e x) = x := by simp
    rw [e1] at this
    omega

def Hc {m : ℕ} (i v : Fin (m+1)) : Prop := v = i ∨ v = i + 1

instance {m : ℕ} : DecidableRel (@Hc m) := fun i v => by unfold Hc; infer_instance

theorem part1 (m : ℕ) : (univ.filter (fun p : Perm (Fin (m+1)) => p (Fin.last m) = Fin.last m ∧
    ∀ i, i ≠ Fin.last m → ¬ Hc i (p i))).card = A000271 m := by
  rw [remove_card]
  unfold A000271
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  simp only [Fin.succAbove_last]
  unfold Hc
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
  simp only [Fin.val_castSucc]
  omega

theorem part2 (m : ℕ) : (univ.filter (fun p : Perm (Fin (m+1)) => p (Fin.last m) = 0 ∧
    ∀ i, i ≠ Fin.last m → ¬ Hc i (p i))).card = U m := by
  rw [remove_card]
  unfold U
  apply fcard_congr
  intro q
  apply forall_congr'
  intro i
  simp only [Fin.succAbove_last, Fin.succAbove_zero]
  unfold Hc Bd
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

theorem one_last (m : ℕ) (hm : 1 ≤ m) :
    (univ.filter (fun s : Perm (Fin (m+1)) => one s (Fin.last m))).card = A000271 m + U m := by
  have hl0 : Fin.last m ≠ 0 := by
    intro h; rw [Fin.ext_iff, Fin.val_last, Fin.val_zero] at h; omega
  have hl1 : Fin.last m + 1 = 0 := Fin.last_add_one m
  rw [split_card _ (fun s : Perm (Fin (m+1)) => s (Fin.last m) = Fin.last m), ← part1, ← part2]
  congr 1
  · apply fcard_congr
    intro s
    unfold one Hc
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun i hi h => hi ((h1 i).1 h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨fun h => ?_, fun h => ?_⟩, h1⟩
      · by_contra hc; exact h2 i hc h
      · subst h; exact Or.inl h1
  · apply fcard_congr
    intro s
    unfold one Hc
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (h1 (Fin.last m)).2 rfl
      rw [hl1] at h3
      exact ⟨h3.resolve_left h2, fun i hi h => hi ((h1 i).1 h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
      · by_contra hc; exact h2 i hc h
      · subst h; rw [hl1]; exact Or.inr h1
      · rw [h1]; exact fun h => hl0 h.symm

theorem a_formula (n : ℕ) (hn : 1 ≤ n) : a n = 2 * n * A000271 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    unfold a
    rw [if_pos rfl]
    unfold A000271
    rfl
  · unfold a
    rw [if_neg (by omega), a_sum, sum_congr rfl (fun k _ => one_card_eq k), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, one_last m hm, UA, Nat.add_sub_cancel]
    ring

theorem A_rec (k : ℕ) : A000271 (k+3) = (k+2) * A000271 (k+2) + (k+2) * A000271 (k+1) + A000271 k := by
  simp only [← UA]
  exact U_rec k

theorem final : (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) - 1) * ((n : ℤ) - 3) * a n - (n : ℤ) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * a (n - 1)
        - (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 3) * a (n - 2)
        - (n : ℤ) * ((n : ℤ) - 1) * a (n - 3) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 * n * A000271 (n - 1)) := by
  refine ⟨?_, a_formula⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_formula _ (by omega), a_formula _ (by omega), a_formula _ (by omega), a_formula _ (by omega)]
  have h1 : k + 4 - 1 = k + 3 := by omega
  have h2 : k + 4 - 2 = k + 2 := by omega
  have h3 : k + 4 - 3 = k + 1 := by omega
  have h4 : k + 2 - 1 = k + 1 := by omega
  have h5 : k + 3 - 1 = k + 2 := by omega
  have h6 : k + 1 - 1 = k := by omega
  simp only [h1, h2, h3, h4, h5, h6]
  have hr := A_rec k
  zify at hr
  push_cast
  linear_combination (2 * ((k:ℤ) + 4) * ((k:ℤ) + 3) * ((k:ℤ) + 1)) * hr

end A425W

theorem OMA.solution : type_of% @OMA.S_oeis_a000425.main := A425W.final
