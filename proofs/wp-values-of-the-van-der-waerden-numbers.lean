import OMAStatements.S_wp_values_of_the_van_der_waerden_numbers

/-!
Proof of `wp-values-of-the-van-der-waerden-numbers`:
`W 2 3 = 9 ∧ W 2 4 = 35 ∧ W 3 3 = 27`.

- Lower bounds: explicit AP-free colorings of `Fin 8`, `Fin 34`, and `Fin 26`, verified by `decide`.
- Upper bounds: shallow DPLL refutation trees (`depth ≤ 27`) checked by a depth-6 binary-tree
  state verifier `checkCert`, with color-permutation and reflection symmetry breaking.
-/

namespace WpVdW

open OMA.S_wp_values_of_the_van_der_waerden_numbers

/-! ### Section 1: Depth-6 binary tree map for fast kernel lookup/update -/

private inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def mkEmpty : ℕ → BTree (Option ℕ)
  | 0 => .leaf none
  | d + 1 => .node (mkEmpty d) (mkEmpty d)

private def getD : ℕ → BTree (Option ℕ) → ℕ → Option ℕ
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => none
  | _ + 1, .leaf v, _ => v
  | d + 1, .node l r, p =>
    if p % 2 == 0 then getD d l (p / 2) else getD d r (p / 2)

private def setD : ℕ → BTree (Option ℕ) → ℕ → Option ℕ → BTree (Option ℕ)
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, p, v =>
    if p % 2 == 0 then .node (setD d l (p / 2) v) r else .node l (setD d r (p / 2) v)
  | _ + 1, .leaf w, _, _ => .leaf w

private def IsFull : ℕ → BTree (Option ℕ) → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => IsFull d l ∧ IsFull d r

private lemma isFull_mkEmpty : ∀ d : ℕ, IsFull d (mkEmpty d)
  | 0 => trivial
  | d + 1 => ⟨isFull_mkEmpty d, isFull_mkEmpty d⟩

private lemma isFull_setD : ∀ (d : ℕ) (t : BTree (Option ℕ)) (p : ℕ) (v : Option ℕ),
    IsFull d t → IsFull d (setD d t p v)
  | 0, _, _, _, _ => trivial
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node l r, p, v, ⟨hl, hr⟩ => by
    simp only [setD]
    split_ifs
    · exact ⟨isFull_setD d l (p / 2) v hl, hr⟩
    · exact ⟨hl, isFull_setD d r (p / 2) v hr⟩

private lemma getD_mkEmpty : ∀ (d p : ℕ), getD d (mkEmpty d) p = none
  | 0, _ => rfl
  | d + 1, p => by
    simp only [mkEmpty, getD]
    split_ifs <;> exact getD_mkEmpty d (p / 2)

private lemma getD_setD : ∀ (d : ℕ) (t : BTree (Option ℕ)) (p q : ℕ) (v : Option ℕ),
    IsFull d t → p < 2 ^ d → q < 2 ^ d →
    getD d (setD d t p v) q = if p = q then v else getD d t q
  | 0, .leaf _, p, q, _, _, hp, hq => by
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0; rfl
  | 0, .node _ _, _, _, _, h, _, _ => False.elim h
  | _ + 1, .leaf _, _, _, _, h, _, _ => False.elim h
  | d + 1, .node l r, p, q, v, ⟨hl, hr⟩, hp, hq => by
    have hp2 : p / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hq2 : q / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    simp only [setD]
    by_cases hpm : p % 2 = 0 <;> by_cases hqm : q % 2 = 0
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      rw [getD_setD d l (p / 2) (q / 2) v hl hp2 hq2]
      have hiff : p / 2 = q / 2 ↔ p = q := by omega
      simp [hiff]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      have hne : p ≠ q := by omega
      simp [hne]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      have hne : p ≠ q := by omega
      simp [hne]
    · simp only [beq_iff_eq, hpm, hqm, ↓reduceIte, getD]
      rw [getD_setD d r (p / 2) (q / 2) v hr hp2 hq2]
      have hiff : p / 2 = q / 2 ↔ p = q := by omega
      simp [hiff]

/-! ### Section 2: Shallow DPLL decision tree certificate and soundness -/

private inductive Cert where
  | ap : ℕ → ℕ → Cert
  | b2 : ℕ → Cert → Cert → Cert
  | b3 : ℕ → Cert → Cert → Cert → Cert

private def checkAP (k N a d c : ℕ) (t : BTree (Option ℕ)) : Bool :=
  decide ((a + 1) + (k - 1) * (d + 1) ≤ N) &&
  (List.range k).all fun i => getD 6 t (a + i * (d + 1)) == some c

private def checkCert (r k N : ℕ) (t : BTree (Option ℕ)) : Cert → Bool
  | .ap a d => (List.range r).any (fun c => checkAP k N a d c t)
  | .b2 p c0 c1 =>
    decide (r = 2 ∧ p < N) &&
    checkCert r k N (setD 6 t p (some 0)) c0 &&
    checkCert r k N (setD 6 t p (some 1)) c1
  | .b3 p c0 c1 c2 =>
    decide (r = 3 ∧ p < N) &&
    checkCert r k N (setD 6 t p (some 0)) c0 &&
    checkCert r k N (setD 6 t p (some 1)) c1 &&
    checkCert r k N (setD 6 t p (some 2)) c2

private def HasAP (r k N : ℕ) (color : Fin N → Fin r) : Prop :=
  ∃ c : Fin r, ∃ a : Fin N, ∃ d : Fin N,
    ∃ h : ((a : ℕ) + 1) + (k - 1) * ((d : ℕ) + 1) ≤ N,
      ∀ i : Fin k, color ⟨(a : ℕ) + (i : ℕ) * ((d : ℕ) + 1), by
        have h2 : (i : ℕ) * ((d : ℕ) + 1) ≤ (k - 1) * ((d : ℕ) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega⟩ = c

private def Matches (r N : ℕ) (color : Fin N → Fin r) (t : BTree (Option ℕ)) : Prop :=
  IsFull 6 t ∧ ∀ (p : Fin N) (c : ℕ), getD 6 t p.val = some c → (color p).val = c

private lemma checkAP_sound {r k N a d c : ℕ} {color : Fin N → Fin r} {t : BTree (Option ℕ)}
    (hk : 2 ≤ k) (hc : c < r) (hmat : Matches r N color t)
    (hchk : checkAP k N a d c t = true) : HasAP r k N color := by
  simp only [checkAP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  rcases hchk with ⟨hle, hall⟩
  have ha_lt : a < N := by omega
  have hd_lt : d < N := by
    have : 1 * (d + 1) ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨⟨c, hc⟩, ⟨a, ha_lt⟩, ⟨d, hd_lt⟩, hle, ?_⟩
  intro i
  have hi := hall i.val i.isLt
  have hbound : a + i.val * (d + 1) < N := by
    have h2 : i.val * (d + 1) ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have heq := hmat.2 ⟨a + i.val * (d + 1), hbound⟩ c hi
  exact Fin.ext heq

private lemma matches_mkEmpty {r N : ℕ} (color : Fin N → Fin r) :
    Matches r N color (mkEmpty 6) := by
  refine ⟨isFull_mkEmpty 6, ?_⟩
  intro p c hget
  rw [getD_mkEmpty] at hget
  cases hget

private lemma matches_setD {r N : ℕ} {color : Fin N → Fin r} {t : BTree (Option ℕ)}
    {p c : ℕ} (hN : N ≤ 64) (hp : p < N) (hmat : Matches r N color t)
    (hcol : (color ⟨p, hp⟩).val = c) :
    Matches r N color (setD 6 t p (some c)) := by
  refine ⟨isFull_setD 6 t p (some c) hmat.1, ?_⟩
  intro q c' hget
  rw [getD_setD 6 t p q.val (some c) hmat.1 (by omega) (by omega)] at hget
  split_ifs at hget with heq
  · injection hget with hcc
    subst hcc
    have hq : q = ⟨p, hp⟩ := Fin.ext heq.symm
    rw [hq, hcol]
  · exact hmat.2 q c' hget

private lemma checkCert_sound {r k N : ℕ} {color : Fin N → Fin r}
    (hk : 2 ≤ k) (hN : N ≤ 64) :
    ∀ (cert : Cert) (t : BTree (Option ℕ)),
      Matches r N color t → checkCert r k N t cert = true → HasAP r k N color
  | .ap a d, t, hmat, hchk => by
    simp only [checkCert, List.any_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨c, hcr, hcap⟩
    exact checkAP_sound hk hcr hmat hcap
  | .b2 p c0 c1, t, hmat, hchk => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hr2, hpN⟩, h0⟩, h1⟩
    have hlt : (color ⟨p, hpN⟩).val < 2 := hr2 ▸ (color ⟨p, hpN⟩).isLt
    by_cases hv : (color ⟨p, hpN⟩).val = 0
    · exact checkCert_sound hk hN c0 _ (matches_setD hN hpN hmat hv) h0
    · exact checkCert_sound hk hN c1 _ (matches_setD hN hpN hmat (by omega)) h1
  | .b3 p c0 c1 c2, t, hmat, hchk => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hr3, hpN⟩, h0⟩, h1⟩, h2⟩
    have hlt : (color ⟨p, hpN⟩).val < 3 := hr3 ▸ (color ⟨p, hpN⟩).isLt
    by_cases hv0 : (color ⟨p, hpN⟩).val = 0
    · exact checkCert_sound hk hN c0 _ (matches_setD hN hpN hmat hv0) h0
    · by_cases hv1 : (color ⟨p, hpN⟩).val = 1
      · exact checkCert_sound hk hN c1 _ (matches_setD hN hpN hmat hv1) h1
      · exact checkCert_sound hk hN c2 _ (matches_setD hN hpN hmat (by omega)) h2

private def initTree (pairs : List (ℕ × ℕ)) : BTree (Option ℕ) :=
  pairs.foldl (fun t p => setD 6 t p.1 (some p.2)) (mkEmpty 6)

/-! ### Section 3: General helpers for `W` and symmetry breaking -/

private lemma vdWForall_mono {r k M N : ℕ} (hMN : M ≤ N) (hM : vdWForall r k M) :
    vdWForall r k N := by
  intro color
  let color' : Fin M → Fin r := fun i => color ⟨i.val, lt_of_lt_of_le i.isLt hMN⟩
  rcases hM color' with ⟨c, a, d, hle, hall⟩
  refine ⟨c, ⟨a.val, lt_of_lt_of_le a.isLt hMN⟩, ⟨d.val, lt_of_lt_of_le d.isLt hMN⟩,
    le_trans hle hMN, ?_⟩
  intro i
  exact hall i

private lemma W_eq_of_bounds {r k N : ℕ} (hN : vdWForall r k N)
    (hpred : ¬ vdWForall r k (N - 1)) (hNpos : 1 ≤ N) : W r k = N := by
  unfold W
  have hmem : N ∈ {M : ℕ | vdWForall r k M} := hN
  have hle : sInf {M : ℕ | vdWForall r k M} ≤ N := Nat.sInf_le hmem
  have hge : N ≤ sInf {M : ℕ | vdWForall r k M} := by
    by_contra hlt
    have hlt' : sInf {M : ℕ | vdWForall r k M} ≤ N - 1 := by omega
    have hinf_mem : sInf {M : ℕ | vdWForall r k M} ∈ {M : ℕ | vdWForall r k M} :=
      Nat.sInf_mem ⟨N, hN⟩
    exact hpred (vdWForall_mono hlt' hinf_mem)
  omega

private lemma hasAP_of_perm {r k N : ℕ} {color : Fin N → Fin r} (σ : Equiv.Perm (Fin r))
    (h : HasAP r k N (fun i => σ (color i))) : HasAP r k N color := by
  rcases h with ⟨c, a, d, hle, hall⟩
  refine ⟨σ.symm c, a, d, hle, ?_⟩
  intro i
  have hi := hall i
  exact σ.injective (by simpa using hi)

private lemma hasAP_of_rev {r k N : ℕ} {color : Fin N → Fin r} (hk : 1 ≤ k)
    (h : HasAP r k N (fun i => color ⟨N - 1 - i.val, by omega⟩)) : HasAP r k N color := by
  rcases h with ⟨c, a, d, hle, hall⟩
  set a' : ℕ := N - 1 - (a.val + (k - 1) * (d.val + 1))
  have ha'_lt : a' < N := by omega
  have hle' : (a' + 1) + (k - 1) * (d.val + 1) ≤ N := by omega
  refine ⟨c, ⟨a', ha'_lt⟩, d, hle', ?_⟩
  intro i
  let j : Fin k := ⟨k - 1 - i.val, by omega⟩
  have hj := hall j
  have hidx : N - 1 - (a.val + (k - 1 - i.val) * (d.val + 1)) = a' + i.val * (d.val + 1) := by
    have hmul : (k - 1 - i.val) * (d.val + 1) + i.val * (d.val + 1) = (k - 1) * (d.val + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  convert hj using 2
  exact Fin.ext hidx.symm

/-! ### Section 4: Lower-bound witnesses -/

private def checkAPFree (r k N : ℕ) (col : List ℕ) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if (a + 1) + (k - 1) * (d + 1) ≤ N then
        (List.range r).all fun c =>
          (List.range k).any fun i => (col.getD (a + i * (d + 1)) 0 % r) != c
      else true

private lemma not_vdWForall_of_checkAPFree {r k N : ℕ} (hr : 0 < r) (col : List ℕ)
    (hchk : checkAPFree r k N col = true) : ¬ vdWForall r k N := by
  intro hvdw
  let color : Fin N → Fin r := fun i => ⟨col.getD i.val 0 % r, Nat.mod_lt _ hr⟩
  rcases hvdw color with ⟨c, a, d, hle, hall⟩
  simp only [checkAPFree, List.all_eq_true, List.mem_range] at hchk
  have h1 := hchk a.val a.isLt d.val d.isLt
  simp only [hle, ↓reduceIte, List.all_eq_true, List.mem_range, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 c.val c.isLt with ⟨i, hi, hne⟩
  have hcol := congrArg Fin.val (hall ⟨i, hi⟩)
  exact hne hcol

private lemma not_vdW_2_3_8 : ¬ vdWForall 2 3 8 :=
  not_vdWForall_of_checkAPFree (by omega) [0, 0, 1, 1, 0, 0, 1, 1] (by decide)

private lemma not_vdW_2_4_34 : ¬ vdWForall 2 4 34 :=
  not_vdWForall_of_checkAPFree (by omega)
    [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1]
    (by decide)

private lemma not_vdW_3_3_26 : ¬ vdWForall 3 3 26 :=
  not_vdWForall_of_checkAPFree (by omega)
    [0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 0, 2, 0, 0, 1, 0, 1, 1, 2, 0, 2, 2, 1, 2, 1]
    (by decide)

/-! ### Section 5: Shallow refutation certificates -/

private def cSub1 : Cert := (.b2 22 (.b2 4 (.ap 4 5) (.b2 28 (.ap 10 5) (.b2 25 (.b2 19 (.ap 16 2) (.b2 9 (.b2 1 (.ap 1 7) (.b2 20 (.ap 10 4) (.b2 12 (.b2 6 (.ap 6 2) (.b2 7 (.ap 7 4) (.b2 5 (.b2 0 (.ap 0 4) (.b2 2 (.b2 11 (.ap 9 0) (.b2 13 (.ap 5 3) (.ap 1 5))) (.ap 0 1))) (.ap 4 0)))) (.ap 4 7)))) (.ap 4 4))) (.b2 11 (.b2 13 (.ap 11 1) (.b2 23 (.b2 5 (.ap 5 5) (.b2 19 (.ap 11 3) (.b2 7 (.b2 3 (.ap 3 3) (.b2 2 (.b2 6 (.b2 1 (.ap 1 4) (.b2 8 (.b2 9 (.ap 2 6) (.ap 4 4)) (.ap 3 4))) (.ap 3 0)) (.ap 2 0))) (.ap 7 5)))) (.ap 13 4))) (.ap 4 6))))) (.b2 26 (.b2 20 (.b2 5 (.ap 5 4) (.b2 23 (.ap 17 2) (.b2 25 (.ap 10 4) (.b2 24 (.b2 3 (.ap 3 6) (.b2 12 (.ap 12 3) (.b2 28 (.ap 16 3) (.b2 13 (.b2 7 (.ap 7 2) (.b2 1 (.b2 9 (.b2 11 (.ap 11 1) (.b2 4 (.b2 8 (.b2 0 (.ap 0 7) (.b2 6 (.ap 4 1) (.ap 0 5))) (.ap 5 2)) (.ap 4 6))) (.ap 3 1)) (.ap 1 1))) (.ap 13 4))))) (.ap 22 0))))) (.b2 24 (.b2 3 (.ap 3 6) (.b2 31 (.ap 10 6) (.b2 19 (.b2 13 (.ap 10 2) (.b2 4 (.b2 8 (.b2 0 (.ap 0 7) (.b2 6 (.ap 4 1) (.b2 9 (.b2 7 (.ap 7 0) (.b2 11 (.ap 8 0) (.b2 12 (.ap 4 3) (.ap 0 5)))) (.ap 0 2)))) (.ap 3 4)) (.ap 4 8))) (.b2 21 (.b2 11 (.ap 11 4) (.b2 27 (.b2 9 (.ap 9 5) (.b2 4 (.b2 25 (.ap 24 0) (.b2 13 (.b2 7 (.ap 7 2) (.b2 5 (.b2 0 (.ap 0 4) (.b2 6 (.b2 8 (.ap 4 1) (.b2 2 (.b2 28 (.b2 29 (.ap 5 7) (.b2 30 (.ap 21 2) (.b2 32 (.b2 33 (.ap 6 8) (.ap 0 10)) (.ap 11 6)))) (.ap 22 2)) (.ap 2 5))) (.ap 0 2))) (.ap 5 1))) (.ap 13 5))) (.ap 4 4))) (.ap 3 7))) (.ap 19 0))))) (.ap 18 1))) (.ap 14 3)))
private def cSub2 : Cert := (.b2 6 (.b2 22 (.b2 12 (.b2 7 (.ap 7 4) (.b2 9 (.ap 6 2) (.b2 8 (.b2 1 (.ap 1 6) (.b2 4 (.ap 4 3) (.ap 1 2))) (.ap 7 0)))) (.b2 8 (.b2 1 (.ap 1 6) (.b2 29 (.ap 8 6) (.b2 28 (.b2 34 (.ap 16 5) (.b2 23 (.b2 26 (.b2 20 (.ap 17 2) (.b2 24 (.ap 22 1) (.b2 4 (.b2 2 (.ap 2 1) (.b2 11 (.b2 5 (.ap 5 5) (.b2 13 (.ap 11 1) (.b2 9 (.b2 7 (.ap 6 0) (.b2 3 (.b2 0 (.ap 0 2) (.b2 19 (.ap 11 3) (.ap 1 5))) (.ap 1 1))) (.ap 1 3)))) (.ap 2 8))) (.ap 4 9)))) (.ap 10 7)) (.ap 1 10))) (.b2 19 (.b2 13 (.ap 13 2) (.b2 11 (.b2 7 (.ap 7 3) (.b2 4 (.b2 2 (.ap 2 1) (.b2 21 (.ap 6 4) (.ap 7 6))) (.ap 4 2))) (.ap 11 0))) (.ap 1 8))))) (.ap 8 1))) (.ap 10 3)) (.ap 6 3))
private def cSub3 : Cert := (.b2 10 cSub1 cSub2)
private def cSub4 : Cert := (.b2 18 (.ap 15 0) cSub3)
private def cSub5 : Cert := (.b2 14 (.ap 14 0) cSub4)
private def cSub6 : Cert := (.b2 23 (.b2 5 (.ap 5 5) (.b2 29 (.ap 11 5) (.b2 26 (.b2 20 (.ap 17 2) (.b2 10 (.b2 2 (.ap 2 7) (.b2 21 (.ap 11 4) (.b2 13 (.b2 7 (.ap 7 2) (.b2 8 (.ap 8 4) (.b2 6 (.b2 1 (.ap 1 4) (.b2 3 (.b2 12 (.ap 10 0) (.b2 14 (.ap 6 3) (.ap 2 5))) (.ap 1 1))) (.ap 5 0)))) (.ap 5 7)))) (.ap 5 4))) (.b2 12 (.b2 14 (.ap 12 1) (.b2 24 (.b2 6 (.ap 6 5) (.b2 20 (.ap 12 3) (.b2 8 (.b2 0 (.ap 0 7) (.b2 4 (.ap 4 3) (.b2 2 (.b2 3 (.b2 7 (.ap 2 4) (.ap 4 0)) (.ap 3 0)) (.ap 0 1)))) (.ap 8 5)))) (.ap 14 4))) (.ap 5 6))))) (.b2 27 (.b2 21 (.b2 6 (.ap 6 4) (.b2 24 (.ap 18 2) (.b2 26 (.ap 11 4) (.b2 25 (.b2 4 (.ap 4 6) (.b2 13 (.ap 13 3) (.b2 29 (.ap 17 3) (.b2 14 (.b2 8 (.ap 8 2) (.b2 2 (.b2 10 (.b2 12 (.ap 12 1) (.b2 0 (.b2 5 (.b2 7 (.ap 0 6) (.b2 1 (.b2 3 (.ap 0 0) (.b2 9 (.ap 0 8) (.ap 6 2))) (.ap 1 5))) (.ap 5 6)) (.ap 0 3))) (.ap 4 1)) (.ap 2 1))) (.ap 14 4))))) (.ap 23 0))))) (.b2 25 (.b2 4 (.ap 4 6) (.b2 32 (.ap 11 6) (.b2 22 (.b2 12 (.ap 12 4) (.b2 20 (.ap 16 1) (.b2 28 (.b2 10 (.ap 10 5) (.b2 5 (.b2 26 (.ap 25 0) (.b2 14 (.b2 8 (.ap 8 2) (.b2 0 (.b2 6 (.b2 1 (.ap 1 4) (.b2 7 (.b2 9 (.ap 0 8) (.b2 3 (.b2 29 (.b2 30 (.ap 6 7) (.b2 31 (.ap 22 2) (.b2 33 (.ap 0 10) (.ap 12 6)))) (.ap 23 2)) (.ap 3 5))) (.ap 1 2))) (.ap 6 1)) (.ap 0 3))) (.ap 14 5))) (.ap 5 4))) (.ap 4 7)))) (.b2 20 (.b2 14 (.ap 11 2) (.b2 5 (.b2 9 (.b2 0 (.ap 0 8) (.b2 1 (.ap 1 7) (.b2 7 (.ap 5 1) (.ap 0 6)))) (.ap 4 4)) (.ap 5 8))) (.ap 20 0))))) (.ap 19 1))) (.ap 15 3)))
private def cSub7 : Cert := (.b2 7 (.b2 23 (.b2 13 (.b2 8 (.ap 8 4) (.b2 10 (.ap 7 2) (.b2 9 (.b2 2 (.ap 2 6) (.b2 5 (.ap 5 3) (.ap 2 2))) (.ap 8 0)))) (.b2 9 (.b2 2 (.ap 2 6) (.b2 30 (.ap 9 6) (.b2 3 (.b2 5 (.ap 3 1) (.b2 8 (.b2 6 (.ap 6 0) (.b2 10 (.ap 7 0) (.b2 0 (.b2 12 (.b2 4 (.ap 4 3) (.b2 14 (.ap 12 1) (.ap 2 3))) (.ap 10 0)) (.ap 0 4)))) (.ap 2 2))) (.b2 27 (.b2 0 (.ap 0 8) (.b2 1 (.b2 25 (.ap 1 7) (.b2 20 (.b2 14 (.ap 14 2) (.b2 12 (.b2 8 (.ap 8 3) (.b2 5 (.b2 22 (.ap 12 4) (.b2 6 (.b2 4 (.ap 4 0) (.b2 24 (.ap 6 5) (.b2 26 (.ap 17 2) (.b2 28 (.b2 29 (.b2 31 (.b2 33 (.ap 18 4) (.ap 0 10)) (.ap 4 8)) (.ap 8 6)) (.ap 19 2))))) (.ap 6 7))) (.ap 5 2))) (.ap 12 0))) (.ap 15 4))) (.ap 0 0))) (.ap 3 7))))) (.ap 9 1))) (.ap 11 3)) (.ap 7 3))
private def cSub8 : Cert := (.b2 11 cSub6 cSub7)
private def cSub9 : Cert := (.b2 19 (.ap 16 0) cSub8)
private def cSub10 : Cert := (.b2 20 (.ap 12 3) (.b2 10 (.b2 3 (.ap 3 6) (.b2 14 (.ap 10 1) (.b2 31 (.ap 10 6) (.b2 11 (.b2 9 (.ap 9 0) (.b2 13 (.ap 10 0) (.b2 8 (.b2 0 (.ap 0 7) (.b2 4 (.ap 4 3) (.b2 6 (.ap 6 1) (.ap 0 2)))) (.ap 3 4)))) (.b2 7 (.b2 2 (.ap 2 4) (.b2 8 (.b2 0 (.ap 0 7) (.b2 1 (.b2 4 (.ap 4 3) (.b2 5 (.b2 6 (.ap 6 1) (.ap 0 1)) (.ap 2 0))) (.ap 0 0))) (.ap 2 5))) (.ap 3 3)))))) (.b2 5 (.b2 25 (.b2 26 (.b2 19 (.ap 5 6) (.b2 21 (.b2 11 (.ap 11 4) (.b2 7 (.b2 2 (.ap 2 4) (.b2 13 (.ap 13 3) (.b2 9 (.b2 1 (.ap 1 7) (.b2 3 (.ap 3 1) (.b2 0 (.b2 4 (.b2 6 (.ap 4 0) (.b2 8 (.ap 0 7) (.ap 3 4))) (.ap 1 0)) (.ap 0 0)))) (.ap 9 1)))) (.ap 7 3))) (.ap 18 0))) (.b2 2 (.b2 7 (.ap 2 4) (.b2 34 (.b2 23 (.b2 1 (.ap 1 10) (.b2 4 (.b2 3 (.ap 2 0) (.b2 8 (.ap 4 3) (.b2 9 (.ap 2 6) (.ap 7 0)))) (.ap 1 2))) (.b2 29 (.b2 19 (.ap 19 4) (.b2 11 (.b2 8 (.ap 2 2) (.b2 9 (.b2 1 (.ap 1 7) (.b2 4 (.b2 3 (.ap 2 0) (.b2 13 (.ap 5 3) (.ap 1 5))) (.ap 1 2))) (.ap 7 0))) (.ap 11 3))) (.ap 20 2))) (.ap 10 7))) (.ap 2 7))) (.ap 10 4)) (.ap 5 4))))
private def cSub11 : Cert := (.b2 21 (.b2 22 (.b2 7 (.ap 7 4) (.b2 27 (.ap 12 4) (.b2 25 (.b2 13 (.ap 13 3) (.b2 19 (.ap 16 2) (.b2 1 (.b2 9 (.ap 1 7) (.b2 0 (.b2 11 (.b2 6 (.ap 6 4) (.b2 8 (.b2 4 (.ap 4 3) (.b2 5 (.b2 2 (.ap 2 2) (.b2 10 (.b2 14 (.ap 8 2) (.ap 9 4)) (.ap 4 2))) (.ap 4 0))) (.ap 6 0))) (.ap 7 3)) (.ap 0 8))) (.ap 1 5)))) (.b2 26 (.b2 11 (.ap 11 4) (.b2 3 (.b2 4 (.b2 8 (.ap 4 3) (.b2 10 (.ap 4 5) (.b2 9 (.b2 6 (.ap 3 2) (.b2 5 (.b2 2 (.ap 2 0) (.b2 13 (.ap 9 3) (.b2 14 (.b2 19 (.ap 5 6) (.ap 7 5)) (.ap 6 3)))) (.ap 5 0))) (.ap 8 0)))) (.ap 4 6)) (.ap 3 3))) (.ap 24 0))))) (.b2 20 (.b2 8 (.ap 8 3) (.b2 1 (.b2 29 (.b2 25 (.ap 17 3) (.b2 23 (.b2 11 (.ap 11 5) (.b2 4 (.b2 14 (.ap 14 2) (.b2 5 (.b2 10 (.b2 7 (.ap 1 2) (.b2 3 (.b2 2 (.ap 2 0) (.b2 6 (.ap 3 0) (.b2 9 (.b2 13 (.ap 5 7) (.b2 19 (.ap 17 1) (.ap 7 5))) (.ap 6 0)))) (.ap 3 3))) (.ap 10 3)) (.ap 5 2))) (.ap 4 6))) (.ap 22 0))) (.ap 8 6)) (.ap 1 6))) (.ap 18 1))) (.ap 15 2))
private def cSub12 : Cert := (.b2 24 cSub10 cSub11)
private def cSub13 : Cert := (.b2 9 (.b2 21 (.b2 13 (.ap 9 3) (.b2 14 (.b2 23 (.b2 2 (.ap 2 6) (.b2 19 (.ap 17 1) (.b2 20 (.ap 14 2) (.b2 30 (.ap 9 6) (.b2 24 (.b2 22 (.ap 21 0) (.b2 25 (.b2 1 (.ap 1 7) (.b2 7 (.b2 0 (.ap 0 6) (.b2 3 (.b2 5 (.ap 3 1) (.b2 6 (.b2 8 (.ap 6 0) (.ap 1 6)) (.ap 0 5))) (.ap 0 0))) (.ap 1 5))) (.ap 15 4))) (.ap 12 5)))))) (.b2 8 (.b2 11 (.ap 8 2) (.b2 10 (.b2 7 (.ap 7 0) (.b2 3 (.b2 19 (.b2 4 (.ap 4 4) (.b2 24 (.ap 3 6) (.b2 6 (.b2 0 (.ap 0 2) (.b2 2 (.ap 2 3) (.b2 25 (.b2 1 (.ap 1 7) (.b2 22 (.ap 16 2) (.b2 20 (.b2 26 (.ap 8 5) (.b2 28 (.b2 29 (.ap 17 3) (.b2 30 (.b2 31 (.b2 32 (.b2 33 (.ap 9 7) (.ap 0 10)) (.ap 2 9)) (.ap 4 8)) (.ap 12 5))) (.ap 13 4))) (.ap 18 1)))) (.ap 4 6)))) (.ap 6 5)))) (.ap 11 3)) (.ap 3 3))) (.ap 10 0))) (.ap 8 4))) (.ap 12 0))) (.ap 12 2)) (.ap 9 2))
private def cSub14 : Cert := (.b2 12 cSub12 cSub13)
private def cSub15 : Cert := (.b2 18 cSub9 cSub14)
private def cSub16 : Cert := (.b2 11 (.ap 11 2) (.b2 23 (.ap 14 2) (.b2 8 (.b2 2 (.ap 2 5) (.b2 9 (.b2 26 (.ap 8 5) (.b2 10 (.b2 7 (.ap 7 0) (.b2 12 (.ap 8 1) (.b2 21 (.b2 13 (.ap 9 3) (.b2 28 (.b2 32 (.b2 24 (.ap 20 3) (.b2 6 (.b2 4 (.ap 4 1) (.b2 25 (.b2 1 (.ap 1 7) (.b2 3 (.b2 0 (.ap 0 2) (.b2 15 (.ap 3 5) (.b2 19 (.b2 22 (.ap 19 2) (.b2 29 (.ap 17 3) (.b2 30 (.b2 31 (.b2 33 (.ap 9 7) (.ap 0 10)) (.ap 4 8)) (.ap 12 5)))) (.ap 1 5)))) (.ap 1 0))) (.ap 4 6))) (.ap 6 5))) (.b2 22 (.b2 19 (.ap 19 0) (.b2 1 (.b2 5 (.b2 15 (.ap 1 6) (.ap 11 3)) (.ap 5 6)) (.ap 1 5))) (.ap 2 9))) (.ap 13 4))) (.ap 11 4)))) (.ap 2 7))) (.ap 2 6))) (.b2 13 (.b2 9 (.b2 5 (.ap 5 3) (.b2 2 (.b2 21 (.ap 9 3) (.b2 6 (.b2 10 (.ap 2 3) (.b2 26 (.b2 27 (.ap 6 6) (.b2 24 (.b2 19 (.ap 9 4) (.b2 3 (.b2 0 (.ap 0 2) (.b2 12 (.ap 3 2) (.b2 4 (.b2 1 (.ap 1 0) (.b2 15 (.b2 22 (.ap 20 1) (.b2 25 (.b2 28 (.b2 30 (.ap 15 4) (.b2 31 (.b2 32 (.ap 14 5) (.b2 33 (.ap 6 8) (.ap 0 10))) (.ap 1 9))) (.ap 1 8)) (.ap 16 2))) (.ap 0 4))) (.ap 4 3)))) (.ap 3 7))) (.ap 18 2))) (.ap 11 4))) (.ap 6 4))) (.ap 2 2))) (.b2 2 (.b2 10 (.b2 6 (.ap 2 3) (.b2 1 (.b2 7 (.b2 4 (.ap 4 2) (.b2 12 (.ap 2 4) (.ap 4 3))) (.ap 6 0)) (.ap 1 4))) (.ap 8 0)) (.ap 2 6))) (.ap 8 4)))))
private def cSub17 : Cert := (.b2 22 (.b2 12 (.b2 7 (.ap 7 4) (.b2 27 (.ap 12 4) (.b2 13 (.b2 11 (.ap 11 0) (.b2 15 (.ap 12 0) (.b2 3 (.b2 19 (.b2 31 (.b2 4 (.ap 4 8) (.b2 25 (.ap 13 5) (.ap 4 6))) (.b2 23 (.b2 21 (.ap 17 1) (.b2 1 (.b2 6 (.b2 9 (.ap 3 2) (.ap 9 5)) (.ap 6 4)) (.ap 1 9))) (.ap 7 7))) (.ap 7 3)) (.ap 3 3)))) (.b2 6 (.b2 10 (.b2 2 (.ap 2 3) (.b2 8 (.ap 8 1) (.b2 3 (.b2 9 (.ap 3 2) (.b2 0 (.b2 11 (.b2 23 (.b2 5 (.ap 5 5) (.b2 1 (.b2 24 (.ap 3 6) (.b2 21 (.b2 19 (.ap 17 1) (.b2 25 (.b2 28 (.b2 29 (.ap 11 5) (.b2 30 (.ap 3 8) (.b2 31 (.ap 1 9) (.b2 32 (.b2 33 (.ap 0 10) (.ap 24 2)) (.ap 8 7))))) (.ap 16 3)) (.ap 7 5))) (.ap 18 2))) (.ap 1 3))) (.ap 2 6)) (.ap 7 1)) (.ap 0 8))) (.ap 3 4)))) (.ap 7 2)) (.ap 6 6))))) (.b2 8 (.b2 11 (.ap 8 2) (.b2 24 (.b2 15 (.b2 1 (.ap 1 6) (.b2 6 (.b2 29 (.ap 8 6) (.b2 2 (.b2 4 (.ap 2 1) (.b2 10 (.ap 2 3) (.b2 7 (.b2 5 (.ap 5 0) (.b2 9 (.ap 6 0) (.ap 9 0))) (.ap 1 2)))) (.ap 2 8))) (.ap 1 4))) (.b2 9 (.b2 19 (.ap 9 4) (.b2 7 (.b2 6 (.ap 6 0) (.b2 0 (.b2 1 (.b2 10 (.ap 7 0) (.b2 5 (.b2 3 (.ap 3 1) (.b2 13 (.ap 5 3) (.ap 10 2))) (.ap 5 4))) (.ap 1 4)) (.ap 0 5))) (.ap 7 3))) (.ap 9 2))) (.ap 12 3))) (.ap 8 3))) (.ap 16 1))
private def cSub18 : Cert := (.b2 20 cSub16 cSub17)
private def cSub19 : Cert := (.b2 12 (.b2 20 (.b2 22 (.b2 7 (.ap 7 4) (.b2 27 (.ap 12 4) (.b2 21 (.b2 19 (.ap 19 0) (.b2 23 (.ap 20 0) (.b2 15 (.b2 31 (.b2 13 (.b2 4 (.ap 4 8) (.b2 9 (.ap 9 3) (.ap 4 4))) (.b2 1 (.b2 8 (.ap 1 6) (.ap 8 4)) (.ap 1 5))) (.ap 19 3)) (.ap 15 3)))) (.b2 0 (.b2 24 (.b2 26 (.ap 20 1) (.b2 11 (.b2 28 (.b2 4 (.ap 4 7) (.b2 31 (.b2 10 (.ap 10 6) (.b2 1 (.b2 2 (.b2 3 (.ap 0 0) (.b2 6 (.b2 13 (.b2 15 (.ap 11 1) (.b2 9 (.b2 5 (.ap 5 3) (.b2 25 (.ap 1 7) (.b2 23 (.b2 29 (.ap 2 8) (.b2 32 (.ap 2 9) (.b2 33 (.ap 0 10) (.ap 15 5)))) (.ap 21 1)))) (.ap 9 5))) (.ap 7 2)) (.ap 6 3))) (.ap 2 7)) (.ap 1 2))) (.ap 16 4))) (.ap 7 6)) (.ap 11 4))) (.ap 18 2)) (.ap 0 6))))) (.b2 10 (.b2 26 (.b2 23 (.ap 17 2) (.b2 19 (.b2 5 (.ap 5 6) (.b2 32 (.b2 33 (.ap 12 6) (.b2 28 (.b2 1 (.ap 1 8) (.b2 4 (.ap 4 7) (.b2 24 (.ap 20 3) (.b2 21 (.b2 15 (.ap 15 1) (.b2 6 (.b2 8 (.ap 6 1) (.ap 1 6)) (.ap 6 8))) (.ap 21 0))))) (.ap 18 4))) (.ap 5 8))) (.b2 13 (.b2 11 (.ap 10 0) (.b2 15 (.b2 5 (.ap 5 4) (.b2 8 (.b2 6 (.ap 6 1) (.b2 1 (.b2 21 (.b2 9 (.ap 9 3) (.b2 2 (.b2 4 (.b2 0 (.ap 0 3) (.b2 3 (.ap 1 0) (.ap 0 2))) (.ap 4 4)) (.ap 2 6))) (.ap 6 4)) (.ap 1 4))) (.ap 5 2))) (.ap 11 3))) (.ap 13 2)))) (.ap 14 3)) (.ap 10 3))) (.ap 14 1)) (.ap 12 1))
private def cSub20 : Cert := (.b3 21 (.ap 13 3) (.b3 7 (.ap 7 4) (.ap 7 6) (.b3 16 (.ap 8 3) (.ap 11 4) (.b3 22 (.ap 12 4) (.b3 20 (.b3 6 (.ap 6 6) (.ap 6 7) (.b3 23 (.ap 17 2) (.ap 21 0) (.b3 9 (.ap 9 3) (.b3 4 (.ap 4 7) (.ap 4 4) (.b3 1 (.b3 10 (.ap 8 1) (.ap 9 0) (.ap 4 5)) (.ap 1 9) (.ap 1 2))) (.ap 9 6)))) (.ap 20 0) (.ap 16 1)) (.b3 10 (.ap 8 1) (.b3 9 (.ap 9 3) (.ap 9 0) (.b3 26 (.ap 8 8) (.b3 2 (.b3 5 (.ap 2 2) (.b3 0 (.b3 1 (.ap 0 0) (.ap 1 9) (.b3 4 (.ap 4 3) (.b3 3 (.ap 3 4) (.ap 3 0) (.b3 6 (.ap 0 5) (.ap 6 3) (.ap 3 2))) (.ap 1 2))) (.ap 0 4) (.ap 0 8)) (.ap 5 1)) (.ap 2 11) (.ap 2 6)) (.ap 18 3))) (.ap 10 5))))) (.b3 15 (.ap 13 1) (.b3 7 (.ap 7 4) (.ap 7 3) (.b3 16 (.ap 8 3) (.ap 14 0) (.b3 26 (.ap 8 8) (.b3 4 (.ap 4 3) (.ap 4 10) (.b3 10 (.ap 8 1) (.b3 9 (.ap 9 3) (.ap 9 0) (.b3 2 (.b3 5 (.ap 2 2) (.ap 5 4) (.ap 5 1)) (.ap 2 11) (.ap 2 6))) (.ap 4 5))) (.ap 16 4)))) (.ap 15 2)))
private def cSub21 : Cert := (.b3 16 (.ap 8 3) (.b3 3 (.ap 3 4) (.b3 19 (.b3 7 (.ap 7 5) (.ap 3 3) (.b3 25 (.ap 13 5) (.ap 3 10) (.b3 21 (.b3 26 (.ap 12 6) (.b3 20 (.ap 19 0) (.ap 14 5) (.b3 15 (.b3 9 (.ap 9 5) (.b3 4 (.ap 4 3) (.ap 4 4) (.b3 1 (.ap 1 6) (.b3 5 (.ap 5 7) (.ap 1 3) (.b3 6 (.b3 10 (.ap 8 1) (.ap 9 0) (.ap 4 2)) (.ap 6 9) (.ap 5 0))) (.ap 1 2))) (.ap 9 7)) (.ap 14 0) (.ap 15 4))) (.b3 10 (.ap 8 1) (.b3 4 (.ap 4 3) (.ap 4 5) (.b3 9 (.b3 6 (.ap 6 2) (.ap 6 4) (.b3 5 (.ap 5 7) (.b3 1 (.b3 15 (.ap 1 6) (.ap 5 4) (.ap 4 10)) (.ap 1 1) (.ap 1 2)) (.ap 5 0))) (.ap 9 0) (.ap 9 7))) (.ap 10 7))) (.ap 11 4) (.ap 17 3)))) (.ap 3 7) (.ap 17 0)) (.b3 10 (.ap 8 1) (.b3 4 (.ap 4 3) (.ap 4 5) (.b3 6 (.b3 9 (.ap 6 2) (.ap 9 0) (.b3 0 (.ap 0 5) (.b3 5 (.b3 2 (.ap 2 2) (.b3 1 (.b3 7 (.ap 1 5) (.ap 0 6) (.b3 15 (.ap 1 6) (.ap 14 0) (.ap 3 5))) (.ap 0 0) (.ap 1 7)) (.ap 2 0)) (.ap 0 4) (.ap 3 0)) (.ap 0 8))) (.ap 6 4) (.b3 9 (.b3 5 (.ap 5 3) (.b3 0 (.b3 15 (.ap 9 2) (.ap 5 4) (.b3 21 (.b3 24 (.ap 0 11) (.b3 19 (.b3 20 (.ap 19 0) (.ap 16 3) (.b3 22 (.b3 2 (.ap 2 9) (.b3 23 (.ap 19 1) (.ap 5 8) (.ap 17 2)) (.ap 2 1)) (.ap 10 5) (.ap 18 1))) (.ap 14 4) (.ap 15 1)) (.ap 6 8)) (.ap 11 4) (.ap 15 2))) (.ap 0 4) (.ap 0 2)) (.ap 4 0)) (.ap 9 0) (.ap 3 2)))) (.ap 3 6))) (.ap 16 0))
private def cSub22 : Cert := (.b3 17 cSub20 (.ap 11 2) cSub21)
private def cSub23 : Cert := (.b3 18 (.ap 8 4) (.b3 4 (.ap 4 3) (.ap 4 6) (.b3 10 (.ap 8 1) (.ap 10 3) (.b3 16 (.ap 8 3) (.ap 14 1) (.ap 4 5)))) cSub22)
private def cSub24 : Cert := (.b3 7 (.ap 7 4) (.b3 9 (.ap 9 3) (.ap 7 1) (.b3 15 (.ap 13 1) (.ap 7 3) (.b3 3 (.b3 10 (.ap 3 6) (.b3 21 (.ap 3 8) (.ap 7 6) (.ap 9 5)) (.ap 8 0)) (.ap 3 3) (.ap 3 5)))) (.b3 9 (.ap 9 3) (.b3 22 (.ap 12 4) (.b3 6 (.b3 0 (.ap 0 5) (.ap 0 10) (.b3 4 (.b3 18 (.ap 6 5) (.ap 14 3) (.b3 10 (.b3 16 (.ap 4 5) (.b3 2 (.ap 2 3) (.ap 2 6) (.b3 5 (.ap 4 0) (.b3 1 (.b3 15 (.ap 13 1) (.ap 14 0) (.b3 19 (.ap 1 8) (.ap 9 4) (.b3 20 (.ap 4 7) (.b3 21 (.ap 13 3) (.ap 11 4) (.ap 15 2)) (.ap 18 0)))) (.ap 1 3) (.ap 0 0)) (.ap 2 2))) (.ap 0 7)) (.ap 9 0) (.b3 2 (.ap 2 1) (.b3 5 (.ap 4 0) (.b3 16 (.b3 19 (.ap 13 2) (.ap 9 4) (.b3 1 (.b3 20 (.ap 4 7) (.ap 2 8) (.ap 0 9)) (.ap 1 3) (.ap 1 8))) (.ap 2 6) (.ap 0 7)) (.ap 0 4)) (.ap 2 7)))) (.ap 4 4) (.ap 0 3))) (.ap 6 7) (.ap 6 0)) (.b3 15 (.ap 13 1) (.b3 21 (.ap 13 3) (.ap 9 5) (.b3 16 (.b3 10 (.ap 10 2) (.ap 9 0) (.b3 4 (.b3 19 (.ap 13 2) (.ap 9 4) (.b3 20 (.ap 4 7) (.b3 25 (.b3 1 (.ap 1 11) (.b3 6 (.b3 2 (.ap 2 1) (.ap 2 8) (.b3 5 (.ap 4 0) (.ap 1 3) (.ap 2 2))) (.ap 1 4) (.ap 6 1)) (.ap 1 8)) (.ap 15 4) (.ap 19 2)) (.ap 20 0))) (.ap 4 4) (.ap 4 2))) (.ap 14 0) (.b3 10 (.b3 3 (.ap 3 6) (.ap 3 5) (.b3 19 (.b3 5 (.ap 5 6) (.b3 1 (.ap 1 8) (.ap 1 3) (.b3 4 (.b3 20 (.ap 4 7) (.b3 2 (.b3 0 (.ap 0 1) (.b3 6 (.ap 2 3) (.b3 18 (.ap 2 7) (.ap 0 8) (.b3 23 (.b3 24 (.ap 2 10) (.ap 6 8) (.ap 8 7)) (.ap 5 8) (.ap 21 0))) (.ap 6 0)) (.ap 0 7)) (.ap 2 8) (.ap 1 0)) (.ap 20 0)) (.ap 4 4) (.ap 1 2))) (.ap 3 1)) (.ap 9 4) (.ap 16 2))) (.ap 9 0) (.ap 10 5)))) (.ap 8 6))) (.ap 7 0)))
private def cSub25 : Cert := (.b3 9 (.b3 15 (.ap 9 2) (.ap 11 3) (.b3 24 (.b3 22 (.ap 22 1) (.b3 0 (.ap 0 12) (.ap 0 10) (.b3 6 (.ap 6 2) (.ap 6 7) (.b3 3 (.b3 16 (.b3 10 (.ap 10 2) (.b3 1 (.b3 7 (.ap 1 5) (.b3 4 (.b3 18 (.ap 12 5) (.ap 14 3) (.b3 21 (.ap 3 8) (.ap 7 6) (.ap 15 2))) (.ap 4 2) (.ap 0 3)) (.ap 6 0)) (.ap 1 8) (.ap 1 6)) (.ap 6 1)) (.ap 16 2) (.ap 0 7)) (.ap 3 7) (.ap 0 2)))) (.ap 8 6)) (.ap 14 4) (.b3 6 (.ap 6 2) (.b3 1 (.b3 10 (.b3 16 (.ap 10 2) (.ap 6 4) (.ap 8 7)) (.ap 6 3) (.ap 10 6)) (.ap 1 4) (.ap 1 6)) (.ap 6 8)))) (.ap 9 4) (.b3 10 (.b3 7 (.ap 7 2) (.b3 0 (.ap 0 12) (.ap 0 6) (.b3 16 (.ap 10 2) (.b3 18 (.ap 10 7) (.ap 14 1) (.ap 0 8)) (.ap 0 7))) (.ap 7 0)) (.b3 1 (.b3 7 (.ap 1 5) (.b3 0 (.ap 0 12) (.ap 0 6) (.b3 4 (.b3 15 (.ap 4 10) (.ap 11 3) (.b3 3 (.b3 18 (.b3 6 (.ap 6 5) (.ap 6 3) (.b3 21 (.ap 3 8) (.ap 7 6) (.ap 9 5))) (.ap 10 3) (.ap 0 8)) (.ap 3 7) (.ap 3 5))) (.ap 4 2) (.ap 0 3))) (.ap 7 0)) (.ap 1 8) (.ap 1 7)) (.ap 8 0)))
private def cSub26 : Cert := (.b3 18 (.b3 15 (.ap 12 2) (.b3 24 (.ap 12 5) (.b3 6 (.ap 6 5) (.ap 6 8) (.b3 4 (.b3 7 (.b3 10 (.ap 10 7) (.b3 20 (.ap 4 7) (.ap 10 4) (.b3 23 (.ap 13 4) (.b3 22 (.ap 4 8) (.ap 22 0) (.b3 16 (.b3 21 (.ap 16 4) (.b3 1 (.ap 1 5) (.ap 1 9) (.b3 9 (.b3 5 (.ap 5 3) (.ap 5 8) (.b3 2 (.ap 2 6) (.b3 25 (.ap 7 8) (.ap 21 1) (.ap 19 2)) (.ap 2 2))) (.ap 9 5) (.ap 1 7))) (.ap 17 1)) (.ap 14 0) (.ap 16 2))) (.ap 17 2))) (.ap 6 1)) (.ap 7 3) (.ap 6 0)) (.ap 4 9) (.ap 4 1))) (.b3 10 (.ap 10 7) (.b3 6 (.ap 6 5) (.ap 6 3) (.b3 7 (.b3 16 (.b3 20 (.ap 12 3) (.ap 10 4) (.b3 21 (.ap 16 4) (.b3 1 (.ap 1 5) (.ap 1 9) (.b3 9 (.b3 5 (.ap 5 3) (.ap 5 4) (.b3 2 (.ap 2 6) (.b3 22 (.ap 18 3) (.b3 0 (.ap 0 12) (.ap 0 10) (.b3 23 (.ap 9 6) (.ap 21 0) (.ap 17 2))) (.ap 20 1)) (.ap 2 2))) (.ap 9 5) (.ap 1 7))) (.ap 17 1))) (.ap 14 0) (.ap 8 7)) (.ap 7 3) (.ap 6 0))) (.ap 10 6))) (.ap 15 1)) (.b3 15 (.b3 4 (.ap 4 10) (.ap 4 6) (.b3 0 (.ap 0 12) (.b3 9 (.ap 9 2) (.ap 0 8) (.b3 7 (.b3 1 (.ap 1 5) (.b3 2 (.ap 2 4) (.ap 0 0) (.b3 6 (.b3 5 (.ap 5 0) (.b3 3 (.b3 10 (.ap 7 2) (.ap 0 4) (.ap 8 0)) (.ap 1 1) (.ap 2 0)) (.ap 2 2)) (.ap 1 4) (.ap 4 1))) (.ap 1 7)) (.ap 0 6) (.ap 7 0))) (.ap 0 3))) (.b3 21 (.b3 16 (.ap 16 4) (.ap 14 1) (.b3 0 (.ap 0 12) (.b3 22 (.b3 4 (.ap 4 8) (.ap 4 6) (.b3 10 (.b3 7 (.ap 7 2) (.ap 0 6) (.b3 9 (.b3 6 (.ap 6 2) (.b3 1 (.b3 3 (.ap 3 8) (.ap 0 2) (.b3 2 (.ap 2 9) (.b3 5 (.ap 5 7) (.b3 20 (.ap 20 0) (.ap 2 8) (.b3 23 (.ap 1 10) (.ap 5 8) (.ap 17 2))) (.ap 3 1)) (.ap 2 0))) (.ap 1 4) (.ap 1 2)) (.ap 4 1)) (.ap 0 8) (.ap 7 0))) (.ap 10 3) (.ap 4 5))) (.ap 0 10) (.ap 16 2)) (.ap 0 7))) (.ap 15 2) (.ap 17 1)) (.ap 15 1)) (.ap 17 0))
private def cSub27 : Cert := (.b3 19 (.ap 12 6) cSub25 cSub26)
private def cSub28 : Cert := (.b3 24 (.ap 2 10) (.b3 22 (.ap 2 9) (.ap 22 1) (.b3 19 (.b3 25 (.ap 13 5) (.ap 24 0) (.b3 16 (.ap 13 2) (.b3 15 (.b3 9 (.ap 9 2) (.b3 7 (.ap 7 5) (.ap 7 1) (.b3 6 (.b3 4 (.ap 2 1) (.ap 4 9) (.b3 0 (.ap 0 5) (.b3 10 (.ap 2 3) (.ap 9 0) (.ap 4 2)) (.ap 0 3))) (.ap 6 9) (.ap 6 0))) (.ap 9 7)) (.ap 14 0) (.ap 8 6)) (.b3 7 (.ap 7 5) (.b3 0 (.b3 4 (.ap 0 1) (.ap 4 9) (.b3 6 (.ap 0 5) (.b3 1 (.ap 0 0) (.ap 1 4) (.b3 5 (.ap 5 6) (.ap 5 0) (.b3 3 (.b3 9 (.b3 10 (.b3 15 (.ap 3 5) (.ap 6 8) (.ap 5 9)) (.ap 6 3) (.ap 10 5)) (.ap 7 1) (.ap 9 7)) (.ap 3 3) (.ap 1 1)))) (.ap 4 1))) (.ap 0 6) (.ap 0 7)) (.ap 7 8)))) (.ap 14 4) (.b3 25 (.b3 18 (.b3 15 (.ap 12 2) (.b3 6 (.ap 6 5) (.ap 6 8) (.b3 4 (.b3 7 (.ap 2 4) (.ap 7 3) (.ap 6 0)) (.ap 4 10) (.ap 4 1))) (.ap 8 6)) (.b3 16 (.b3 10 (.ap 10 2) (.ap 10 7) (.b3 1 (.ap 1 11) (.b3 6 (.b3 4 (.ap 2 1) (.ap 4 9) (.b3 0 (.ap 0 5) (.b3 7 (.ap 7 8) (.ap 0 6) (.ap 4 2)) (.ap 0 3))) (.ap 1 4) (.ap 6 1)) (.ap 1 8))) (.ap 14 1) (.ap 16 2)) (.ap 17 0)) (.ap 24 0) (.ap 19 2)))) (.b3 20 (.b3 16 (.ap 12 3) (.b3 6 (.ap 6 6) (.ap 6 9) (.b3 4 (.ap 4 7) (.b3 7 (.ap 2 4) (.b3 10 (.b3 0 (.ap 0 9) (.ap 0 6) (.b3 3 (.b3 1 (.ap 1 0) (.ap 1 2) (.b3 9 (.b3 15 (.ap 3 5) (.ap 4 10) (.ap 6 8)) (.ap 4 4) (.ap 1 7))) (.ap 3 3) (.ap 0 2))) (.ap 4 5) (.ap 10 6)) (.ap 6 0)) (.ap 4 1))) (.ap 8 7)) (.ap 14 5) (.b3 22 (.ap 2 9) (.b3 6 (.b3 0 (.ap 0 5) (.ap 0 10) (.b3 4 (.ap 2 1) (.b3 9 (.ap 6 2) (.ap 4 4) (.b3 7 (.ap 2 4) (.b3 1 (.b3 3 (.ap 1 0) (.ap 3 3) (.b3 10 (.ap 2 3) (.ap 4 2) (.ap 0 9))) (.ap 1 2) (.ap 1 7)) (.ap 7 0))) (.ap 0 3))) (.ap 6 7) (.b3 7 (.ap 2 4) (.b3 15 (.b3 9 (.ap 9 2) (.ap 7 1) (.b3 3 (.b3 1 (.ap 1 0) (.b3 4 (.ap 2 0) (.ap 1 2) (.ap 4 1)) (.ap 1 7)) (.ap 3 3) (.ap 3 2))) (.ap 7 3) (.ap 6 8)) (.ap 6 0))) (.ap 20 1))))
private def cSub29 : Cert := (.b3 19 (.ap 5 6) (.b3 9 (.ap 5 3) (.ap 9 4) (.b3 21 (.ap 5 7) (.b3 1 (.b3 3 (.ap 1 1) (.ap 3 7) (.b3 7 (.ap 1 5) (.ap 7 6) (.ap 7 0))) (.ap 1 9) (.ap 1 7)) (.b3 15 (.b3 10 (.ap 5 4) (.b3 1 (.b3 3 (.ap 1 1) (.ap 3 7) (.b3 6 (.b3 4 (.ap 4 0) (.b3 7 (.ap 1 5) (.ap 4 2) (.ap 7 0)) (.ap 2 0)) (.ap 6 3) (.ap 3 2))) (.ap 1 8) (.ap 1 7)) (.ap 8 0)) (.ap 11 3) (.ap 9 5)))) (.b3 21 (.ap 5 7) (.b3 9 (.ap 5 3) (.b3 15 (.b3 10 (.ap 5 4) (.ap 9 0) (.b3 1 (.b3 3 (.ap 1 1) (.b3 6 (.b3 4 (.ap 4 0) (.ap 4 4) (.b3 0 (.ap 0 5) (.b3 7 (.ap 1 5) (.ap 7 6) (.ap 4 2)) (.ap 0 3))) (.ap 3 2) (.ap 2 3)) (.ap 3 6)) (.ap 1 9) (.ap 1 8))) (.ap 9 5) (.ap 15 1)) (.b3 1 (.b3 7 (.ap 1 5) (.ap 7 6) (.ap 7 0)) (.ap 1 9) (.ap 1 7))) (.ap 17 1)))
private def cSub30 : Cert := (.b3 4 (.ap 4 7) (.b3 6 (.ap 6 6) (.ap 4 0) (.b3 15 (.b3 9 (.ap 9 2) (.ap 4 4) (.b3 3 (.b3 10 (.ap 10 4) (.b3 7 (.b3 1 (.ap 1 5) (.b3 16 (.ap 12 3) (.ap 4 5) (.ap 2 6)) (.ap 1 7)) (.ap 4 2) (.ap 7 0)) (.ap 2 3)) (.ap 3 0) (.ap 3 2))) (.ap 4 10) (.b3 16 (.ap 12 3) (.b3 10 (.b3 7 (.ap 7 2) (.b3 0 (.ap 0 9) (.ap 0 6) (.b3 1 (.b3 3 (.b3 19 (.ap 1 8) (.b3 21 (.ap 3 8) (.ap 7 6) (.b3 9 (.b3 18 (.b3 22 (.ap 18 1) (.ap 16 2) (.ap 8 6)) (.ap 4 6) (.ap 15 2)) (.ap 9 4) (.ap 9 5))) (.ap 15 1)) (.ap 3 3) (.ap 0 2)) (.ap 1 2) (.ap 1 6))) (.ap 6 0)) (.ap 4 5) (.ap 2 3)) (.ap 15 0)))) (.b3 6 (.ap 6 6) (.b3 16 (.ap 12 3) (.ap 6 9) (.b3 10 (.b3 0 (.ap 0 9) (.b3 3 (.b3 7 (.ap 7 2) (.ap 0 6) (.b3 1 (.b3 15 (.ap 10 4) (.b3 19 (.ap 1 8) (.ap 11 3) (.b3 21 (.ap 3 8) (.b3 9 (.b3 18 (.b3 22 (.ap 18 1) (.ap 0 10) (.ap 16 2)) (.ap 15 2) (.ap 17 0)) (.ap 9 5) (.ap 2 6)) (.ap 17 1))) (.ap 15 0)) (.ap 1 4) (.ap 1 2))) (.ap 0 2) (.ap 2 0)) (.ap 0 7)) (.ap 6 3) (.ap 4 5))) (.ap 4 1)))
private def cSub31 : Cert := (.b3 23 (.b3 1 (.ap 1 10) (.b3 3 (.ap 3 9) (.ap 1 1) (.b3 6 (.b3 9 (.ap 6 2) (.ap 1 3) (.b3 18 (.ap 6 5) (.b3 4 (.b3 10 (.b3 7 (.ap 7 2) (.b3 0 (.ap 0 5) (.ap 0 6) (.b3 15 (.b3 16 (.ap 4 5) (.ap 14 1) (.ap 0 7)) (.ap 7 3) (.ap 3 5))) (.ap 7 0)) (.ap 10 7) (.ap 3 6)) (.ap 4 6) (.ap 2 0)) (.b3 0 (.ap 0 5) (.b3 7 (.b3 10 (.ap 7 2) (.ap 0 4) (.ap 2 7)) (.ap 0 6) (.ap 7 0)) (.ap 0 8)))) (.ap 1 4) (.b3 9 (.b3 15 (.ap 9 2) (.b3 4 (.b3 7 (.b3 10 (.ap 7 2) (.ap 5 4) (.ap 3 6)) (.ap 7 3) (.ap 6 0)) (.ap 4 10) (.ap 4 1)) (.b3 16 (.ap 9 6) (.b3 18 (.ap 13 4) (.ap 14 1) (.b3 21 (.b3 19 (.ap 19 1) (.b3 10 (.b3 7 (.ap 7 2) (.b3 0 (.b3 4 (.b3 22 (.ap 4 8) (.ap 16 2) (.ap 8 6)) (.ap 1 2) (.ap 4 1)) (.ap 0 6) (.ap 0 2)) (.ap 6 0)) (.ap 1 8) (.ap 2 7)) (.ap 15 1)) (.ap 1 9) (.ap 15 2))) (.ap 15 0))) (.ap 1 3) (.ap 3 2)))) (.b3 3 (.ap 3 9) (.b3 19 (.b3 7 (.ap 7 5) (.ap 3 3) (.b3 4 (.b3 15 (.ap 15 3) (.b3 9 (.b3 6 (.ap 6 2) (.b3 0 (.b3 16 (.ap 9 6) (.ap 6 9) (.b3 18 (.ap 0 8) (.b3 21 (.ap 19 1) (.ap 15 2) (.b3 22 (.ap 4 8) (.ap 6 7) (.ap 20 0))) (.ap 16 1))) (.ap 0 2) (.ap 0 0)) (.ap 6 0)) (.ap 3 5) (.ap 1 7)) (.ap 1 6)) (.ap 3 0) (.ap 1 2))) (.ap 3 7) (.b3 18 (.ap 13 4) (.b3 10 (.b3 7 (.ap 7 2) (.ap 3 3) (.b3 4 (.b3 16 (.ap 4 5) (.ap 14 1) (.b3 22 (.ap 4 8) (.ap 18 3) (.ap 16 2))) (.ap 4 6) (.ap 1 2))) (.ap 10 7) (.ap 1 8)) (.ap 18 0))) (.ap 1 0))) (.ap 5 8) (.ap 17 2))
private def cSub32 : Cert := (.b3 20 cSub30 (.ap 14 5) cSub31)
private def cSub33 : Cert := (.b3 5 cSub29 cSub32 (.ap 2 2))
private def cSub34 : Cert := (.b3 2 cSub28 (.ap 2 11) cSub33)
private def cSub35 : Cert := (.b3 26 cSub27 cSub34 (.ap 8 8))
private def cSub36 : Cert := (.b3 17 cSub24 (.ap 11 2) cSub35)
private def cSub37 : Cert := (.b3 8 cSub23 (.ap 8 2) cSub36)
private def cSub38 : Cert := (.b3 10 (.ap 7 2) (.b3 1 (.ap 1 5) (.ap 1 8) (.b3 6 (.b3 9 (.ap 6 2) (.ap 9 4) (.b3 5 (.ap 5 0) (.b3 0 (.ap 0 5) (.ap 0 4) (.b3 2 (.ap 2 4) (.b3 8 (.ap 6 0) (.ap 2 5) (.b3 15 (.b3 17 (.ap 7 4) (.b3 18 (.ap 6 5) (.ap 2 7) (.ap 0 8)) (.ap 1 7)) (.ap 5 4) (.ap 1 6))) (.ap 0 0))) (.ap 1 3))) (.ap 6 3) (.ap 1 4))) (.b3 9 (.b3 17 (.ap 7 4) (.b3 15 (.ap 9 2) (.ap 15 1) (.b3 5 (.ap 5 3) (.b3 20 (.b3 18 (.b3 23 (.ap 13 4) (.ap 5 8) (.b3 24 (.ap 12 5) (.ap 14 4) (.b3 6 (.ap 6 6) (.b3 4 (.ap 4 7) (.ap 4 0) (.b3 16 (.ap 12 3) (.b3 22 (.ap 18 1) (.ap 6 7) (.ap 22 0)) (.ap 4 5))) (.ap 6 8)))) (.ap 17 0) (.b3 2 (.ap 2 4) (.b3 4 (.ap 4 7) (.b3 6 (.ap 6 6) (.ap 2 1) (.b3 1 (.ap 1 5) (.b3 8 (.ap 7 0) (.ap 2 5) (.ap 6 1)) (.ap 1 4))) (.ap 4 6)) (.ap 2 7))) (.ap 14 2) (.ap 10 4)) (.ap 5 4))) (.b3 5 (.ap 5 3) (.b3 23 (.b3 3 (.ap 3 9) (.b3 1 (.ap 1 10) (.ap 1 1) (.b3 6 (.ap 6 2) (.b3 24 (.b3 0 (.ap 0 11) (.ap 0 2) (.b3 2 (.ap 2 10) (.b3 8 (.ap 7 0) (.ap 2 5) (.b3 4 (.b3 15 (.ap 7 7) (.b3 16 (.ap 9 6) (.ap 14 0) (.ap 0 7)) (.ap 1 6)) (.ap 2 1) (.ap 0 3))) (.ap 0 0))) (.ap 14 4) (.ap 10 6)) (.ap 1 4))) (.ap 3 6)) (.ap 5 8) (.ap 11 5)) (.ap 5 5))) (.ap 9 4) (.ap 9 0)))
private def cSub39 : Cert := (.b3 10 (.ap 7 2) (.b3 18 (.b3 6 (.ap 6 5) (.ap 6 3) (.b3 1 (.ap 1 5) (.b3 15 (.ap 12 2) (.b3 8 (.ap 8 4) (.ap 1 6) (.b3 5 (.b3 3 (.ap 3 1) (.b3 2 (.ap 2 4) (.ap 1 0) (.b3 9 (.ap 5 3) (.ap 3 5) (.b3 16 (.b3 17 (.ap 7 4) (.ap 3 6) (.b3 20 (.ap 12 3) (.ap 10 4) (.ap 2 8))) (.ap 14 0) (.ap 2 6)))) (.ap 3 7)) (.ap 5 4) (.ap 5 2))) (.ap 11 3)) (.ap 1 4))) (.ap 10 3) (.b3 17 (.ap 7 4) (.b3 3 (.b3 20 (.b3 4 (.ap 4 7) (.b3 6 (.ap 6 6) (.ap 6 3) (.b3 1 (.ap 1 5) (.b3 16 (.ap 12 3) (.ap 4 5) (.ap 6 4)) (.ap 1 4))) (.ap 4 6)) (.ap 14 2) (.ap 18 0)) (.ap 3 6) (.ap 3 7)) (.ap 17 0))) (.b3 1 (.ap 1 5) (.b3 9 (.b3 15 (.ap 9 2) (.b3 8 (.ap 7 0) (.ap 1 6) (.b3 5 (.ap 5 3) (.b3 3 (.b3 6 (.ap 6 2) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 17 (.ap 7 4) (.b3 21 (.ap 3 8) (.b3 18 (.b3 24 (.ap 12 5) (.ap 6 8) (.b3 16 (.b3 20 (.ap 12 3) (.ap 14 2) (.b3 0 (.ap 0 8) (.b3 2 (.ap 2 6) (.ap 0 0) (.ap 2 8)) (.ap 0 9))) (.ap 15 0) (.ap 8 7))) (.ap 15 2) (.b3 2 (.ap 2 4) (.b3 4 (.b3 20 (.ap 4 7) (.ap 14 2) (.ap 18 0)) (.ap 2 1) (.ap 4 6)) (.ap 2 7))) (.ap 19 1)) (.ap 11 5))) (.ap 6 1)) (.ap 1 1) (.ap 3 7)) (.ap 5 2))) (.ap 11 3)) (.b3 17 (.ap 7 4) (.ap 1 7) (.b3 5 (.b3 3 (.ap 3 1) (.b3 2 (.ap 2 4) (.ap 1 0) (.b3 6 (.ap 5 0) (.ap 3 2) (.ap 2 3))) (.ap 3 7)) (.ap 1 3) (.ap 5 5))) (.ap 9 0)) (.ap 1 8)))
private def cSub40 : Cert := (.b3 19 (.ap 7 5) cSub38 cSub39)
private def cSub41 : Cert := (.b3 3 (.ap 3 8) (.ap 3 1) (.b3 0 (.b3 6 (.ap 0 5) (.ap 5 0) (.b3 9 (.b3 19 (.b3 16 (.ap 13 2) (.b3 15 (.ap 9 5) (.ap 14 0) (.b3 18 (.ap 0 8) (.ap 14 1) (.b3 23 (.ap 19 1) (.ap 5 8) (.b3 17 (.ap 13 3) (.b3 20 (.ap 19 0) (.ap 14 2) (.b3 24 (.ap 0 11) (.b3 4 (.b3 2 (.ap 0 1) (.b3 8 (.ap 4 3) (.ap 8 7) (.b3 10 (.b3 1 (.ap 1 8) (.b3 22 (.ap 4 8) (.b3 25 (.ap 13 5) (.ap 7 8) (.ap 11 6)) (.ap 8 6)) (.ap 1 6)) (.ap 10 6) (.ap 10 4))) (.ap 2 8)) (.ap 4 9) (.ap 4 6)) (.ap 6 8))) (.ap 11 5))))) (.ap 6 4)) (.b3 24 (.ap 0 11) (.ap 14 4) (.b3 15 (.ap 9 5) (.b3 16 (.b3 10 (.ap 10 2) (.ap 5 4) (.b3 2 (.ap 2 6) (.b3 8 (.ap 0 7) (.ap 2 5) (.ap 6 1)) (.ap 2 3))) (.ap 14 0) (.ap 6 4)) (.ap 6 8))) (.ap 3 7)) (.ap 5 1) (.ap 3 2))) (.ap 0 6) (.b3 6 (.b3 9 (.ap 6 2) (.ap 5 1) (.b3 18 (.ap 6 5) (.b3 10 (.b3 16 (.ap 10 2) (.ap 14 1) (.b3 2 (.ap 2 3) (.b3 8 (.ap 8 1) (.ap 2 5) (.ap 0 7)) (.ap 2 6))) (.ap 10 3) (.ap 9 0)) (.ap 0 8))) (.ap 5 0) (.ap 0 2))))
private def cSub42 : Cert := (.b3 17 (.ap 13 3) (.b3 8 (.b3 4 (.ap 4 3) (.b3 10 (.ap 8 1) (.ap 4 2) (.b3 0 (.b3 9 (.b3 15 (.ap 9 5) (.b3 16 (.ap 0 7) (.ap 15 0) (.b3 6 (.ap 0 5) (.b3 22 (.b3 2 (.ap 2 9) (.ap 2 1) (.b3 18 (.ap 0 8) (.b3 20 (.ap 20 0) (.ap 14 2) (.ap 2 8)) (.ap 2 7))) (.ap 6 7) (.ap 10 5)) (.ap 6 4))) (.ap 5 4)) (.ap 4 4) (.ap 9 0)) (.ap 0 6) (.ap 0 4))) (.b3 3 (.ap 3 8) (.b3 10 (.ap 8 1) (.ap 3 6) (.b3 0 (.b3 6 (.ap 0 5) (.b3 9 (.b3 15 (.ap 9 5) (.b3 16 (.ap 0 7) (.ap 15 0) (.ap 4 5)) (.ap 5 4)) (.ap 3 2) (.ap 9 0)) (.ap 4 0)) (.ap 0 6) (.ap 0 4))) (.ap 3 0))) (.b3 20 (.b3 6 (.ap 6 6) (.ap 6 0) (.b3 4 (.ap 4 7) (.b3 1 (.b3 16 (.ap 12 3) (.b3 25 (.ap 1 11) (.ap 7 8) (.b3 15 (.b3 9 (.ap 9 5) (.ap 4 4) (.b3 3 (.ap 3 8) (.b3 10 (.ap 10 4) (.ap 3 6) (.ap 9 0)) (.ap 3 2))) (.ap 15 0) (.ap 5 9))) (.ap 6 4)) (.ap 1 2) (.ap 1 4)) (.ap 4 0))) (.ap 8 5) (.b3 2 (.b3 0 (.b3 6 (.ap 0 5) (.ap 6 0) (.b3 1 (.ap 0 0) (.b3 4 (.ap 0 1) (.ap 1 2) (.ap 4 0)) (.ap 1 4))) (.ap 0 6) (.b3 22 (.ap 2 9) (.b3 10 (.b3 6 (.ap 2 3) (.ap 6 7) (.b3 3 (.ap 3 8) (.b3 16 (.ap 10 2) (.b3 18 (.ap 2 7) (.ap 14 3) (.b3 9 (.b3 15 (.ap 9 5) (.ap 8 6) (.b3 19 (.b3 1 (.ap 1 8) (.b3 4 (.b3 24 (.ap 2 10) (.ap 8 7) (.ap 6 8)) (.ap 1 2) (.ap 4 6)) (.ap 1 4)) (.ap 16 2) (.ap 11 3))) (.ap 7 0) (.ap 0 8))) (.ap 6 4)) (.ap 0 2))) (.b3 3 (.ap 3 8) (.ap 3 6) (.b3 4 (.b3 6 (.ap 2 1) (.ap 6 7) (.ap 0 2)) (.ap 4 2) (.ap 3 0))) (.ap 0 9)) (.ap 0 10))) (.ap 2 5) (.ap 2 8))) (.ap 5 2)) (.ap 5 5))
private def cSub43 : Cert := (.b3 5 (.ap 5 7) cSub41 cSub42)
private def cSub44 : Cert := (.b3 8 (.ap 8 3) (.ap 8 5) (.b3 26 (.b3 0 (.ap 0 12) (.ap 0 6) (.b3 6 (.ap 6 9) (.b3 5 (.b3 10 (.ap 10 2) (.ap 6 3) (.b3 9 (.ap 5 3) (.b3 4 (.b3 3 (.ap 3 0) (.ap 3 2) (.b3 17 (.b3 19 (.ap 12 6) (.ap 9 4) (.ap 3 7)) (.ap 14 2) (.ap 3 6))) (.ap 4 4) (.ap 0 3)) (.ap 9 0))) (.ap 5 0) (.ap 5 2)) (.b3 10 (.ap 10 2) (.b3 4 (.b3 15 (.ap 4 10) (.ap 10 4) (.b3 18 (.b3 17 (.ap 16 0) (.ap 14 2) (.b3 19 (.ap 12 6) (.b3 1 (.b3 9 (.b3 5 (.ap 5 3) (.b3 3 (.b3 22 (.ap 4 8) (.b3 23 (.ap 1 10) (.ap 5 8) (.ap 11 5)) (.ap 0 10)) (.ap 3 1) (.ap 0 2)) (.ap 5 5)) (.ap 9 4) (.ap 9 5)) (.ap 1 8) (.ap 1 9)) (.ap 11 3))) (.ap 10 3) (.ap 15 2))) (.ap 4 2) (.ap 0 3)) (.ap 6 1)))) (.ap 14 5) (.b3 17 (.b3 9 (.ap 9 3) (.b3 5 (.b3 19 (.ap 5 6) (.ap 9 4) (.b3 15 (.ap 13 1) (.b3 3 (.b3 1 (.ap 1 1) (.b3 4 (.ap 3 0) (.ap 4 4) (.b3 0 (.b3 6 (.ap 0 5) (.b3 10 (.ap 3 6) (.ap 10 4) (.b3 18 (.ap 16 0) (.b3 22 (.ap 12 4) (.ap 6 7) (.b3 23 (.ap 3 9) (.ap 7 7) (.ap 19 1))) (.ap 10 7))) (.ap 4 1)) (.ap 0 6) (.ap 0 3))) (.ap 1 9)) (.ap 3 5) (.ap 3 7)) (.ap 11 3))) (.ap 5 1) (.ap 5 2)) (.b3 10 (.ap 10 2) (.b3 15 (.ap 13 1) (.ap 10 4) (.ap 9 5)) (.ap 9 0))) (.ap 14 2) (.ap 8 8))))
private def cSub45 : Cert := (.b3 19 (.ap 13 2) (.b3 9 (.b3 2 (.ap 2 6) (.b3 8 (.ap 8 3) (.ap 2 5) (.b3 5 (.ap 5 3) (.b3 6 (.ap 6 2) (.ap 5 0) (.b3 10 (.ap 10 2) (.b3 1 (.b3 4 (.b3 15 (.ap 9 2) (.ap 5 4) (.b3 18 (.b3 0 (.ap 0 8) (.ap 0 6) (.b3 3 (.b3 22 (.ap 4 8) (.b3 23 (.ap 1 10) (.ap 5 8) (.b3 17 (.ap 1 7) (.b3 24 (.ap 12 5) (.ap 10 6) (.ap 6 8)) (.ap 11 5))) (.ap 0 10)) (.ap 3 1) (.ap 0 2))) (.ap 2 7) (.ap 15 2))) (.ap 4 2) (.ap 4 1)) (.ap 1 8) (.ap 1 9)) (.ap 6 1))) (.ap 5 2))) (.ap 2 8)) (.ap 9 4) (.b3 10 (.ap 10 2) (.b3 1 (.b3 15 (.b3 18 (.ap 12 2) (.ap 10 3) (.b3 0 (.b3 2 (.ap 0 0) (.b3 4 (.b3 6 (.ap 0 5) (.ap 6 3) (.b3 8 (.ap 0 7) (.ap 2 5) (.b3 22 (.ap 4 8) (.b3 24 (.ap 0 11) (.ap 14 4) (.ap 18 2)) (.ap 18 1)))) (.ap 4 2) (.ap 4 6)) (.ap 2 8)) (.ap 0 6) (.ap 0 8))) (.b3 23 (.ap 1 10) (.ap 7 7) (.b3 17 (.b3 18 (.ap 16 0) (.ap 10 3) (.b3 0 (.b3 2 (.ap 0 0) (.b3 4 (.b3 6 (.ap 0 5) (.ap 6 3) (.b3 8 (.ap 0 7) (.ap 2 5) (.b3 5 (.b3 3 (.ap 1 1) (.b3 22 (.ap 4 8) (.b3 24 (.ap 0 11) (.ap 14 4) (.ap 18 2)) (.ap 18 1)) (.ap 3 2)) (.ap 5 4) (.ap 5 2)))) (.ap 4 2) (.ap 4 6)) (.ap 2 8)) (.ap 0 6) (.ap 0 8))) (.ap 15 1) (.ap 11 5))) (.ap 9 5)) (.ap 1 8) (.ap 1 9)) (.ap 9 0))) (.ap 19 0))
private def cSub46 : Cert := (.b3 20 (.ap 12 3) cSub44 cSub45)
private def cSub47 : Cert := (.b3 15 (.b3 18 (.ap 12 2) (.ap 14 1) (.b3 25 (.b3 1 (.ap 1 11) (.b3 4 (.b3 0 (.b3 24 (.ap 0 11) (.b3 8 (.ap 4 3) (.ap 8 7) (.b3 5 (.ap 5 9) (.b3 6 (.ap 0 5) (.ap 5 0) (.b3 9 (.ap 9 2) (.ap 1 3) (.b3 3 (.b3 19 (.ap 13 5) (.ap 14 4) (.b3 17 (.ap 13 1) (.b3 10 (.b3 20 (.ap 0 9) (.ap 16 3) (.ap 19 0)) (.ap 10 6) (.ap 6 1)) (.ap 17 1))) (.ap 3 1) (.ap 3 2)))) (.ap 5 2))) (.ap 18 2)) (.ap 0 6) (.b3 9 (.ap 9 2) (.b3 5 (.ap 5 9) (.ap 1 3) (.b3 8 (.ap 4 3) (.ap 7 0) (.ap 5 2))) (.ap 0 8))) (.ap 1 2) (.ap 4 6)) (.ap 1 9)) (.ap 7 8) (.ap 11 6))) (.ap 14 0) (.b3 18 (.b3 6 (.ap 6 5) (.b3 8 (.ap 8 4) (.ap 6 0) (.b3 5 (.b3 9 (.ap 5 3) (.b3 19 (.ap 5 6) (.ap 9 4) (.ap 11 3)) (.ap 9 5)) (.ap 5 0) (.ap 5 2))) (.b3 24 (.ap 12 5) (.b3 8 (.ap 8 4) (.ap 8 7) (.b3 4 (.b3 19 (.b3 5 (.ap 5 6) (.b3 9 (.b3 0 (.ap 0 8) (.ap 0 6) (.b3 3 (.b3 20 (.ap 4 7) (.ap 16 3) (.b3 2 (.ap 2 0) (.b3 22 (.ap 4 8) (.b3 10 (.b3 1 (.ap 1 8) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 17 (.ap 3 6) (.b3 25 (.ap 13 5) (.ap 7 8) (.ap 15 4)) (.ap 11 5))) (.ap 1 9)) (.ap 10 5) (.ap 0 9)) (.ap 0 10)) (.ap 2 8))) (.ap 3 1) (.ap 0 2))) (.ap 5 1) (.ap 9 5)) (.ap 5 2)) (.ap 14 4) (.ap 11 3)) (.ap 4 9) (.ap 4 1))) (.ap 6 8))) (.ap 14 1) (.ap 15 2)))
private def cSub48 : Cert := (.b3 16 cSub46 cSub47 (.ap 11 4))
private def cSub49 : Cert := (.b3 21 cSub43 (.ap 7 6) cSub48)
private def cSub50 : Cert := (.b3 2 (.ap 2 6) (.b3 8 (.ap 8 3) (.ap 2 5) (.b3 5 (.ap 5 3) (.b3 6 (.ap 6 2) (.b3 10 (.ap 10 2) (.ap 5 4) (.b3 4 (.b3 22 (.ap 4 8) (.ap 6 7) (.b3 23 (.ap 9 6) (.ap 5 8) (.b3 17 (.ap 9 3) (.b3 19 (.ap 13 2) (.ap 15 1) (.b3 20 (.ap 4 7) (.ap 14 2) (.b3 24 (.b3 0 (.ap 0 11) (.b3 1 (.b3 3 (.b3 18 (.ap 12 5) (.b3 21 (.ap 3 8) (.ap 15 2) (.ap 19 1)) (.ap 18 1)) (.ap 0 2) (.ap 3 7)) (.ap 0 0) (.ap 1 8)) (.ap 0 10)) (.ap 6 8) (.ap 20 1)))) (.ap 11 5)))) (.ap 2 1) (.ap 4 2))) (.ap 6 0)) (.ap 5 2))) (.b3 20 (.ap 12 3) (.b3 8 (.ap 8 3) (.ap 8 5) (.b3 5 (.ap 5 3) (.b3 6 (.ap 6 2) (.b3 10 (.ap 10 2) (.ap 10 4) (.b3 4 (.b3 17 (.ap 9 3) (.ap 14 2) (.b3 22 (.ap 4 8) (.ap 6 7) (.b3 23 (.ap 9 6) (.ap 5 8) (.ap 11 5)))) (.ap 4 0) (.ap 4 2))) (.ap 6 0)) (.ap 5 2))) (.ap 2 8)))
private def cSub51 : Cert := (.b3 6 (.ap 6 2) (.b3 5 (.ap 5 3) (.b3 25 (.b3 4 (.b3 22 (.ap 4 8) (.ap 6 7) (.b3 10 (.b3 19 (.ap 13 5) (.b3 17 (.ap 9 7) (.ap 15 1) (.b3 23 (.b3 3 (.ap 3 9) (.b3 0 (.b3 1 (.ap 1 11) (.ap 1 1) (.b3 18 (.ap 0 8) (.b3 20 (.ap 0 9) (.ap 18 0) (.b3 2 (.ap 0 1) (.b3 8 (.ap 4 3) (.ap 2 5) (.b3 21 (.ap 21 1) (.ap 15 2) (.ap 1 9))) (.ap 2 8))) (.ap 16 0))) (.ap 0 2) (.ap 0 10)) (.ap 3 3)) (.ap 5 8) (.ap 11 5))) (.ap 16 2)) (.ap 5 4) (.ap 10 5))) (.ap 4 0) (.b3 1 (.ap 1 11) (.b3 3 (.b3 8 (.ap 3 4) (.ap 1 6) (.b3 10 (.b3 21 (.ap 3 8) (.b3 18 (.b3 0 (.ap 0 8) (.b3 2 (.ap 2 7) (.ap 0 0) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 17 (.ap 9 7) (.b3 19 (.ap 13 5) (.ap 17 1) (.b3 20 (.b3 22 (.ap 18 1) (.ap 6 7) (.ap 16 2)) (.ap 14 2) (.ap 2 8))) (.ap 11 5)))) (.ap 0 7)) (.ap 15 2) (.ap 4 6)) (.ap 11 4)) (.ap 5 4) (.ap 4 5))) (.ap 1 1) (.ap 3 3)) (.ap 1 2))) (.ap 5 9) (.ap 7 8)) (.b3 17 (.ap 9 3) (.b3 3 (.b3 8 (.ap 3 4) (.b3 21 (.ap 3 8) (.b3 25 (.b3 1 (.ap 1 11) (.ap 1 6) (.b3 4 (.b3 2 (.ap 2 0) (.ap 2 5) (.b3 19 (.ap 13 5) (.ap 17 1) (.b3 10 (.b3 20 (.ap 4 7) (.ap 8 5) (.ap 2 8)) (.ap 6 3) (.ap 1 8)))) (.ap 4 1) (.ap 1 2))) (.ap 17 3) (.ap 7 8)) (.ap 11 4)) (.ap 5 2)) (.b3 25 (.b3 19 (.ap 13 5) (.ap 15 1) (.b3 22 (.b3 1 (.ap 1 11) (.b3 2 (.ap 2 9) (.ap 1 0) (.b3 8 (.b3 10 (.ap 8 1) (.ap 3 6) (.b3 0 (.b3 4 (.ap 4 8) (.b3 18 (.ap 0 8) (.b3 20 (.b3 21 (.ap 20 0) (.ap 15 2) (.ap 11 4)) (.ap 14 2) (.ap 2 8)) (.ap 2 7)) (.ap 4 5)) (.ap 0 2) (.ap 0 4))) (.ap 1 6) (.ap 5 2))) (.b3 4 (.ap 4 8) (.b3 2 (.ap 2 9) (.ap 2 1) (.b3 0 (.b3 8 (.b3 10 (.ap 8 1) (.ap 3 6) (.ap 1 8)) (.ap 4 1) (.ap 5 2)) (.ap 0 2) (.ap 0 0))) (.ap 1 2))) (.ap 6 7) (.ap 16 2))) (.ap 3 10) (.ap 7 8)) (.ap 3 3)) (.ap 5 5))) (.ap 6 4))
private def cSub52 : Cert := (.b3 16 cSub50 (.ap 14 0) cSub51)
private def cSub53 : Cert := (.b3 15 (.ap 9 2) cSub52 (.ap 7 3))
private def cSub54 : Cert := (.b3 4 (.b3 20 (.ap 4 7) (.b3 8 (.ap 3 4) (.ap 8 5) (.b3 5 (.ap 3 0) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 17 (.b3 15 (.ap 13 1) (.b3 10 (.ap 3 6) (.ap 10 4) (.b3 21 (.ap 3 8) (.ap 9 5) (.b3 1 (.b3 16 (.b3 19 (.ap 13 2) (.ap 9 4) (.ap 19 1)) (.ap 14 0) (.ap 11 4)) (.ap 1 3) (.ap 1 9)))) (.ap 7 7)) (.ap 14 2) (.ap 11 5))) (.ap 5 2))) (.b3 2 (.ap 2 0) (.b3 8 (.ap 3 4) (.ap 2 5) (.b3 5 (.ap 3 0) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 26 (.b3 15 (.ap 4 10) (.b3 19 (.ap 12 6) (.ap 9 4) (.b3 21 (.ap 3 8) (.ap 9 5) (.ap 19 1))) (.ap 7 7)) (.ap 2 11) (.ap 20 2))) (.ap 5 2))) (.ap 2 8))) (.ap 4 4) (.b3 15 (.b3 18 (.ap 12 2) (.b3 10 (.b3 16 (.ap 10 2) (.ap 14 1) (.b3 21 (.ap 3 8) (.b3 24 (.b3 0 (.ap 0 11) (.ap 0 8) (.b3 2 (.ap 2 10) (.b3 6 (.ap 6 8) (.b3 8 (.ap 3 4) (.ap 2 5) (.ap 0 7)) (.ap 6 4)) (.ap 0 1))) (.ap 18 2) (.b3 8 (.ap 3 4) (.b3 20 (.ap 10 4) (.ap 8 5) (.ap 16 3)) (.ap 8 7))) (.ap 11 4))) (.ap 10 3) (.ap 4 2)) (.ap 4 6)) (.b3 21 (.ap 3 8) (.ap 9 5) (.b3 16 (.b3 10 (.ap 10 2) (.b3 8 (.ap 3 4) (.ap 8 0) (.b3 5 (.b3 1 (.ap 1 1) (.b3 6 (.b3 0 (.ap 0 5) (.b3 18 (.ap 6 5) (.ap 0 8) (.ap 4 6)) (.ap 0 3)) (.ap 6 3) (.ap 4 1)) (.ap 1 9)) (.ap 5 4) (.ap 5 2))) (.ap 4 2)) (.ap 14 0) (.ap 11 4))) (.ap 7 3)))
private def cSub55 : Cert := (.b3 15 (.b3 25 (.b3 19 (.ap 13 5) (.ap 9 4) (.b3 17 (.ap 13 1) (.b3 1 (.ap 1 11) (.ap 1 7) (.b3 4 (.b3 6 (.b3 10 (.b3 20 (.ap 4 7) (.ap 14 2) (.b3 2 (.ap 2 3) (.b3 8 (.ap 4 3) (.ap 2 5) (.b3 5 (.ap 5 9) (.b3 16 (.ap 4 5) (.ap 2 6) (.b3 0 (.ap 0 5) (.b3 18 (.ap 6 5) (.ap 0 8) (.ap 16 1)) (.ap 0 7))) (.ap 5 2))) (.ap 2 8))) (.ap 3 6) (.ap 1 8)) (.ap 3 2) (.ap 1 4)) (.ap 4 4) (.ap 1 2))) (.b3 5 (.ap 5 9) (.b3 1 (.ap 1 11) (.ap 1 3) (.b3 4 (.b3 6 (.b3 18 (.ap 6 5) (.b3 0 (.ap 0 5) (.ap 0 8) (.b3 2 (.ap 2 1) (.b3 8 (.ap 4 3) (.ap 2 5) (.b3 10 (.b3 16 (.ap 4 5) (.ap 2 6) (.ap 0 7)) (.ap 2 7) (.ap 1 8))) (.ap 0 0))) (.ap 17 0)) (.ap 3 2) (.ap 1 4)) (.ap 4 4) (.ap 1 2))) (.ap 5 5)))) (.ap 3 10) (.b3 18 (.ap 12 2) (.b3 16 (.b3 10 (.ap 10 2) (.ap 10 3) (.b3 4 (.b3 19 (.ap 13 2) (.ap 9 4) (.b3 22 (.ap 4 8) (.ap 14 3) (.ap 19 2))) (.ap 4 4) (.ap 4 2))) (.ap 14 1) (.ap 7 8)) (.ap 11 6))) (.ap 3 5) (.ap 7 3))
private def cSub56 : Cert := (.b3 3 cSub54 cSub55 (.ap 3 3))
private def cSub57 : Cert := (.b3 9 cSub53 cSub56 (.ap 7 1))
private def cSub58 : Cert := (.b3 7 cSub40 cSub49 cSub57)
private def cSub59 : Cert := (.b3 21 (.ap 13 3) (.ap 7 6) (.b3 15 (.ap 13 1) (.b3 9 (.ap 9 3) (.ap 9 2) (.b3 2 (.b3 11 (.b3 18 (.ap 2 7) (.ap 12 2) (.b3 0 (.b3 20 (.ap 0 9) (.b3 4 (.ap 0 1) (.ap 4 7) (.b3 23 (.ap 11 5) (.ap 7 7) (.ap 9 6))) (.ap 16 1)) (.ap 0 6) (.ap 0 8))) (.ap 7 3) (.ap 11 4)) (.ap 2 4) (.ap 2 6))) (.b3 9 (.ap 9 3) (.b3 11 (.b3 5 (.ap 5 5) (.ap 5 1) (.b3 24 (.ap 10 6) (.b3 18 (.b3 2 (.ap 2 7) (.ap 2 4) (.b3 4 (.ap 4 6) (.ap 4 9) (.b3 0 (.b3 3 (.ap 3 6) (.b3 6 (.b3 8 (.ap 8 4) (.ap 7 0) (.ap 2 2)) (.ap 6 2) (.ap 2 1)) (.ap 3 0)) (.ap 0 11) (.ap 0 1)))) (.ap 12 5) (.ap 15 2)) (.b3 6 (.b3 2 (.ap 2 3) (.ap 2 4) (.b3 8 (.ap 6 1) (.ap 7 0) (.ap 8 7))) (.ap 6 2) (.ap 6 8)))) (.ap 7 1) (.ap 11 4)) (.ap 9 5))))
private def cSub60 : Cert := (.b3 18 (.b3 2 (.ap 2 7) (.ap 2 4) (.b3 8 (.ap 8 4) (.b3 9 (.b3 0 (.ap 0 8) (.ap 0 6) (.b3 4 (.b3 11 (.ap 4 6) (.ap 8 2) (.b3 5 (.ap 5 3) (.b3 6 (.b3 3 (.ap 3 2) (.ap 3 1) (.b3 19 (.b3 1 (.ap 1 8) (.b3 15 (.b3 20 (.ap 6 6) (.ap 8 5) (.ap 2 8)) (.ap 1 6) (.ap 15 0)) (.ap 1 0)) (.ap 5 6) (.ap 3 7))) (.ap 6 0) (.ap 6 4)) (.ap 5 5))) (.ap 4 3) (.ap 0 1))) (.ap 7 0) (.ap 2 6)) (.b3 0 (.b3 5 (.ap 0 4) (.b3 9 (.ap 0 8) (.ap 5 1) (.ap 2 6)) (.ap 2 2)) (.ap 0 6) (.ap 0 7)))) (.b3 15 (.b3 24 (.b3 2 (.ap 2 10) (.ap 2 4) (.b3 6 (.ap 6 8) (.ap 6 5) (.b3 11 (.ap 11 1) (.b3 4 (.b3 9 (.b3 3 (.ap 3 5) (.ap 3 3) (.b3 0 (.b3 8 (.ap 0 3) (.ap 8 2) (.b3 5 (.ap 5 4) (.b3 21 (.ap 9 5) (.ap 7 6) (.b3 19 (.b3 1 (.ap 1 8) (.b3 22 (.ap 4 8) (.ap 14 3) (.b3 20 (.ap 0 9) (.b3 23 (.ap 15 3) (.ap 1 10) (.ap 21 0)) (.ap 20 0))) (.ap 1 0)) (.ap 5 6) (.ap 17 1))) (.ap 2 2))) (.ap 0 6) (.ap 0 2))) (.ap 7 1) (.ap 2 6)) (.ap 4 6) (.ap 2 1)) (.ap 6 4)))) (.ap 12 5) (.b3 20 (.ap 10 4) (.b3 8 (.b3 6 (.ap 6 1) (.ap 6 5) (.b3 11 (.ap 11 1) (.b3 3 (.ap 3 4) (.ap 3 3) (.b3 0 (.b3 4 (.ap 0 3) (.ap 4 7) (.b3 2 (.b3 5 (.ap 5 4) (.b3 9 (.ap 8 0) (.ap 7 1) (.ap 3 2)) (.ap 4 0)) (.ap 2 8) (.ap 2 1))) (.ap 0 6) (.ap 0 2))) (.ap 6 4))) (.ap 8 5) (.ap 8 7)) (.ap 16 3))) (.ap 12 2) (.ap 15 0)) (.ap 16 0))
private def cSub61 : Cert := (.b3 17 cSub59 (.ap 7 4) cSub60)
private def cSub62 : Cert := (.b3 5 (.b3 9 (.ap 5 3) (.ap 9 4) (.b3 15 (.ap 5 9) (.b3 11 (.b3 8 (.ap 5 2) (.b3 1 (.ap 1 11) (.ap 1 6) (.b3 2 (.b3 4 (.b3 17 (.ap 5 5) (.ap 15 1) (.ap 1 7)) (.ap 4 3) (.ap 1 2)) (.ap 2 5) (.ap 2 6))) (.ap 7 0)) (.ap 11 3) (.ap 7 1)) (.b3 21 (.ap 5 7) (.b3 3 (.b3 8 (.ap 3 4) (.b3 2 (.b3 4 (.ap 3 0) (.ap 4 3) (.b3 1 (.ap 1 11) (.b3 11 (.b3 17 (.ap 3 6) (.ap 17 1) (.ap 15 0)) (.ap 1 9) (.ap 7 3)) (.ap 1 2))) (.ap 2 5) (.ap 2 6)) (.ap 7 0)) (.ap 3 8) (.ap 3 5)) (.ap 9 5)))) (.ap 5 6) (.b3 9 (.b3 17 (.ap 9 7) (.b3 11 (.ap 9 1) (.ap 11 2) (.b3 8 (.ap 8 0) (.b3 15 (.b3 3 (.ap 3 5) (.b3 20 (.ap 15 4) (.ap 8 5) (.b3 2 (.b3 6 (.ap 2 3) (.b3 18 (.ap 2 7) (.ap 6 5) (.ap 16 1)) (.ap 6 4)) (.ap 2 5) (.ap 2 8))) (.ap 3 3)) (.ap 15 1) (.ap 7 3)) (.ap 5 2))) (.b3 11 (.ap 9 1) (.b3 3 (.b3 6 (.ap 3 2) (.b3 1 (.ap 1 11) (.ap 1 4) (.b3 8 (.ap 3 4) (.ap 8 2) (.b3 0 (.b3 15 (.ap 3 5) (.ap 11 3) (.ap 1 6)) (.ap 0 5) (.ap 0 7)))) (.ap 5 0)) (.ap 3 7) (.ap 3 1)) (.ap 5 5))) (.ap 9 4) (.ap 5 1)))
private def cSub63 : Cert := (.b3 8 (.b3 9 (.ap 8 0) (.ap 4 4) (.b3 5 (.b3 2 (.ap 2 2) (.b3 0 (.ap 0 4) (.ap 0 1) (.b3 3 (.ap 3 4) (.ap 2 0) (.b3 6 (.ap 6 1) (.ap 2 1) (.ap 3 2)))) (.ap 2 6)) (.b3 3 (.ap 3 4) (.ap 3 0) (.b3 6 (.ap 6 1) (.ap 4 0) (.ap 3 2))) (.ap 5 1))) (.ap 4 3) (.b3 9 (.b3 24 (.b3 20 (.ap 20 1) (.ap 4 7) (.b3 17 (.ap 9 7) (.b3 11 (.ap 9 1) (.ap 11 2) (.b3 2 (.ap 2 10) (.b3 0 (.b3 3 (.b3 5 (.ap 0 4) (.b3 6 (.ap 3 2) (.ap 2 1) (.ap 6 4)) (.ap 5 2)) (.ap 2 0) (.ap 3 7)) (.ap 0 1) (.ap 0 7)) (.ap 2 8))) (.b3 23 (.ap 23 0) (.b3 1 (.ap 1 11) (.ap 1 10) (.b3 5 (.ap 5 3) (.ap 5 8) (.b3 2 (.ap 2 10) (.b3 0 (.b3 3 (.b3 6 (.ap 3 2) (.ap 2 1) (.ap 6 0)) (.ap 2 0) (.ap 3 1)) (.ap 0 1) (.ap 0 7)) (.ap 2 2)))) (.ap 17 2)))) (.ap 4 9) (.ap 8 7)) (.ap 4 4) (.ap 7 0)))
private def cSub64 : Cert := (.b3 21 (.ap 21 1) (.b3 3 (.ap 3 9) (.ap 3 8) (.b3 11 (.b3 15 (.ap 11 1) (.b3 9 (.ap 9 1) (.ap 9 5) (.b3 8 (.b3 5 (.ap 5 2) (.b3 6 (.ap 6 1) (.b3 0 (.ap 0 10) (.ap 0 5) (.b3 18 (.ap 11 6) (.ap 6 5) (.ap 0 8))) (.ap 3 2)) (.ap 5 1)) (.ap 1 6) (.ap 7 0))) (.b3 9 (.ap 9 1) (.b3 5 (.b3 17 (.ap 11 5) (.ap 1 7) (.ap 15 1)) (.ap 1 3) (.ap 3 1)) (.ap 3 5))) (.ap 1 9) (.ap 3 7))) (.b3 11 (.b3 17 (.ap 11 5) (.b3 9 (.ap 9 1) (.ap 1 7) (.b3 15 (.ap 11 1) (.b3 8 (.b3 5 (.ap 5 2) (.b3 3 (.ap 3 9) (.ap 1 1) (.b3 6 (.ap 6 1) (.b3 0 (.ap 0 10) (.ap 0 5) (.b3 18 (.ap 11 6) (.ap 6 5) (.ap 0 8))) (.ap 3 2))) (.ap 5 1)) (.ap 1 6) (.ap 7 0)) (.ap 9 5))) (.ap 17 1)) (.b3 17 (.b3 20 (.ap 17 2) (.b3 26 (.b3 8 (.ap 8 8) (.ap 8 5) (.b3 0 (.ap 0 12) (.b3 6 (.b3 2 (.ap 2 3) (.ap 2 8) (.b3 3 (.ap 3 9) (.b3 5 (.b3 9 (.ap 9 7) (.b3 15 (.ap 5 9) (.ap 3 5) (.b3 18 (.ap 10 7) (.ap 0 8) (.ap 15 2))) (.ap 2 6)) (.ap 1 1) (.ap 2 2)) (.ap 2 0))) (.ap 0 5) (.ap 4 1)) (.ap 0 7))) (.ap 14 5) (.ap 16 4)) (.ap 19 0)) (.ap 11 2) (.ap 17 1)) (.ap 11 4)))
private def cSub65 : Cert := (.b3 15 (.b3 17 (.ap 13 1) (.b3 9 (.b3 11 (.ap 11 1) (.ap 11 2) (.b3 3 (.ap 3 5) (.b3 5 (.ap 5 9) (.ap 1 1) (.b3 8 (.ap 8 6) (.b3 20 (.ap 15 4) (.ap 8 5) (.b3 2 (.b3 6 (.ap 2 3) (.b3 18 (.ap 2 7) (.ap 6 5) (.ap 4 6)) (.ap 6 4)) (.ap 2 5) (.ap 2 8))) (.ap 5 2))) (.ap 3 7))) (.ap 1 7) (.ap 9 6)) (.b3 11 (.ap 11 1) (.b3 8 (.ap 8 6) (.ap 8 2) (.b3 6 (.b3 20 (.ap 6 6) (.b3 2 (.ap 2 3) (.ap 2 8) (.b3 5 (.ap 5 9) (.b3 3 (.b3 0 (.ap 0 2) (.b3 9 (.ap 3 5) (.ap 1 3) (.ap 9 6)) (.ap 0 7)) (.ap 1 1) (.ap 2 0)) (.ap 2 2))) (.ap 17 2)) (.ap 1 4) (.ap 4 1))) (.ap 11 5))) (.b3 9 (.b3 8 (.ap 8 0) (.ap 1 6) (.b3 0 (.b3 18 (.ap 0 8) (.ap 12 2) (.b3 11 (.ap 0 10) (.b3 6 (.b3 17 (.ap 9 7) (.ap 11 2) (.ap 17 0)) (.ap 1 4) (.ap 4 1)) (.ap 4 6))) (.b3 6 (.b3 2 (.ap 2 3) (.ap 0 0) (.b3 3 (.ap 3 2) (.b3 5 (.ap 5 3) (.ap 1 1) (.ap 2 2)) (.ap 2 0))) (.ap 0 5) (.ap 4 1)) (.ap 0 7))) (.ap 9 2) (.ap 9 6)) (.ap 7 7))
private def cSub66 : Cert := (.b3 23 cSub64 (.ap 1 10) cSub65)
private def cSub67 : Cert := (.b3 1 (.ap 1 11) cSub66 (.ap 1 2))
private def cSub68 : Cert := (.b3 4 (.ap 4 8) cSub63 cSub67)
private def cSub69 : Cert := (.b3 18 (.b3 2 (.ap 2 7) (.ap 2 9) (.b3 11 (.ap 11 6) (.b3 8 (.ap 8 4) (.ap 8 2) (.b3 0 (.b3 5 (.ap 0 4) (.b3 6 (.b3 9 (.ap 0 8) (.b3 1 (.ap 1 11) (.ap 1 3) (.b3 3 (.ap 0 2) (.b3 4 (.b3 15 (.b3 17 (.ap 13 1) (.ap 5 5) (.b3 21 (.ap 15 2) (.ap 3 8) (.ap 17 1))) (.ap 3 5) (.ap 1 6)) (.ap 4 4) (.ap 1 2)) (.ap 1 0))) (.ap 2 6)) (.ap 6 7) (.ap 6 0)) (.ap 2 2)) (.ap 0 10) (.ap 0 7))) (.b3 6 (.b3 20 (.ap 6 6) (.b3 8 (.ap 8 4) (.ap 8 5) (.b3 21 (.b3 5 (.ap 5 7) (.b3 15 (.ap 15 2) (.b3 9 (.b3 0 (.ap 0 8) (.b3 3 (.ap 3 2) (.b3 1 (.ap 1 11) (.ap 1 1) (.b3 4 (.b3 17 (.ap 9 7) (.ap 12 4) (.b3 23 (.ap 13 4) (.ap 5 8) (.ap 11 5))) (.ap 4 7) (.ap 1 2))) (.ap 3 7)) (.ap 0 7)) (.ap 9 2) (.ap 2 6)) (.ap 11 3)) (.ap 5 2)) (.ap 20 0) (.ap 11 4))) (.ap 2 8)) (.ap 6 7) (.ap 6 4)))) (.ap 14 3) (.b3 17 (.b3 21 (.ap 17 3) (.b3 3 (.ap 3 6) (.ap 3 8) (.b3 20 (.b3 6 (.ap 6 6) (.ap 6 7) (.b3 0 (.ap 0 9) (.b3 9 (.ap 9 7) (.b3 11 (.b3 2 (.ap 2 8) (.ap 2 9) (.b3 1 (.ap 1 11) (.b3 4 (.b3 5 (.ap 5 5) (.ap 1 3) (.ap 3 1)) (.ap 4 4) (.ap 2 1)) (.ap 1 0))) (.ap 0 10) (.ap 3 7)) (.ap 3 2)) (.ap 0 2))) (.ap 20 0) (.ap 16 1))) (.b3 15 (.ap 13 1) (.b3 9 (.ap 9 7) (.ap 9 2) (.b3 2 (.b3 6 (.ap 2 3) (.ap 6 7) (.b3 3 (.ap 3 6) (.b3 8 (.b3 5 (.ap 2 2) (.b3 1 (.ap 1 11) (.ap 1 1) (.b3 4 (.b3 0 (.ap 0 3) (.b3 11 (.b3 20 (.ap 2 8) (.b3 23 (.ap 11 5) (.ap 5 8) (.ap 9 6)) (.ap 16 1)) (.ap 0 10) (.ap 1 9)) (.ap 0 8)) (.ap 3 0) (.ap 1 2))) (.ap 5 1)) (.ap 8 6) (.ap 7 0)) (.ap 3 2))) (.ap 2 9) (.ap 2 6))) (.ap 15 2))) (.ap 12 4) (.ap 17 0)))
private def cSub70 : Cert := (.b3 22 cSub68 cSub69 (.ap 16 2))
private def cSub71 : Cert := (.b3 19 (.ap 13 5) cSub62 cSub70)
private def cSub72 : Cert := (.b3 8 (.ap 3 4) (.b3 11 (.b3 9 (.ap 9 1) (.b3 15 (.ap 11 1) (.ap 9 2) (.b3 17 (.ap 3 6) (.ap 9 7) (.ap 15 0))) (.b3 2 (.b3 4 (.ap 2 0) (.ap 4 3) (.b3 1 (.ap 1 0) (.b3 15 (.ap 11 1) (.ap 1 6) (.b3 17 (.ap 3 6) (.b3 20 (.ap 2 8) (.ap 8 5) (.b3 18 (.ap 2 7) (.b3 6 (.ap 2 3) (.ap 6 5) (.b3 19 (.ap 3 7) (.ap 17 0) (.b3 21 (.b3 5 (.ap 5 7) (.b3 22 (.b3 23 (.ap 3 9) (.ap 1 10) (.ap 7 7)) (.ap 12 4) (.ap 16 2)) (.ap 5 1)) (.ap 17 3) (.ap 9 5)))) (.ap 16 1))) (.ap 15 0))) (.ap 1 2))) (.ap 2 5) (.ap 2 6))) (.ap 8 2) (.b3 20 (.b3 6 (.ap 6 6) (.b3 0 (.ap 0 9) (.ap 0 5) (.b3 9 (.b3 15 (.ap 3 5) (.b3 5 (.ap 5 3) (.ap 5 9) (.b3 17 (.ap 3 6) (.b3 21 (.b3 19 (.ap 19 0) (.ap 15 1) (.b3 22 (.ap 20 0) (.ap 6 7) (.ap 0 10))) (.ap 17 3) (.ap 11 4)) (.ap 5 5))) (.ap 7 3)) (.ap 6 2) (.ap 7 1))) (.ap 6 4)) (.ap 8 5) (.b3 2 (.b3 4 (.ap 2 0) (.ap 4 3) (.b3 1 (.ap 1 0) (.b3 6 (.ap 2 3) (.b3 9 (.b3 15 (.ap 3 5) (.ap 1 6) (.ap 7 3)) (.ap 6 2) (.ap 7 1)) (.ap 6 4)) (.ap 1 2))) (.ap 2 5) (.ap 2 8)))) (.b3 9 (.b3 6 (.ap 3 2) (.b3 0 (.b3 18 (.ap 0 8) (.ap 6 5) (.b3 17 (.ap 3 6) (.b3 11 (.ap 9 1) (.ap 11 2) (.b3 5 (.ap 0 4) (.b3 4 (.b3 15 (.ap 3 5) (.ap 5 9) (.ap 7 3)) (.ap 4 0) (.ap 4 6)) (.ap 5 2))) (.ap 16 0))) (.ap 0 5) (.ap 0 7)) (.ap 6 0)) (.b3 6 (.b3 0 (.ap 0 2) (.b3 17 (.ap 3 6) (.ap 9 7) (.b3 15 (.b3 18 (.b3 24 (.ap 6 8) (.ap 0 11) (.ap 8 7)) (.ap 0 8) (.ap 16 0)) (.ap 9 2) (.ap 15 0))) (.ap 0 7)) (.ap 6 2) (.ap 6 0)) (.ap 7 0)))
private def cSub73 : Cert := (.b3 5 (.b3 9 (.ap 5 3) (.b3 15 (.ap 5 4) (.ap 9 2) (.b3 17 (.b3 11 (.ap 5 5) (.b3 0 (.ap 0 4) (.b3 24 (.ap 10 6) (.ap 0 11) (.b3 6 (.b3 4 (.ap 4 0) (.ap 4 4) (.b3 2 (.ap 2 3) (.b3 1 (.b3 8 (.ap 6 1) (.ap 2 5) (.ap 8 7)) (.ap 0 0) (.ap 1 2)) (.ap 2 0))) (.ap 0 5) (.ap 6 8))) (.b3 6 (.b3 4 (.ap 4 0) (.ap 4 4) (.b3 2 (.ap 2 3) (.b3 8 (.ap 6 1) (.ap 2 5) (.ap 0 7)) (.ap 0 1))) (.ap 6 2) (.ap 0 2))) (.ap 7 3)) (.ap 9 7) (.ap 15 0))) (.b3 15 (.ap 5 4) (.b3 6 (.b3 2 (.ap 2 3) (.b3 8 (.ap 6 1) (.ap 2 5) (.ap 7 0)) (.ap 2 6)) (.b3 0 (.ap 0 4) (.ap 0 5) (.b3 18 (.b3 2 (.ap 2 7) (.b3 8 (.ap 8 4) (.ap 2 5) (.ap 0 7)) (.ap 2 6)) (.ap 6 5) (.ap 0 8))) (.ap 3 2)) (.ap 3 5))) (.b3 15 (.b3 11 (.ap 11 1) (.b3 17 (.ap 13 1) (.ap 5 5) (.b3 18 (.b3 8 (.ap 8 4) (.ap 8 2) (.b3 23 (.ap 13 4) (.ap 5 8) (.b3 20 (.ap 10 4) (.b3 2 (.ap 2 7) (.ap 2 8) (.b3 4 (.b3 26 (.ap 4 10) (.ap 14 5) (.ap 8 8)) (.ap 4 7) (.ap 2 0))) (.ap 17 2)))) (.ap 11 6) (.ap 16 0))) (.ap 3 3)) (.ap 5 9) (.b3 23 (.b3 9 (.b3 11 (.ap 9 1) (.b3 8 (.ap 8 0) (.ap 8 2) (.b3 17 (.ap 9 3) (.ap 5 5) (.ap 15 0))) (.ap 7 3)) (.b3 17 (.b3 11 (.ap 11 5) (.b3 18 (.ap 13 4) (.ap 11 6) (.b3 20 (.ap 17 2) (.b3 21 (.ap 13 3) (.b3 6 (.b3 2 (.ap 2 3) (.ap 2 8) (.b3 1 (.b3 4 (.b3 8 (.ap 6 1) (.ap 8 5) (.b3 19 (.ap 1 8) (.ap 5 6) (.b3 22 (.ap 4 8) (.ap 20 0) (.ap 8 6)))) (.ap 4 7) (.ap 2 0)) (.ap 1 9) (.ap 1 0))) (.ap 6 2) (.b3 8 (.b3 24 (.ap 10 6) (.b3 0 (.b3 4 (.ap 0 3) (.ap 4 9) (.b3 1 (.b3 2 (.ap 0 0) (.ap 2 8) (.ap 2 1)) (.ap 1 9) (.ap 1 2))) (.ap 0 11) (.ap 0 2)) (.ap 6 8)) (.ap 8 5) (.ap 6 0))) (.ap 15 2)) (.ap 16 1))) (.ap 7 3)) (.ap 9 7) (.ap 15 0)) (.ap 3 5)) (.ap 5 8) (.ap 7 7))) (.ap 3 1))
private def cSub74 : Cert := (.b3 3 cSub72 (.ap 3 10) cSub73)
private def cSub75 : Cert := (.b3 25 cSub71 cSub74 (.ap 7 8))
private def cSub76 : Cert := (.b3 7 (.ap 7 2) cSub61 cSub75)
private def cSub77 : Cert := (.b3 16 (.ap 10 2) (.ap 12 1) cSub76)
private def cSub78 : Cert := (.b3 9 (.b3 5 (.ap 5 3) (.ap 5 6) (.b3 11 (.ap 9 1) (.b3 15 (.b3 3 (.ap 3 5) (.ap 3 7) (.b3 17 (.ap 9 3) (.ap 11 2) (.ap 3 6))) (.ap 11 3) (.ap 5 4)) (.b3 17 (.ap 9 3) (.b3 15 (.b3 21 (.ap 9 5) (.ap 17 1) (.b3 20 (.b3 18 (.ap 16 1) (.ap 17 0) (.b3 2 (.ap 2 6) (.b3 8 (.b3 0 (.ap 0 7) (.b3 1 (.ap 1 6) (.ap 0 0) (.ap 1 9)) (.ap 0 4)) (.ap 2 5) (.ap 5 2)) (.ap 2 7))) (.ap 14 2) (.b3 2 (.ap 2 6) (.b3 8 (.b3 0 (.ap 0 7) (.b3 1 (.ap 1 6) (.ap 0 0) (.ap 1 9)) (.ap 0 9)) (.ap 2 5) (.ap 5 2)) (.ap 2 8)))) (.ap 15 1) (.ap 5 4)) (.ap 5 5)))) (.ap 9 4) (.b3 8 (.b3 24 (.ap 8 7) (.ap 14 4) (.b3 11 (.b3 5 (.ap 5 2) (.ap 5 6) (.b3 0 (.ap 0 7) (.b3 6 (.ap 6 4) (.ap 0 5) (.b3 3 (.ap 3 4) (.b3 7 (.b3 1 (.ap 1 5) (.b3 2 (.b3 15 (.ap 7 3) (.b3 17 (.b3 18 (.ap 8 4) (.ap 12 2) (.b3 21 (.ap 11 4) (.ap 3 8) (.ap 18 2))) (.ap 15 1) (.ap 10 6)) (.ap 6 8)) (.ap 1 0) (.ap 2 3)) (.ap 1 3)) (.ap 0 6) (.ap 5 1)) (.ap 3 2))) (.ap 0 4))) (.b3 3 (.ap 3 4) (.ap 3 7) (.b3 15 (.b3 17 (.ap 13 1) (.ap 11 2) (.ap 10 6)) (.ap 11 3) (.ap 3 5))) (.ap 9 0))) (.b3 11 (.b3 2 (.b3 20 (.ap 2 8) (.ap 8 5) (.b3 15 (.ap 11 1) (.b3 24 (.ap 2 10) (.ap 14 4) (.b3 17 (.b3 5 (.ap 5 5) (.ap 5 6) (.b3 1 (.b3 0 (.ap 0 0) (.b3 6 (.ap 6 4) (.ap 0 5) (.b3 3 (.ap 1 0) (.b3 4 (.b3 7 (.ap 1 5) (.ap 0 6) (.ap 5 1)) (.ap 4 3) (.ap 4 0)) (.ap 3 2))) (.ap 0 9)) (.ap 1 6) (.ap 1 3))) (.ap 15 1) (.ap 10 6))) (.ap 10 4))) (.ap 2 5) (.b3 6 (.ap 6 4) (.b3 18 (.b3 4 (.ap 4 6) (.ap 4 3) (.b3 0 (.b3 7 (.b3 3 (.ap 3 3) (.b3 20 (.ap 16 1) (.ap 8 5) (.b3 15 (.ap 7 3) (.b3 1 (.ap 1 5) (.ap 1 6) (.b3 5 (.b3 17 (.ap 5 5) (.ap 15 1) (.ap 1 7)) (.ap 5 6) (.ap 1 3))) (.ap 10 4))) (.ap 2 0)) (.ap 6 0) (.ap 4 2)) (.ap 0 5) (.ap 0 1))) (.ap 6 5) (.ap 2 7)) (.ap 2 3))) (.ap 8 2) (.ap 9 0)) (.ap 8 0)))
private def cSub79 : Cert := (.b3 17 (.b3 21 (.ap 13 3) (.ap 7 6) (.b3 9 (.ap 1 7) (.b3 15 (.ap 13 1) (.ap 9 2) (.b3 5 (.b3 11 (.ap 5 5) (.ap 7 1) (.ap 11 3)) (.ap 5 1) (.ap 5 4))) (.b3 15 (.ap 13 1) (.b3 11 (.b3 18 (.ap 16 0) (.ap 12 2) (.b3 0 (.b3 2 (.ap 0 0) (.ap 2 4) (.ap 2 7)) (.ap 0 6) (.ap 0 8))) (.ap 7 3) (.ap 9 0)) (.ap 9 5)))) (.ap 7 4) (.b3 21 (.b3 15 (.b3 18 (.ap 15 2) (.b3 24 (.b3 2 (.ap 2 10) (.ap 2 4) (.b3 6 (.ap 6 8) (.ap 6 5) (.ap 2 3))) (.ap 12 5) (.ap 10 6)) (.ap 17 0)) (.b3 11 (.ap 1 9) (.ap 7 3) (.b3 5 (.ap 5 7) (.b3 3 (.b3 2 (.ap 1 0) (.ap 2 4) (.b3 6 (.b3 0 (.ap 0 2) (.ap 0 6) (.b3 9 (.ap 3 2) (.ap 9 2) (.ap 9 0))) (.ap 5 0) (.ap 2 3))) (.ap 3 1) (.ap 3 7)) (.ap 5 5))) (.ap 15 1)) (.ap 7 6) (.ap 17 1)))
private def cSub80 : Cert := (.b3 17 (.b3 18 (.ap 16 0) (.ap 14 3) (.b3 2 (.b3 6 (.ap 2 1) (.ap 6 7) (.b3 0 (.ap 0 1) (.b3 24 (.ap 2 10) (.ap 0 11) (.b3 15 (.ap 13 1) (.b3 8 (.b3 5 (.ap 2 2) (.b3 9 (.ap 1 7) (.ap 9 2) (.b3 3 (.ap 3 4) (.b3 11 (.b3 20 (.ap 2 8) (.b3 21 (.ap 1 9) (.ap 3 8) (.ap 18 2)) (.ap 18 0)) (.ap 0 10) (.ap 7 1)) (.ap 3 2))) (.ap 5 0)) (.ap 8 6) (.ap 6 1)) (.ap 6 8))) (.b3 3 (.ap 2 0) (.b3 9 (.ap 1 7) (.b3 15 (.ap 13 1) (.ap 3 5) (.b3 21 (.ap 13 3) (.ap 3 8) (.ap 15 2))) (.ap 0 8)) (.ap 0 2)))) (.ap 2 9) (.ap 2 7))) (.ap 12 4) (.b3 18 (.b3 23 (.ap 13 4) (.b3 21 (.b3 5 (.ap 5 7) (.ap 5 8) (.b3 6 (.b3 2 (.ap 2 1) (.ap 2 9) (.b3 8 (.ap 8 4) (.b3 11 (.ap 1 9) (.ap 8 2) (.ap 5 5)) (.ap 2 2))) (.ap 6 7) (.ap 5 0))) (.ap 21 0) (.ap 17 1)) (.b3 11 (.ap 4 6) (.b3 8 (.ap 8 4) (.ap 8 2) (.b3 6 (.b3 2 (.ap 2 1) (.ap 2 9) (.b3 5 (.ap 4 0) (.b3 20 (.ap 6 6) (.b3 21 (.b3 15 (.ap 15 2) (.b3 9 (.b3 0 (.ap 0 8) (.ap 0 10) (.b3 3 (.ap 3 2) (.b3 24 (.ap 18 2) (.ap 20 1) (.ap 10 6)) (.ap 3 6))) (.ap 9 2) (.ap 8 0)) (.ap 7 7)) (.ap 20 0) (.ap 19 1)) (.ap 17 2)) (.ap 2 2))) (.ap 6 7) (.ap 6 1))) (.ap 11 5))) (.ap 14 3) (.ap 17 0)))
private def cSub81 : Cert := (.b3 25 (.ap 1 11) (.b3 3 (.b3 5 (.ap 1 1) (.b3 23 (.ap 3 9) (.ap 5 8) (.b3 15 (.b3 11 (.ap 11 1) (.b3 8 (.ap 1 6) (.ap 8 2) (.b3 9 (.ap 3 5) (.b3 6 (.b3 17 (.ap 13 1) (.ap 9 7) (.b3 18 (.b3 20 (.ap 6 6) (.b3 2 (.ap 2 1) (.ap 2 8) (.b3 21 (.ap 15 2) (.b3 24 (.ap 6 8) (.b3 0 (.ap 0 2) (.ap 0 11) (.b3 26 (.ap 4 10) (.ap 14 5) (.ap 8 8))) (.ap 10 6)) (.ap 19 1))) (.ap 17 2)) (.ap 11 6) (.ap 17 0))) (.ap 6 2) (.ap 6 1)) (.ap 8 0))) (.b3 9 (.ap 3 5) (.b3 17 (.ap 13 1) (.ap 9 7) (.ap 11 5)) (.ap 7 1))) (.ap 5 9) (.ap 7 7))) (.b3 9 (.b3 6 (.ap 3 2) (.b3 0 (.b3 15 (.ap 3 5) (.b3 18 (.ap 0 8) (.ap 6 5) (.b3 2 (.ap 2 6) (.b3 8 (.ap 0 7) (.ap 2 5) (.b3 11 (.ap 9 1) (.b3 17 (.ap 1 7) (.ap 11 2) (.ap 17 0)) (.ap 5 2))) (.ap 2 7))) (.ap 5 4)) (.ap 0 5) (.ap 0 4)) (.ap 5 0)) (.b3 6 (.b3 0 (.ap 0 2) (.b3 15 (.b3 17 (.ap 13 1) (.ap 9 7) (.b3 11 (.ap 6 4) (.b3 8 (.ap 1 6) (.ap 8 2) (.b3 2 (.ap 2 1) (.b3 18 (.b3 20 (.ap 6 6) (.ap 2 8) (.b3 21 (.ap 15 2) (.b3 23 (.ap 3 9) (.ap 21 1) (.ap 17 2)) (.ap 17 1))) (.ap 0 8) (.ap 17 0)) (.ap 2 2))) (.ap 5 5))) (.ap 9 2) (.ap 5 4)) (.ap 0 4)) (.ap 6 2) (.ap 5 0)) (.ap 5 1))) (.ap 3 10) (.b3 11 (.b3 17 (.b3 5 (.ap 5 5) (.b3 15 (.ap 13 1) (.ap 5 9) (.b3 9 (.ap 1 7) (.b3 6 (.ap 6 4) (.ap 6 2) (.b3 23 (.ap 11 5) (.ap 5 8) (.ap 7 7))) (.ap 3 5))) (.ap 3 1)) (.b3 9 (.ap 9 1) (.ap 9 7) (.b3 6 (.ap 6 4) (.b3 15 (.ap 11 1) (.b3 5 (.b3 8 (.ap 5 2) (.b3 18 (.ap 4 6) (.ap 6 5) (.b3 0 (.b3 2 (.ap 0 1) (.ap 2 5) (.ap 2 7)) (.ap 0 5) (.ap 0 8))) (.ap 8 0)) (.ap 5 9) (.ap 5 1)) (.ap 3 5)) (.ap 3 2))) (.ap 3 6)) (.b3 17 (.b3 18 (.ap 16 0) (.ap 11 6) (.b3 26 (.b3 8 (.ap 8 8) (.ap 8 2) (.b3 6 (.ap 6 9) (.b3 0 (.ap 0 12) (.ap 0 5) (.b3 9 (.ap 1 7) (.ap 6 2) (.ap 0 8))) (.ap 6 1))) (.b3 2 (.b3 20 (.b3 24 (.ap 2 10) (.ap 24 0) (.b3 21 (.ap 13 3) (.b3 23 (.ap 17 2) (.ap 21 1) (.ap 22 0)) (.ap 18 2))) (.ap 14 5) (.ap 18 1)) (.ap 2 11) (.ap 2 7)) (.ap 10 7))) (.ap 11 2) (.ap 3 6)) (.ap 3 7))) (.ap 19 2))
private def cSub82 : Cert := (.b3 22 (.ap 4 8) cSub80 cSub81)
private def cSub83 : Cert := (.b3 8 (.b3 24 (.ap 8 7) (.ap 4 9) (.b3 15 (.ap 1 6) (.b3 18 (.ap 8 4) (.ap 12 2) (.b3 20 (.b3 26 (.b3 17 (.ap 8 8) (.b3 21 (.ap 16 4) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 11 (.b3 2 (.ap 2 8) (.b3 0 (.ap 0 12) (.ap 0 1) (.b3 5 (.ap 5 2) (.b3 6 (.ap 6 9) (.ap 2 1) (.ap 0 2)) (.ap 0 4))) (.ap 2 7)) (.ap 11 2) (.ap 3 7))) (.ap 18 2)) (.ap 10 6)) (.ap 4 10) (.ap 10 7)) (.ap 4 7) (.ap 18 0))) (.b3 20 (.b3 6 (.ap 6 6) (.b3 0 (.ap 0 7) (.ap 0 5) (.b3 5 (.b3 2 (.ap 2 2) (.ap 2 1) (.b3 9 (.ap 5 3) (.ap 4 4) (.b3 3 (.ap 3 4) (.b3 11 (.ap 5 2) (.b3 17 (.b3 18 (.ap 8 4) (.ap 4 6) (.ap 0 8)) (.ap 11 2) (.ap 10 6)) (.ap 11 3)) (.ap 3 5)))) (.ap 4 0) (.ap 5 4))) (.ap 6 8)) (.ap 4 7) (.ap 10 4)))) (.ap 4 3) (.b3 9 (.b3 11 (.ap 9 1) (.b3 17 (.ap 1 7) (.ap 11 2) (.b3 18 (.b3 20 (.ap 16 1) (.ap 4 7) (.b3 0 (.ap 0 8) (.b3 2 (.ap 2 6) (.ap 0 1) (.b3 5 (.ap 5 3) (.b3 3 (.b3 6 (.ap 3 2) (.ap 0 5) (.ap 2 3)) (.ap 3 0) (.ap 3 6)) (.ap 2 2))) (.ap 0 9))) (.ap 4 6) (.ap 17 0))) (.b3 5 (.ap 5 3) (.b3 3 (.b3 6 (.ap 3 2) (.ap 4 0) (.ap 6 1)) (.ap 3 0) (.ap 3 7)) (.ap 5 2))) (.ap 4 4) (.ap 8 0)))
private def cSub84 : Cert := (.b3 4 cSub82 cSub83 (.ap 4 2))
private def cSub85 : Cert := (.b3 7 (.ap 1 5) cSub79 cSub84)
private def cSub86 : Cert := (.b3 18 (.ap 13 4) (.b3 15 (.b3 17 (.ap 13 1) (.b3 7 (.ap 7 7) (.ap 7 4) (.b3 9 (.ap 9 6) (.ap 1 7) (.b3 11 (.ap 11 1) (.ap 11 2) (.ap 7 1)))) (.b3 3 (.ap 3 9) (.b3 21 (.b3 5 (.ap 5 7) (.ap 1 1) (.b3 11 (.ap 11 4) (.b3 7 (.ap 7 7) (.ap 3 3) (.b3 4 (.b3 6 (.b3 2 (.ap 2 1) (.ap 1 0) (.b3 8 (.ap 4 1) (.ap 8 2) (.ap 2 2))) (.ap 6 5) (.ap 5 0)) (.ap 4 6) (.ap 4 2))) (.ap 5 5))) (.ap 3 8) (.ap 17 1)) (.ap 3 6))) (.ap 12 2) (.b3 6 (.b3 11 (.ap 6 4) (.b3 17 (.b3 20 (.ap 6 6) (.b3 21 (.ap 13 3) (.ap 1 9) (.b3 9 (.ap 9 6) (.b3 5 (.b3 4 (.ap 4 0) (.ap 4 7) (.b3 7 (.ap 5 0) (.ap 7 1) (.ap 4 2))) (.ap 1 3) (.ap 5 4)) (.ap 9 5))) (.ap 10 4)) (.ap 11 2) (.ap 15 1)) (.ap 11 3)) (.ap 6 5) (.b3 24 (.b3 2 (.ap 2 10) (.b3 3 (.ap 3 9) (.ap 1 0) (.b3 0 (.b3 8 (.ap 8 7) (.ap 2 5) (.ap 6 1)) (.ap 0 0) (.ap 0 2))) (.ap 2 3)) (.ap 12 5) (.ap 6 8)))) (.b3 17 (.b3 20 (.ap 17 2) (.b3 26 (.b3 8 (.ap 8 8) (.ap 8 5) (.b3 6 (.ap 6 9) (.b3 0 (.ap 0 12) (.ap 0 5) (.b3 4 (.b3 9 (.ap 9 6) (.ap 6 2) (.ap 0 8)) (.ap 4 7) (.ap 0 3))) (.ap 6 1))) (.ap 14 5) (.ap 10 7)) (.ap 18 0)) (.b3 9 (.ap 9 6) (.ap 1 7) (.b3 11 (.b3 20 (.b3 2 (.ap 2 8) (.b3 0 (.b3 3 (.ap 3 9) (.ap 1 0) (.b3 6 (.ap 6 6) (.b3 8 (.ap 0 7) (.ap 2 5) (.ap 8 0)) (.ap 3 2))) (.ap 0 0) (.ap 0 8)) (.ap 2 7)) (.ap 14 2) (.ap 18 0)) (.ap 11 2) (.ap 9 0))) (.ap 17 0)))
private def cSub87 : Cert := (.b3 11 (.ap 11 4) (.b3 17 (.ap 13 3) (.ap 11 2) (.b3 8 (.b3 3 (.ap 3 4) (.b3 5 (.ap 5 7) (.ap 1 1) (.b3 0 (.ap 0 7) (.b3 18 (.ap 8 4) (.b3 15 (.b3 9 (.ap 9 5) (.ap 0 8) (.b3 7 (.b3 6 (.ap 6 0) (.ap 6 5) (.b3 2 (.b3 4 (.b3 22 (.ap 4 8) (.ap 0 10) (.b3 24 (.ap 2 10) (.ap 0 11) (.ap 10 6))) (.ap 4 6) (.ap 4 0)) (.ap 1 0) (.ap 2 3))) (.ap 0 6) (.ap 5 1))) (.ap 12 2) (.ap 5 4)) (.ap 17 0)) (.ap 0 4))) (.ap 3 6)) (.ap 8 2) (.b3 6 (.b3 20 (.ap 6 6) (.b3 26 (.ap 6 9) (.ap 14 5) (.ap 8 8)) (.ap 17 2)) (.ap 1 4) (.ap 6 1)))) (.b3 17 (.ap 13 3) (.b3 9 (.b3 15 (.ap 9 5) (.b3 26 (.ap 16 4) (.b3 2 (.ap 2 6) (.ap 2 11) (.b3 18 (.b3 8 (.ap 8 4) (.ap 8 8) (.b3 5 (.ap 5 7) (.b3 3 (.b3 6 (.ap 3 2) (.b3 0 (.ap 0 8) (.ap 0 5) (.b3 4 (.b3 20 (.ap 16 1) (.ap 14 5) (.ap 0 9)) (.ap 4 10) (.ap 0 3))) (.ap 2 3)) (.ap 1 1) (.ap 3 7)) (.ap 5 2))) (.ap 12 2) (.ap 2 7))) (.b3 18 (.b3 8 (.ap 8 4) (.ap 1 6) (.b3 5 (.ap 5 7) (.b3 3 (.b3 6 (.ap 3 2) (.b3 0 (.ap 0 8) (.ap 0 5) (.b3 4 (.b3 20 (.ap 16 1) (.ap 14 2) (.ap 0 9)) (.ap 4 0) (.ap 0 3))) (.ap 6 1)) (.ap 1 1) (.ap 3 7)) (.ap 5 2))) (.ap 12 2) (.ap 10 7))) (.ap 15 3)) (.ap 1 7) (.ap 9 0)) (.ap 11 5)))
private def cSub88 : Cert := (.b3 11 (.b3 15 (.ap 11 1) (.b3 9 (.ap 9 1) (.ap 9 5) (.b3 8 (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 6 (.ap 6 4) (.b3 0 (.ap 0 7) (.ap 0 5) (.b3 5 (.ap 5 2) (.b3 18 (.ap 8 4) (.ap 6 5) (.ap 0 8)) (.ap 0 4))) (.ap 3 2))) (.ap 1 6) (.ap 8 0))) (.ap 15 3)) (.ap 1 9) (.b3 3 (.b3 9 (.b3 15 (.ap 3 5) (.b3 8 (.ap 3 4) (.ap 1 6) (.b3 5 (.ap 5 3) (.b3 6 (.ap 3 2) (.b3 17 (.ap 9 3) (.b3 24 (.b3 20 (.ap 16 3) (.ap 14 2) (.b3 0 (.b3 2 (.ap 2 10) (.b3 18 (.ap 0 8) (.ap 6 5) (.ap 18 0)) (.ap 2 8)) (.ap 0 5) (.ap 0 9))) (.ap 6 8) (.b3 22 (.b3 4 (.ap 4 8) (.ap 4 0) (.b3 0 (.b3 7 (.b3 18 (.ap 0 8) (.ap 6 5) (.ap 4 6)) (.ap 7 6) (.ap 4 2)) (.ap 0 5) (.ap 0 3))) (.ap 6 7) (.ap 22 0))) (.ap 11 5)) (.ap 6 1)) (.ap 5 2))) (.ap 15 3)) (.b3 15 (.b3 17 (.ap 13 1) (.ap 1 7) (.ap 11 5)) (.ap 9 5) (.ap 15 3)) (.ap 9 0)) (.ap 3 8) (.ap 3 7)))
private def cSub89 : Cert := (.b3 21 cSub87 cSub88 (.ap 19 1))
private def cSub90 : Cert := (.b3 23 cSub86 (.ap 1 10) cSub89)
private def cSub91 : Cert := (.b3 1 cSub85 cSub90 (.ap 1 8))
private def cSub92 : Cert := (.b3 19 (.ap 13 2) cSub78 cSub91)
private def cSub93 : Cert := (.b3 22 (.ap 4 8) (.b3 2 (.b3 6 (.ap 2 1) (.ap 6 7) (.b3 11 (.b3 18 (.ap 4 6) (.ap 14 3) (.b3 17 (.b3 20 (.ap 2 8) (.b3 8 (.b3 21 (.ap 13 3) (.ap 20 0) (.b3 15 (.ap 13 1) (.b3 9 (.ap 9 3) (.ap 9 2) (.b3 0 (.ap 0 3) (.b3 3 (.ap 3 4) (.b3 23 (.ap 11 5) (.b3 5 (.ap 5 5) (.ap 5 8) (.b3 1 (.b3 7 (.ap 1 5) (.ap 7 7) (.ap 5 1)) (.ap 1 10) (.ap 1 3))) (.ap 9 6)) (.ap 3 2)) (.ap 0 8))) (.ap 15 2))) (.ap 8 5) (.ap 6 1)) (.ap 16 1)) (.ap 12 4) (.ap 16 0))) (.b3 0 (.ap 0 1) (.ap 0 10) (.b3 3 (.ap 2 0) (.b3 8 (.b3 5 (.ap 2 2) (.b3 18 (.ap 8 4) (.ap 14 3) (.b3 17 (.b3 9 (.ap 9 3) (.b3 15 (.ap 13 1) (.ap 3 5) (.b3 21 (.ap 13 3) (.ap 3 8) (.ap 15 2))) (.ap 0 8)) (.ap 5 5) (.ap 16 0))) (.ap 0 4)) (.ap 8 2) (.ap 0 7)) (.ap 0 2))) (.ap 6 4))) (.ap 2 9) (.b3 6 (.b3 18 (.b3 20 (.ap 6 6) (.b3 8 (.ap 8 4) (.ap 8 5) (.b3 5 (.ap 4 0) (.b3 23 (.ap 13 4) (.ap 5 8) (.b3 24 (.b3 21 (.ap 18 2) (.ap 20 0) (.b3 11 (.ap 4 6) (.b3 0 (.b3 9 (.ap 0 8) (.b3 15 (.ap 6 8) (.ap 9 2) (.b3 1 (.b3 7 (.ap 1 5) (.ap 7 1) (.ap 7 7)) (.ap 1 3) (.ap 1 6))) (.ap 9 6)) (.ap 0 10) (.ap 0 7)) (.ap 11 4))) (.ap 20 1) (.ap 8 7))) (.ap 2 2))) (.b3 11 (.ap 4 6) (.b3 0 (.b3 8 (.ap 8 4) (.ap 8 2) (.b3 5 (.ap 4 0) (.b3 9 (.ap 0 8) (.b3 15 (.b3 17 (.ap 13 1) (.ap 5 5) (.b3 3 (.ap 0 2) (.b3 21 (.ap 15 2) (.ap 3 8) (.b3 19 (.b3 7 (.ap 7 5) (.ap 3 3) (.b3 23 (.ap 13 4) (.ap 5 8) (.ap 17 2))) (.ap 3 7) (.ap 17 1))) (.ap 3 6))) (.ap 9 2) (.ap 10 4)) (.ap 2 6)) (.ap 2 2))) (.ap 0 10) (.ap 0 9)) (.ap 2 8))) (.ap 14 3) (.ap 2 7)) (.ap 6 7) (.ap 2 3))) (.ap 10 5))
private def cSub94 : Cert := (.b3 9 (.b3 17 (.ap 9 3) (.b3 11 (.ap 9 1) (.ap 11 2) (.b3 22 (.b3 24 (.b3 20 (.ap 20 1) (.ap 4 7) (.b3 2 (.ap 2 10) (.b3 0 (.b3 6 (.b3 3 (.ap 3 2) (.ap 2 0) (.b3 7 (.b3 8 (.ap 7 0) (.ap 2 5) (.b3 5 (.ap 5 3) (.b3 15 (.ap 6 8) (.b3 18 (.ap 0 8) (.ap 12 2) (.ap 16 1)) (.ap 10 4)) (.ap 5 2))) (.ap 7 4) (.ap 3 3))) (.ap 2 1) (.ap 6 4)) (.ap 0 1) (.ap 0 9)) (.ap 2 8))) (.ap 4 9) (.b3 8 (.b3 7 (.ap 7 0) (.ap 7 4) (.b3 3 (.ap 3 4) (.b3 5 (.ap 5 3) (.ap 3 0) (.b3 15 (.ap 8 6) (.b3 18 (.ap 8 4) (.ap 12 2) (.b3 2 (.b3 20 (.b3 6 (.ap 6 6) (.b3 0 (.b3 21 (.ap 20 0) (.ap 3 8) (.ap 11 4)) (.ap 0 5) (.ap 0 4)) (.ap 6 4)) (.ap 4 7) (.ap 16 3)) (.ap 2 0) (.ap 2 7))) (.ap 5 4))) (.ap 3 3))) (.ap 4 3) (.ap 8 7))) (.ap 12 4) (.ap 10 5))) (.b3 24 (.b3 5 (.ap 5 3) (.b3 3 (.b3 6 (.ap 3 2) (.ap 4 0) (.b3 2 (.ap 2 10) (.b3 8 (.ap 3 4) (.ap 2 5) (.ap 6 1)) (.ap 2 3))) (.ap 3 0) (.ap 3 6)) (.b3 11 (.ap 9 1) (.b3 18 (.b3 0 (.ap 0 8) (.b3 2 (.ap 2 10) (.ap 0 1) (.b3 6 (.b3 3 (.ap 3 2) (.b3 8 (.ap 8 4) (.ap 4 3) (.ap 2 2)) (.ap 3 6)) (.ap 0 5) (.ap 2 3))) (.ap 0 4)) (.ap 4 6) (.ap 16 0)) (.ap 5 5))) (.ap 4 9) (.ap 10 6))) (.ap 4 4) (.b3 8 (.b3 2 (.b3 24 (.ap 2 10) (.ap 4 9) (.b3 20 (.b3 11 (.ap 2 8) (.b3 17 (.b3 18 (.ap 8 4) (.ap 4 6) (.b3 21 (.ap 13 3) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 6 (.ap 6 6) (.b3 0 (.b3 1 (.ap 0 0) (.ap 1 9) (.b3 5 (.ap 2 2) (.ap 4 0) (.ap 1 3))) (.ap 0 5) (.ap 0 8)) (.ap 3 2))) (.ap 18 2))) (.ap 11 2) (.ap 10 6)) (.ap 9 0)) (.ap 4 7) (.ap 16 3))) (.b3 3 (.ap 3 4) (.ap 2 0) (.b3 6 (.b3 7 (.ap 6 0) (.ap 2 4) (.b3 20 (.ap 6 6) (.ap 4 7) (.b3 0 (.b3 18 (.ap 8 4) (.b3 11 (.b3 5 (.ap 5 2) (.b3 15 (.ap 11 1) (.ap 12 2) (.ap 3 5)) (.ap 5 1)) (.ap 4 6) (.ap 3 3)) (.ap 16 1)) (.ap 0 1) (.ap 0 9)))) (.ap 2 1) (.ap 3 2))) (.ap 2 6)) (.ap 4 3) (.ap 8 0)))
private def cSub95 : Cert := (.b3 4 cSub93 cSub94 (.ap 4 5))
private def cSub96 : Cert := (.b3 16 cSub92 (.ap 12 1) cSub95)
private def cSub97 : Cert := (.b3 6 (.b3 24 (.b3 15 (.ap 6 8) (.ap 12 2) (.b3 16 (.ap 8 7) (.b3 20 (.ap 6 6) (.ap 12 3) (.b3 10 (.ap 6 1) (.b3 2 (.ap 2 10) (.ap 2 7) (.b3 4 (.ap 4 1) (.ap 4 5) (.b3 3 (.ap 3 4) (.b3 11 (.b3 9 (.ap 9 1) (.b3 0 (.b3 17 (.b3 21 (.ap 13 3) (.ap 3 8) (.b3 7 (.ap 6 0) (.b3 5 (.ap 5 5) (.ap 5 1) (.b3 22 (.ap 0 10) (.ap 10 5) (.ap 20 0))) (.ap 7 6))) (.ap 3 6) (.ap 14 2)) (.ap 0 8) (.ap 0 1)) (.ap 4 4)) (.ap 10 0) (.ap 2 8)) (.ap 2 0)))) (.ap 10 4))) (.ap 14 0))) (.ap 12 5) (.b3 4 (.ap 4 1) (.b3 20 (.ap 6 6) (.ap 4 7) (.b3 16 (.b3 11 (.ap 6 4) (.ap 4 6) (.b3 19 (.ap 13 2) (.b3 17 (.b3 15 (.ap 13 1) (.ap 12 2) (.b3 7 (.ap 6 0) (.b3 2 (.b3 5 (.ap 2 2) (.ap 5 6) (.b3 10 (.ap 2 3) (.ap 4 2) (.ap 10 4))) (.ap 2 4) (.ap 2 8)) (.ap 7 3))) (.ap 17 0) (.ap 14 2)) (.ap 14 4))) (.b3 10 (.ap 6 1) (.ap 4 5) (.b3 15 (.b3 11 (.ap 11 1) (.ap 4 6) (.b3 17 (.ap 13 1) (.ap 16 0) (.ap 10 6))) (.ap 12 2) (.ap 10 4))) (.ap 16 3))) (.ap 4 9))) (.ap 6 5) (.b3 15 (.b3 22 (.ap 8 6) (.b3 17 (.ap 13 1) (.ap 12 4) (.b3 11 (.ap 11 1) (.b3 10 (.b3 20 (.ap 10 4) (.ap 18 1) (.ap 14 2)) (.ap 10 0) (.ap 6 3)) (.ap 11 2))) (.ap 6 7)) (.ap 12 2) (.b3 24 (.b3 16 (.ap 8 7) (.b3 10 (.b3 17 (.ap 10 6) (.ap 16 0) (.b3 20 (.b3 22 (.ap 20 1) (.b3 2 (.ap 2 10) (.ap 2 9) (.b3 19 (.b3 26 (.b3 3 (.ap 3 4) (.b3 21 (.ap 19 0) (.ap 3 8) (.b3 7 (.ap 7 5) (.b3 9 (.ap 8 0) (.b3 0 (.ap 0 12) (.ap 0 8) (.b3 1 (.ap 1 8) (.b3 4 (.b3 11 (.b3 5 (.ap 5 2) (.ap 1 3) (.b3 23 (.ap 20 2) (.ap 1 10) (.ap 5 8))) (.ap 3 3) (.ap 11 2)) (.ap 1 2) (.ap 2 1)) (.ap 0 0))) (.ap 9 5)) (.ap 7 6))) (.b3 0 (.ap 0 12) (.b3 1 (.ap 1 8) (.b3 9 (.ap 8 0) (.ap 0 8) (.ap 3 5)) (.ap 1 0)) (.ap 0 2))) (.ap 18 3) (.ap 2 11)) (.ap 16 2) (.ap 15 1))) (.ap 6 7)) (.ap 12 3) (.ap 14 2))) (.b3 2 (.ap 2 10) (.ap 2 7) (.b3 4 (.b3 22 (.ap 4 8) (.ap 10 5) (.ap 6 7)) (.ap 4 5) (.ap 2 1))) (.ap 6 3)) (.ap 14 0)) (.ap 12 5) (.ap 6 8))))
private def cSub98 : Cert := (.b3 16 (.ap 10 5) (.b3 9 (.ap 8 0) (.b3 6 (.ap 6 1) (.ap 6 2) (.b3 15 (.ap 8 6) (.ap 9 2) (.b3 23 (.b3 21 (.ap 21 0) (.b3 3 (.ap 3 9) (.ap 3 8) (.b3 24 (.ap 22 0) (.b3 0 (.b3 11 (.ap 0 10) (.ap 11 4) (.b3 4 (.ap 4 8) (.b3 7 (.ap 7 2) (.b3 1 (.b3 2 (.ap 0 0) (.ap 2 6) (.b3 5 (.ap 0 4) (.ap 5 1) (.b3 17 (.b3 19 (.ap 1 8) (.b3 20 (.ap 0 9) (.ap 4 7) (.ap 2 8)) (.ap 3 7)) (.ap 7 4) (.ap 5 5)))) (.ap 1 2) (.ap 1 4)) (.ap 7 3)) (.ap 4 6))) (.ap 0 11) (.ap 0 2)) (.ap 6 8))) (.ap 15 2)) (.ap 9 6) (.b3 7 (.ap 7 2) (.b3 5 (.b3 2 (.ap 2 2) (.ap 2 6) (.b3 4 (.ap 4 8) (.b3 11 (.ap 5 2) (.ap 7 1) (.b3 1 (.b3 17 (.b3 19 (.ap 1 8) (.b3 20 (.b3 21 (.ap 5 7) (.b3 3 (.ap 3 6) (.ap 3 8) (.b3 0 (.ap 0 9) (.b3 24 (.ap 10 6) (.ap 0 11) (.ap 6 8)) (.ap 0 2))) (.ap 15 2)) (.ap 4 7) (.ap 2 8)) (.ap 15 3)) (.ap 7 4) (.ap 11 5)) (.ap 1 2) (.ap 1 4))) (.ap 2 1))) (.ap 5 1) (.ap 5 8)) (.ap 7 7))))) (.b3 4 (.ap 4 8) (.b3 0 (.b3 20 (.ap 0 9) (.ap 4 7) (.b3 26 (.ap 0 12) (.b3 6 (.ap 6 1) (.ap 6 9) (.b3 3 (.ap 3 4) (.b3 5 (.ap 0 4) (.ap 3 0) (.b3 7 (.ap 7 2) (.b3 1 (.b3 2 (.ap 0 0) (.ap 2 4) (.b3 11 (.ap 0 10) (.ap 3 3) (.ap 2 8))) (.ap 1 2) (.ap 1 3)) (.ap 5 1))) (.ap 3 2))) (.ap 14 5))) (.b3 6 (.ap 6 1) (.ap 0 5) (.b3 3 (.ap 3 4) (.b3 21 (.b3 5 (.ap 5 7) (.ap 3 0) (.b3 7 (.ap 7 2) (.b3 1 (.b3 11 (.ap 1 9) (.ap 3 3) (.b3 17 (.ap 13 3) (.ap 7 4) (.ap 5 5))) (.ap 1 2) (.ap 1 3)) (.ap 5 1))) (.ap 3 8) (.b3 7 (.ap 7 2) (.b3 15 (.ap 8 6) (.b3 24 (.b3 2 (.ap 2 10) (.ap 2 4) (.b3 17 (.ap 10 6) (.ap 7 4) (.b3 1 (.b3 11 (.b3 5 (.ap 5 2) (.ap 3 1) (.b3 19 (.ap 1 8) (.b3 20 (.ap 20 1) (.ap 4 7) (.ap 14 2)) (.ap 9 4))) (.ap 7 3) (.ap 11 2)) (.ap 1 2) (.ap 1 7)))) (.ap 0 11) (.ap 18 2)) (.ap 9 5)) (.ap 7 6))) (.ap 3 2))) (.ap 0 8)) (.ap 4 4))) (.ap 14 1))
private def cSub99 : Cert := (.b3 4 (.ap 4 8) (.b3 16 (.b3 0 (.ap 0 7) (.b3 24 (.ap 8 7) (.ap 0 11) (.b3 19 (.ap 16 2) (.b3 20 (.b3 6 (.ap 6 6) (.ap 0 5) (.b3 15 (.ap 8 6) (.b3 21 (.ap 20 0) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 9 (.b3 2 (.ap 2 6) (.ap 0 1) (.b3 1 (.b3 5 (.ap 5 3) (.ap 5 6) (.b3 7 (.ap 1 5) (.ap 4 2) (.ap 3 1))) (.ap 1 8) (.ap 1 0))) (.ap 9 5) (.ap 3 2))) (.ap 18 2)) (.ap 6 8))) (.ap 0 9) (.b3 26 (.b3 6 (.ap 6 9) (.ap 0 5) (.b3 15 (.ap 8 6) (.b3 17 (.ap 8 8) (.ap 15 1) (.ap 14 2)) (.ap 6 8))) (.ap 12 6) (.ap 14 5))) (.ap 14 4))) (.b3 7 (.b3 9 (.ap 7 0) (.b3 6 (.ap 6 0) (.ap 6 2) (.b3 3 (.ap 3 4) (.b3 15 (.ap 8 6) (.ap 3 5) (.b3 21 (.b3 5 (.ap 5 7) (.ap 3 0) (.b3 11 (.ap 11 4) (.ap 10 0) (.b3 1 (.ap 1 5) (.b3 17 (.ap 13 3) (.ap 1 7) (.ap 5 5)) (.ap 1 4)))) (.ap 3 8) (.ap 15 2))) (.ap 0 2))) (.ap 0 8)) (.ap 4 2) (.ap 0 6))) (.ap 4 5) (.ap 14 1)) (.b3 11 (.b3 9 (.ap 9 1) (.b3 15 (.ap 8 6) (.ap 9 2) (.b3 3 (.ap 3 4) (.b3 21 (.b3 16 (.ap 11 4) (.b3 17 (.ap 13 3) (.ap 3 6) (.b3 20 (.ap 20 0) (.ap 12 3) (.ap 14 2))) (.ap 14 1)) (.ap 3 8) (.ap 15 2)) (.b3 5 (.ap 5 2) (.b3 0 (.ap 0 10) (.ap 0 4) (.b3 6 (.b3 1 (.ap 1 4) (.ap 1 3) (.b3 7 (.ap 6 0) (.ap 5 1) (.ap 0 6))) (.ap 6 2) (.ap 0 2))) (.ap 3 0)))) (.ap 4 4)) (.ap 10 0) (.ap 4 6)))
private def cSub100 : Cert := (.b3 10 cSub98 cSub99 (.ap 10 3))
private def cSub101 : Cert := (.b3 16 (.ap 10 2) (.b3 9 (.ap 8 0) (.b3 6 (.ap 6 1) (.ap 6 2) (.b3 17 (.b3 15 (.ap 13 1) (.ap 9 2) (.b3 21 (.ap 13 3) (.b3 3 (.ap 3 6) (.ap 3 8) (.b3 24 (.ap 10 6) (.b3 0 (.b3 20 (.ap 0 9) (.ap 16 3) (.b3 19 (.b3 25 (.ap 13 5) (.b3 7 (.ap 7 5) (.ap 7 8) (.b3 5 (.ap 0 4) (.b3 1 (.ap 1 8) (.ap 1 3) (.b3 2 (.b3 4 (.ap 0 3) (.b3 11 (.b3 23 (.ap 11 5) (.ap 9 6) (.ap 7 7)) (.ap 11 4) (.ap 1 4)) (.ap 1 2)) (.ap 2 9) (.ap 1 0))) (.ap 3 1))) (.ap 3 10)) (.ap 16 2) (.ap 18 0))) (.ap 0 11) (.ap 0 2)) (.ap 6 8))) (.ap 15 2))) (.ap 12 4) (.b3 19 (.b3 20 (.b3 15 (.ap 10 4) (.ap 9 2) (.b3 21 (.ap 19 0) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 0 (.ap 0 9) (.b3 11 (.b3 2 (.ap 2 8) (.ap 2 9) (.b3 1 (.ap 1 8) (.b3 5 (.ap 5 2) (.ap 1 3) (.b3 7 (.ap 7 5) (.b3 4 (.b3 23 (.b3 24 (.b3 25 (.ap 13 5) (.ap 7 8) (.ap 3 10)) (.ap 0 11) (.ap 6 8)) (.ap 1 10) (.ap 5 8)) (.ap 1 2) (.ap 2 1)) (.ap 3 1))) (.ap 1 0))) (.ap 0 10) (.ap 11 2)) (.ap 0 2))) (.ap 15 2))) (.ap 12 3) (.ap 14 2)) (.ap 16 2) (.ap 17 0)))) (.b3 19 (.b3 20 (.b3 0 (.ap 0 9) (.b3 6 (.ap 6 6) (.ap 0 5) (.b3 3 (.ap 3 4) (.b3 21 (.ap 19 0) (.ap 3 8) (.b3 7 (.ap 7 5) (.b3 15 (.ap 10 4) (.b3 24 (.b3 2 (.ap 2 10) (.ap 2 9) (.b3 17 (.ap 10 6) (.ap 12 4) (.b3 1 (.ap 1 8) (.b3 4 (.b3 11 (.b3 5 (.ap 5 2) (.ap 3 1) (.b3 23 (.b3 25 (.ap 13 5) (.ap 7 8) (.ap 9 7)) (.ap 1 10) (.ap 5 8))) (.ap 0 10) (.ap 11 2)) (.ap 1 2) (.ap 4 4)) (.ap 1 7)))) (.ap 0 11) (.ap 18 2)) (.ap 9 5)) (.ap 7 6))) (.ap 3 2))) (.ap 0 8)) (.ap 12 3) (.b3 17 (.b3 26 (.ap 8 8) (.b3 6 (.ap 6 1) (.ap 6 9) (.b3 3 (.ap 3 6) (.b3 21 (.ap 13 3) (.ap 3 8) (.b3 7 (.ap 7 5) (.b3 15 (.ap 15 1) (.b3 4 (.b3 0 (.ap 0 3) (.b3 24 (.ap 10 6) (.ap 0 11) (.ap 18 2)) (.ap 0 8)) (.ap 4 10) (.ap 4 4)) (.ap 9 5)) (.ap 7 6))) (.ap 3 2))) (.ap 14 5)) (.ap 12 4) (.ap 14 2))) (.ap 16 2) (.ap 9 4))) (.ap 14 1))
private def cSub102 : Cert := (.b3 16 (.b3 24 (.ap 8 7) (.b3 0 (.ap 0 7) (.ap 0 11) (.b3 17 (.b3 9 (.ap 9 3) (.b3 15 (.ap 13 1) (.ap 9 2) (.b3 21 (.ap 13 3) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 6 (.b3 7 (.ap 6 0) (.b3 4 (.ap 4 1) (.ap 4 2) (.b3 2 (.b3 5 (.ap 2 2) (.ap 5 1) (.ap 3 0)) (.ap 2 9) (.ap 0 1))) (.ap 0 6)) (.ap 6 2) (.ap 0 2))) (.ap 15 2))) (.ap 0 8)) (.ap 10 6) (.b3 11 (.b3 9 (.ap 9 1) (.b3 6 (.ap 6 4) (.ap 6 2) (.b3 3 (.ap 3 4) (.b3 15 (.ap 11 1) (.ap 3 5) (.b3 19 (.ap 13 2) (.b3 5 (.ap 5 2) (.ap 5 6) (.b3 20 (.b3 2 (.ap 2 8) (.ap 2 9) (.b3 1 (.b3 7 (.ap 1 5) (.b3 4 (.b3 21 (.ap 1 9) (.ap 3 8) (.ap 15 2)) (.ap 4 2) (.ap 2 1)) (.ap 0 6)) (.ap 1 8) (.ap 0 0))) (.ap 20 1) (.ap 14 2))) (.ap 15 1))) (.ap 0 2))) (.ap 0 8)) (.ap 10 0) (.ap 11 2)))) (.b3 19 (.ap 13 2) (.b3 21 (.b3 5 (.ap 5 7) (.ap 5 6) (.b3 11 (.ap 11 4) (.ap 10 0) (.b3 17 (.ap 13 3) (.ap 12 4) (.ap 5 5)))) (.b3 3 (.ap 3 4) (.ap 3 8) (.b3 25 (.b3 1 (.ap 1 11) (.ap 1 8) (.b3 2 (.b3 5 (.ap 2 2) (.ap 5 6) (.ap 1 1)) (.ap 2 9) (.ap 1 0))) (.ap 19 2) (.ap 3 10))) (.ap 18 2)) (.ap 14 4))) (.ap 10 5) (.ap 14 1))
private def cSub103 : Cert := (.b3 10 cSub101 cSub102 (.ap 10 3))
private def cSub104 : Cert := (.b3 22 cSub100 cSub103 (.ap 14 3))
private def cSub105 : Cert := (.b3 18 (.ap 8 4) cSub97 cSub104)
private def cSub106 : Cert := (.b3 17 (.ap 13 1) (.b3 7 (.ap 7 2) (.ap 7 4) (.b3 21 (.b3 18 (.ap 15 2) (.b3 6 (.b3 24 (.ap 6 8) (.ap 12 5) (.b3 4 (.b3 19 (.b3 20 (.ap 6 6) (.b3 22 (.ap 4 8) (.ap 12 4) (.b3 23 (.ap 15 3) (.ap 17 2) (.ap 22 0))) (.ap 16 3)) (.ap 17 0) (.ap 14 4)) (.ap 4 3) (.ap 4 9))) (.ap 6 5) (.b3 5 (.ap 5 7) (.b3 11 (.ap 11 1) (.ap 5 5) (.ap 6 4)) (.ap 5 0))) (.ap 14 1)) (.b3 25 (.b3 19 (.ap 13 5) (.ap 17 1) (.b3 22 (.b3 4 (.ap 4 8) (.ap 4 3) (.b3 1 (.ap 1 11) (.b3 9 (.b3 3 (.ap 3 5) (.ap 3 8) (.b3 5 (.ap 5 9) (.b3 2 (.b3 11 (.ap 11 1) (.ap 1 9) (.ap 3 7)) (.ap 2 2) (.ap 2 0)) (.ap 3 1))) (.ap 1 7) (.ap 9 4)) (.ap 1 2))) (.ap 12 4) (.ap 16 2))) (.ap 17 3) (.ap 7 8)) (.ap 7 6))) (.b3 11 (.ap 11 1) (.b3 5 (.ap 5 4) (.ap 5 2) (.b3 20 (.ap 10 4) (.b3 18 (.b3 2 (.ap 2 7) (.ap 2 8) (.b3 23 (.ap 13 4) (.b3 26 (.ap 10 7) (.ap 20 2) (.ap 2 11)) (.ap 5 8))) (.b3 25 (.b3 19 (.ap 13 5) (.ap 18 0) (.b3 22 (.b3 4 (.ap 4 8) (.ap 4 7) (.b3 6 (.b3 2 (.ap 2 3) (.ap 2 8) (.b3 24 (.ap 6 8) (.ap 12 5) (.ap 4 9))) (.ap 6 5) (.ap 4 0))) (.ap 18 1) (.ap 16 2))) (.ap 11 6) (.b3 7 (.ap 7 2) (.b3 3 (.b3 9 (.ap 3 5) (.ap 7 1) (.ap 9 7)) (.ap 3 3) (.ap 3 10)) (.ap 7 8))) (.ap 14 1)) (.ap 14 2))) (.ap 11 2)))
private def cSub107 : Cert := (.b3 18 (.b3 23 (.ap 13 4) (.b3 7 (.ap 7 2) (.ap 7 7) (.b3 25 (.b3 1 (.ap 1 11) (.ap 1 10) (.b3 4 (.b3 19 (.ap 13 5) (.ap 15 3) (.b3 9 (.b3 0 (.ap 0 8) (.b3 22 (.ap 4 8) (.ap 8 6) (.ap 16 2)) (.ap 0 6)) (.ap 9 2) (.ap 9 4))) (.ap 4 3) (.ap 1 2))) (.b3 21 (.b3 5 (.ap 5 7) (.ap 5 9) (.b3 9 (.b3 0 (.ap 0 8) (.b3 6 (.b3 3 (.ap 3 2) (.b3 20 (.ap 6 6) (.ap 15 4) (.b3 17 (.ap 13 3) (.b3 11 (.ap 9 1) (.ap 11 5) (.b3 2 (.ap 2 7) (.b3 24 (.ap 18 2) (.ap 0 11) (.ap 16 3)) (.ap 2 8))) (.ap 14 2))) (.ap 3 1)) (.ap 0 5) (.ap 5 0)) (.ap 0 6)) (.ap 9 2) (.ap 5 1))) (.ap 21 1) (.ap 7 6)) (.ap 7 8))) (.b3 9 (.b3 5 (.ap 5 3) (.b3 2 (.ap 2 7) (.ap 2 2) (.b3 11 (.ap 9 1) (.ap 5 2) (.b3 17 (.ap 9 3) (.b3 7 (.ap 7 2) (.ap 7 4) (.b3 0 (.ap 0 8) (.b3 6 (.b3 3 (.ap 3 2) (.b3 20 (.ap 6 6) (.b3 21 (.b3 24 (.ap 18 2) (.ap 0 11) (.b3 4 (.b3 19 (.b3 1 (.ap 1 8) (.ap 1 6) (.b3 22 (.ap 4 8) (.ap 8 6) (.ap 22 0))) (.ap 5 6) (.ap 14 4)) (.ap 4 7) (.ap 4 9))) (.ap 3 8) (.ap 7 6)) (.ap 2 8)) (.ap 3 3)) (.ap 0 5) (.ap 6 4)) (.ap 0 6))) (.ap 11 5)))) (.ap 5 8)) (.ap 9 2) (.ap 9 6))) (.ap 12 2) (.ap 14 1))
private def cSub108 : Cert := (.b3 15 cSub106 cSub107 (.ap 14 0))
private def cSub109 : Cert := (.b3 16 (.ap 10 2) (.ap 8 3) cSub108)
private def cSub110 : Cert := (.b3 26 (.ap 6 9) (.b3 19 (.ap 13 2) (.ap 12 6) (.b3 18 (.b3 17 (.ap 16 0) (.ap 8 8) (.b3 11 (.ap 6 4) (.b3 20 (.ap 6 6) (.b3 23 (.ap 13 4) (.ap 20 2) (.b3 5 (.b3 4 (.ap 4 0) (.ap 4 7) (.b3 7 (.ap 5 0) (.b3 3 (.b3 1 (.ap 1 1) (.b3 9 (.ap 5 3) (.ap 7 1) (.ap 9 4)) (.ap 1 8)) (.ap 3 3) (.ap 3 6)) (.ap 4 2))) (.ap 5 2) (.ap 5 8))) (.ap 14 2)) (.ap 11 2))) (.b3 24 (.b3 15 (.ap 6 8) (.ap 12 2) (.b3 11 (.ap 6 4) (.b3 5 (.b3 4 (.ap 4 0) (.ap 4 6) (.b3 7 (.ap 5 0) (.b3 2 (.ap 2 10) (.ap 2 4) (.b3 3 (.b3 0 (.ap 0 2) (.b3 1 (.ap 1 1) (.b3 9 (.ap 5 3) (.ap 0 8) (.ap 9 4)) (.ap 1 8)) (.ap 0 1)) (.ap 3 3) (.ap 2 0))) (.ap 4 2))) (.ap 5 2) (.ap 5 4)) (.ap 11 3))) (.ap 12 5) (.ap 14 4)) (.ap 10 3))) (.b3 20 (.ap 6 6) (.b3 2 (.b3 4 (.ap 2 1) (.ap 4 7) (.b3 9 (.ap 2 6) (.b3 7 (.b3 15 (.b3 24 (.ap 2 10) (.b3 18 (.b3 23 (.ap 7 7) (.b3 1 (.ap 1 5) (.ap 1 10) (.b3 17 (.ap 13 1) (.ap 17 2) (.b3 11 (.ap 6 4) (.b3 5 (.ap 5 0) (.ap 5 2) (.b3 0 (.b3 3 (.ap 0 2) (.b3 19 (.ap 7 5) (.ap 3 7) (.ap 1 8)) (.ap 3 6)) (.ap 0 11) (.ap 0 4))) (.ap 11 2)))) (.b3 5 (.ap 5 0) (.b3 1 (.ap 1 5) (.ap 1 3) (.b3 11 (.ap 6 4) (.ap 5 2) (.b3 17 (.ap 13 1) (.b3 19 (.ap 7 5) (.ap 5 6) (.ap 1 8)) (.ap 11 5)))) (.ap 5 8))) (.ap 12 5) (.ap 10 7)) (.ap 4 9)) (.ap 9 2) (.ap 4 10)) (.ap 7 0) (.ap 4 2)) (.ap 4 4))) (.b3 11 (.ap 6 4) (.ap 2 8) (.b3 18 (.b3 17 (.ap 16 0) (.b3 23 (.ap 13 4) (.ap 17 2) (.b3 5 (.b3 4 (.ap 4 0) (.ap 4 7) (.b3 7 (.ap 5 0) (.ap 7 4) (.ap 4 2))) (.ap 2 2) (.ap 5 8))) (.ap 11 2)) (.b3 19 (.ap 13 2) (.ap 18 0) (.b3 15 (.b3 17 (.ap 13 1) (.b3 24 (.ap 6 8) (.ap 12 5) (.ap 14 4)) (.ap 11 2)) (.ap 12 2) (.ap 11 3))) (.ap 10 7))) (.ap 2 11)) (.ap 14 5)))
private def cSub111 : Cert := (.b3 18 (.b3 9 (.b3 0 (.ap 0 8) (.ap 0 5) (.b3 5 (.ap 5 3) (.b3 2 (.ap 2 6) (.ap 2 2) (.b3 4 (.b3 7 (.b3 1 (.ap 1 5) (.b3 11 (.ap 4 6) (.ap 1 4) (.b3 17 (.ap 9 3) (.b3 19 (.ap 7 5) (.ap 5 6) (.b3 3 (.b3 15 (.ap 3 5) (.ap 1 6) (.ap 11 3)) (.ap 1 1) (.ap 3 7))) (.ap 11 2))) (.ap 0 0)) (.ap 6 0) (.ap 0 6)) (.ap 4 3) (.ap 0 1))) (.ap 0 4))) (.ap 6 2) (.b3 4 (.b3 11 (.ap 4 6) (.b3 19 (.ap 13 2) (.b3 17 (.ap 16 0) (.b3 22 (.ap 4 8) (.ap 12 4) (.b3 23 (.ap 13 4) (.ap 11 5) (.b3 5 (.b3 3 (.ap 3 0) (.ap 3 7) (.b3 15 (.b3 21 (.ap 5 7) (.ap 17 1) (.ap 21 0)) (.ap 11 3) (.ap 3 5))) (.ap 5 6) (.ap 5 8)))) (.b3 1 (.b3 3 (.b3 5 (.ap 1 1) (.ap 5 6) (.b3 0 (.b3 7 (.ap 1 5) (.ap 6 0) (.ap 5 1)) (.ap 0 5) (.ap 0 4))) (.ap 3 7) (.ap 3 6)) (.ap 1 4) (.ap 1 7))) (.ap 9 4)) (.ap 9 0)) (.ap 4 3) (.ap 4 4))) (.ap 6 5) (.ap 10 3))
private def cSub112 : Cert := (.b3 6 cSub110 cSub111 (.ap 6 3))
private def cSub113 : Cert := (.b3 4 (.b3 22 (.ap 4 8) (.b3 15 (.b3 17 (.ap 13 1) (.ap 12 4) (.b3 11 (.ap 11 1) (.b3 26 (.ap 4 10) (.b3 18 (.b3 24 (.b3 2 (.ap 2 10) (.ap 2 9) (.b3 6 (.ap 6 8) (.b3 9 (.b3 0 (.ap 0 8) (.ap 0 10) (.b3 1 (.b3 3 (.ap 3 5) (.b3 5 (.ap 5 3) (.ap 5 2) (.ap 0 4)) (.ap 3 6)) (.ap 1 4) (.ap 0 0))) (.ap 6 2) (.ap 2 6)) (.ap 6 3))) (.ap 22 1) (.ap 10 6)) (.ap 18 3) (.ap 10 3)) (.b3 2 (.b3 0 (.ap 0 1) (.ap 0 10) (.b3 3 (.ap 2 0) (.b3 5 (.b3 6 (.ap 2 1) (.b3 7 (.b3 1 (.ap 1 5) (.ap 1 4) (.b3 9 (.ap 5 3) (.ap 6 2) (.ap 1 7))) (.ap 3 3) (.ap 0 6)) (.ap 6 9)) (.ap 5 2) (.ap 0 4)) (.ap 3 6))) (.ap 2 9) (.ap 2 11))) (.ap 11 2))) (.ap 8 6) (.ap 14 0)) (.ap 10 5)) (.ap 4 3) (.ap 4 5))
private def cSub114 : Cert := (.b3 16 cSub112 (.ap 8 3) cSub113)
private def cSub115 : Cert := (.b3 10 cSub109 (.ap 8 1) cSub114)
private def cSub116 : Cert := (.b3 20 (.b3 11 (.ap 2 8) (.b3 10 (.b3 24 (.ap 2 10) (.b3 0 (.ap 0 9) (.ap 0 11) (.b3 7 (.ap 7 2) (.b3 15 (.ap 10 4) (.ap 7 3) (.b3 16 (.ap 10 2) (.b3 6 (.ap 6 6) (.ap 6 4) (.b3 3 (.b3 1 (.ap 1 0) (.b3 4 (.ap 2 0) (.ap 1 2) (.ap 0 3)) (.ap 1 6)) (.ap 3 3) (.ap 0 2))) (.ap 0 7))) (.ap 0 6))) (.b3 16 (.ap 10 2) (.b3 6 (.ap 6 6) (.ap 6 4) (.b3 7 (.ap 7 2) (.b3 15 (.ap 10 4) (.ap 7 3) (.ap 6 8)) (.ap 6 0))) (.ap 8 7))) (.ap 10 0) (.b3 6 (.ap 6 6) (.b3 9 (.b3 16 (.ap 2 6) (.ap 6 4) (.b3 0 (.b3 1 (.ap 0 0) (.ap 1 4) (.b3 4 (.ap 0 1) (.b3 5 (.ap 5 3) (.ap 4 0) (.b3 18 (.ap 0 8) (.ap 4 6) (.ap 10 3))) (.ap 4 5))) (.ap 0 5) (.ap 0 7))) (.ap 6 2) (.ap 8 0)) (.ap 6 3))) (.ap 8 2)) (.b3 4 (.b3 6 (.ap 2 1) (.b3 0 (.ap 0 1) (.ap 0 5) (.b3 16 (.b3 9 (.ap 2 6) (.ap 6 2) (.b3 10 (.ap 4 5) (.b3 11 (.b3 15 (.ap 11 1) (.ap 10 4) (.b3 3 (.ap 2 0) (.b3 18 (.ap 4 6) (.ap 6 5) (.ap 0 8)) (.ap 3 5))) (.ap 10 0) (.ap 8 2)) (.ap 8 0))) (.ap 12 3) (.ap 0 7))) (.b3 22 (.ap 4 8) (.b3 24 (.ap 2 10) (.ap 20 1) (.b3 16 (.b3 10 (.ap 4 5) (.b3 0 (.ap 0 1) (.ap 0 9) (.b3 3 (.ap 2 0) (.b3 11 (.b3 15 (.ap 11 1) (.ap 10 4) (.ap 6 8)) (.ap 10 0) (.ap 8 2)) (.ap 0 2))) (.ap 6 3)) (.ap 12 3) (.ap 8 7))) (.ap 6 7))) (.ap 4 7) (.b3 24 (.ap 2 10) (.b3 0 (.b3 16 (.b3 9 (.ap 2 6) (.b3 6 (.b3 11 (.ap 6 4) (.b3 10 (.ap 2 3) (.ap 10 0) (.b3 7 (.b3 18 (.b3 19 (.ap 7 5) (.b3 3 (.ap 0 2) (.ap 3 7) (.b3 5 (.ap 5 0) (.ap 5 6) (.ap 3 0))) (.b3 1 (.ap 1 5) (.b3 5 (.ap 5 0) (.ap 1 3) (.b3 3 (.ap 0 2) (.b3 15 (.b3 17 (.ap 13 1) (.ap 1 7) (.b3 21 (.ap 15 2) (.ap 1 9) (.ap 17 1))) (.ap 3 5) (.ap 5 4)) (.ap 3 0))) (.ap 1 8))) (.ap 12 5) (.ap 10 3)) (.ap 7 1) (.ap 4 2))) (.ap 8 2)) (.ap 6 2) (.ap 4 1)) (.ap 4 4)) (.ap 16 3) (.b3 18 (.b3 9 (.ap 0 8) (.b3 6 (.b3 10 (.ap 2 7) (.b3 11 (.b3 15 (.ap 11 1) (.ap 10 4) (.ap 14 0)) (.ap 10 0) (.ap 8 2)) (.ap 4 5)) (.ap 6 2) (.ap 4 1)) (.ap 4 4)) (.ap 12 5) (.ap 14 1))) (.ap 0 11) (.ap 0 3)) (.ap 4 9))) (.ap 8 5))
private def cSub117 : Cert := (.b3 7 (.b3 11 (.b3 15 (.ap 7 3) (.b3 9 (.ap 9 1) (.ap 9 2) (.b3 10 (.ap 7 2) (.b3 19 (.ap 7 5) (.b3 1 (.ap 1 5) (.ap 1 8) (.b3 5 (.b3 6 (.ap 5 0) (.ap 2 3) (.b3 3 (.ap 3 3) (.b3 4 (.b3 17 (.ap 5 5) (.ap 3 6) (.ap 1 7)) (.ap 2 0) (.ap 4 4)) (.ap 3 2))) (.ap 5 6) (.ap 1 3))) (.ap 9 4)) (.ap 8 0))) (.b3 1 (.ap 1 5) (.b3 3 (.ap 3 3) (.ap 1 0) (.b3 9 (.ap 9 1) (.b3 16 (.b3 6 (.ap 6 4) (.ap 6 2) (.b3 0 (.b3 10 (.ap 10 2) (.b3 19 (.ap 7 5) (.ap 1 8) (.b3 17 (.b3 5 (.ap 5 5) (.ap 1 3) (.b3 18 (.ap 16 0) (.ap 2 7) (.b3 21 (.ap 11 4) (.b3 22 (.ap 0 10) (.ap 2 9) (.ap 6 7)) (.ap 15 2)))) (.ap 1 7) (.ap 15 1))) (.ap 6 3)) (.ap 0 0) (.ap 0 2))) (.ap 2 6) (.ap 14 0)) (.ap 3 5))) (.ap 1 6))) (.b3 10 (.ap 7 2) (.ap 10 0) (.b3 20 (.b3 6 (.ap 6 6) (.b3 1 (.ap 1 5) (.ap 1 4) (.b3 9 (.b3 18 (.b3 0 (.ap 0 8) (.ap 0 5) (.b3 4 (.b3 5 (.ap 5 3) (.b3 16 (.ap 16 1) (.ap 6 4) (.ap 0 7)) (.ap 0 4)) (.ap 2 1) (.ap 0 3))) (.ap 6 5) (.ap 10 3)) (.ap 6 2) (.ap 8 0))) (.ap 6 3)) (.ap 2 8) (.ap 8 5))) (.ap 8 2)) (.ap 2 4) (.b3 9 (.b3 11 (.ap 9 1) (.b3 20 (.b3 6 (.ap 6 6) (.b3 0 (.b3 10 (.ap 0 9) (.ap 2 3) (.b3 4 (.b3 18 (.ap 0 8) (.ap 6 5) (.ap 10 3)) (.ap 2 1) (.ap 4 2))) (.ap 0 5) (.ap 0 6)) (.ap 6 0)) (.ap 2 8) (.ap 8 5)) (.ap 8 2)) (.b3 6 (.b3 20 (.ap 6 6) (.b3 11 (.b3 15 (.ap 11 1) (.ap 9 2) (.b3 1 (.ap 1 4) (.b3 0 (.b3 3 (.ap 0 2) (.ap 1 0) (.b3 5 (.b3 4 (.ap 4 0) (.ap 4 7) (.b3 10 (.ap 0 4) (.b3 16 (.ap 6 4) (.ap 2 6) (.ap 14 0)) (.ap 4 2))) (.ap 1 3) (.ap 3 1))) (.ap 0 0) (.ap 0 6)) (.ap 1 6))) (.ap 2 8) (.ap 8 2)) (.ap 8 5)) (.ap 6 2) (.ap 6 0)) (.ap 7 0)))
private def cSub118 : Cert := (.b3 2 cSub116 cSub117 (.ap 2 5))

private def cert23 : Cert := (.b2 2 (.b2 0 (.ap 0 1) (.b2 3 (.ap 2 0) (.b2 6 (.ap 2 1) (.ap 0 2)))) (.b2 5 (.b2 3 (.ap 3 0) (.b2 1 (.b2 6 (.ap 4 0) (.b2 0 (.b2 7 (.ap 1 2) (.b2 8 (.ap 0 3) (.ap 6 0))) (.ap 0 2))) (.ap 1 0))) (.b2 8 (.b2 0 (.ap 0 3) (.b2 1 (.b2 6 (.ap 4 1) (.b2 3 (.b2 7 (.ap 1 2) (.ap 5 0)) (.ap 0 2))) (.ap 0 0))) (.ap 2 2))))
private def cert24a : Cert := (.b2 15 cSub5 cSub15)
private def cert24b : Cert := (.b2 14 cSub18 cSub19)
private def cert33a : Cert := (.b3 11 (.ap 11 0) cSub37 cSub58)
private def cert33b : Cert := (.b3 10 cSub77 (.ap 10 1) cSub96)
private def cert33c : Cert := (.b3 8 cSub105 cSub115 cSub118)

private lemma ok_23 : checkCert 2 3 9 (initTree [(4, 0)]) cert23 = true := by decide

private lemma ok_24a : checkCert 2 4 35 (initTree [(17, 0), (16, 0)]) cert24a = true := by decide

private lemma ok_24b : checkCert 2 4 35 (initTree [(17, 0), (16, 1), (18, 1)]) cert24b = true := by decide

private lemma ok_33a : checkCert 3 3 27 (initTree [(13, 0), (12, 0), (14, 1)]) cert33a = true := by decide

private lemma ok_33b : checkCert 3 3 27 (initTree [(13, 0), (12, 1), (14, 1)]) cert33b = true := by decide

private lemma ok_33c : checkCert 3 3 27 (initTree [(13, 0), (12, 1), (14, 2)]) cert33c = true := by decide

/-! ### Section 6: Upper bounds via symmetry breaking + certificate soundness -/

private lemma vdW_2_3_9 : vdWForall 2 3 9 := by
  intro color
  have hmain : ∀ col : Fin 9 → Fin 2, (col ⟨4, by omega⟩).val = 0 → HasAP 2 3 9 col := by
    intro col h4
    have hmat : Matches 2 9 col (initTree [(4, 0)]) :=
      matches_setD (by omega) (by omega) (matches_mkEmpty col) h4
    exact checkCert_sound (by omega) (by omega) cert23 _ hmat ok_23
  by_cases h4 : (color ⟨4, by omega⟩).val = 0
  · exact hmain color h4
  · refine hasAP_of_perm (Equiv.swap (0 : Fin 2) 1) (hmain _ ?_)
    have hlt := (color ⟨4, by omega⟩).isLt
    have h1 : color ⟨4, by omega⟩ = 1 := Fin.ext (by omega)
    rw [h1]; decide

private lemma vdW_2_4_35 : vdWForall 2 4 35 := by
  intro color
  have hnorm : ∀ col : Fin 35 → Fin 2, (col ⟨17, by omega⟩).val = 0 → HasAP 2 4 35 col := by
    intro col h17
    have hcaseA : ∀ c : Fin 35 → Fin 2,
        (c ⟨17, by omega⟩).val = 0 → (c ⟨16, by omega⟩).val = 0 → HasAP 2 4 35 c := by
      intro c hc17 hc16
      have hmat : Matches 2 35 c (initTree [(17, 0), (16, 0)]) :=
        matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) hc17) hc16
      exact checkCert_sound (by omega) (by omega) cert24a _ hmat ok_24a
    by_cases h16 : (col ⟨16, by omega⟩).val = 0
    · exact hcaseA col h17 h16
    · have h16_1 : (col ⟨16, by omega⟩).val = 1 := by
        have := (col ⟨16, by omega⟩).isLt; omega
      by_cases h18 : (col ⟨18, by omega⟩).val = 0
      · exact hasAP_of_rev (by omega) (hcaseA (fun i => col ⟨34 - i.val, by omega⟩) h17 h18)
      · have h18_1 : (col ⟨18, by omega⟩).val = 1 := by
          have := (col ⟨18, by omega⟩).isLt; omega
        have hmat : Matches 2 35 col (initTree [(17, 0), (16, 1), (18, 1)]) :=
          matches_setD (by omega) (by omega)
            (matches_setD (by omega) (by omega)
              (matches_setD (by omega) (by omega) (matches_mkEmpty col) h17) h16_1) h18_1
        exact checkCert_sound (by omega) (by omega) cert24b _ hmat ok_24b
  by_cases h17 : (color ⟨17, by omega⟩).val = 0
  · exact hnorm color h17
  · refine hasAP_of_perm (Equiv.swap (0 : Fin 2) 1) (hnorm _ ?_)
    have hlt := (color ⟨17, by omega⟩).isLt
    have h1 : color ⟨17, by omega⟩ = 1 := Fin.ext (by omega)
    rw [h1]; decide

private lemma vdW_3_3_27 : vdWForall 3 3 27 := by
  intro color
  have hcaseA : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 0 → (c ⟨14, by omega⟩).val = 1 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 0), (14, 1)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33a _ hmat ok_33a
  have hcaseB : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 1 → (c ⟨14, by omega⟩).val = 1 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 1), (14, 1)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33b _ hmat ok_33b
  have hcaseC : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 1 → (c ⟨14, by omega⟩).val = 2 →
      HasAP 3 3 27 c := by
    intro c h13 h12 h14
    have hmat : Matches 3 27 c (initTree [(13, 0), (12, 1), (14, 2)]) :=
      matches_setD (by omega) (by omega)
        (matches_setD (by omega) (by omega)
          (matches_setD (by omega) (by omega) (matches_mkEmpty c) h13) h12) h14
    exact checkCert_sound (by omega) (by omega) cert33c _ hmat ok_33c
  have h00 : ∀ c : Fin 27 → Fin 3,
      (c ⟨13, by omega⟩).val = 0 → (c ⟨12, by omega⟩).val = 0 → HasAP 3 3 27 c := by
    intro c h13 h12
    have h14lt := (c ⟨14, by omega⟩).isLt
    by_cases h14_0 : (c ⟨14, by omega⟩).val = 0
    · refine ⟨0, ⟨12, by omega⟩, ⟨0, by omega⟩, by norm_num, ?_⟩
      intro i
      fin_cases i
      · exact Fin.ext h12
      · exact Fin.ext h13
      · exact Fin.ext h14_0
    · by_cases h14_1 : (c ⟨14, by omega⟩).val = 1
      · exact hcaseA c h13 h12 h14_1
      · have h14_2 : c ⟨14, by omega⟩ = 2 := Fin.ext (by omega)
        have h13_0 : c ⟨13, by omega⟩ = 0 := Fin.ext h13
        have h12_0 : c ⟨12, by omega⟩ = 0 := Fin.ext h12
        refine hasAP_of_perm (Equiv.swap (1 : Fin 3) 2) (hcaseA _ ?_ ?_ ?_)
        · rw [h13_0]; decide
        · rw [h12_0]; decide
        · rw [h14_2]; decide
  have hnorm : ∀ c : Fin 27 → Fin 3, (c ⟨13, by omega⟩).val = 0 → HasAP 3 3 27 c := by
    intro c h13
    have h12lt := (c ⟨12, by omega⟩).isLt
    by_cases h12_0 : (c ⟨12, by omega⟩).val = 0
    · exact h00 c h13 h12_0
    · have h01 : ∀ d : Fin 27 → Fin 3,
          (d ⟨13, by omega⟩).val = 0 → (d ⟨12, by omega⟩).val = 1 → HasAP 3 3 27 d := by
        intro d hd13 hd12
        have h14lt := (d ⟨14, by omega⟩).isLt
        by_cases h14_0 : (d ⟨14, by omega⟩).val = 0
        · exact hasAP_of_rev (by omega) (h00 (fun i => d ⟨26 - i.val, by omega⟩) hd13 h14_0)
        · by_cases h14_1 : (d ⟨14, by omega⟩).val = 1
          · exact hcaseB d hd13 hd12 h14_1
          · exact hcaseC d hd13 hd12 (by omega)
      by_cases h12_1 : (c ⟨12, by omega⟩).val = 1
      · exact h01 c h13 h12_1
      · have h12_2 : c ⟨12, by omega⟩ = 2 := Fin.ext (by omega)
        have h13_0 : c ⟨13, by omega⟩ = 0 := Fin.ext h13
        refine hasAP_of_perm (Equiv.swap (1 : Fin 3) 2) (h01 _ ?_ ?_)
        · rw [h13_0]; decide
        · rw [h12_2]; decide
  have h13lt := (color ⟨13, by omega⟩).isLt
  by_cases h13_0 : (color ⟨13, by omega⟩).val = 0
  · exact hnorm color h13_0
  · by_cases h13_1 : (color ⟨13, by omega⟩).val = 1
    · refine hasAP_of_perm (Equiv.swap (0 : Fin 3) 1) (hnorm _ ?_)
      have h1 : color ⟨13, by omega⟩ = 1 := Fin.ext h13_1
      rw [h1]; decide
    · refine hasAP_of_perm (Equiv.swap (0 : Fin 3) 2) (hnorm _ ?_)
      have h2 : color ⟨13, by omega⟩ = 2 := Fin.ext (by omega)
      rw [h2]; decide

end WpVdW

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_van_der_waerden_numbers.main :=
  ⟨WpVdW.W_eq_of_bounds WpVdW.vdW_2_3_9 WpVdW.not_vdW_2_3_8 (by omega),
   WpVdW.W_eq_of_bounds WpVdW.vdW_2_4_35 WpVdW.not_vdW_2_4_34 (by omega),
   WpVdW.W_eq_of_bounds WpVdW.vdW_3_3_27 WpVdW.not_vdW_3_3_26 (by omega)⟩
