import OMAStatements.S_mo_108949
import Mathlib

namespace OMA.P_mo_108949
open OMA.S_mo_108949

theorem L_empty (β : Ordinal.{0}) : L β = ∅ := by
  induction β using Ordinal.induction with
  | _ β ih =>
  · unfold L
    rw [WellFounded.fix_eq]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨γ, hγ, φ, s, hs, -⟩
    have h0 := hs 0
    have := ih γ hγ
    unfold L at this
    rw [this] at h0
    exact h0

theorem adm_iff (κ : Ordinal.{0}) : Admissible κ ↔ IsLim κ := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro φ _ s hs
    have := hs 0
    rw [L_empty] at this
    exact this.elim

theorem isLim_add_omega (α : Ordinal.{0}) : IsLim (α + Ordinal.omega0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have : Ordinal.omega0 ≤ α + Ordinal.omega0 := le_add_self
    rw [h] at this
    exact absurd this (not_le.mpr Ordinal.omega0_pos)
  · intro γ hγ
    rcases (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 hγ with ⟨d, hd, hle⟩
    rcases Ordinal.lt_omega0.1 hd with ⟨n, rfl⟩
    calc γ + 1 ≤ α + n + 1 := by gcongr
      _ = α + ((n + 1 : ℕ) : Ordinal.{0}) := by rw [add_assoc]; norm_cast
      _ < α + Ordinal.omega0 := by
        rw [add_lt_add_iff_left]; exact Ordinal.natCast_lt_omega0 _

theorem bound_nat (α κ : Ordinal.{0}) (hκ : IsLeast {κ' : Ordinal.{0} | α < κ' ∧ Admissible κ'} κ)
    (θ : Ordinal.{0}) (hθ : θ < κ) : ∃ K : ℕ, θ < α + K := by
  have hle : κ ≤ α + Ordinal.omega0 := by
    apply hκ.2
    refine ⟨?_, (adm_iff _).2 (isLim_add_omega α)⟩
    have := (add_lt_add_iff_left α).2 Ordinal.omega0_pos; rwa [add_zero] at this
  have h2 := lt_of_lt_of_le hθ hle
  rcases (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 h2 with ⟨d, hd, hle⟩
  rcases Ordinal.lt_omega0.1 hd with ⟨n, rfl⟩
  refine ⟨n + 1, lt_of_le_of_lt hle ?_⟩
  rw [add_lt_add_iff_left]; exact_mod_cast Nat.lt_succ_self n

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def cnt : Cmd → ℕ
  | .lamLoop _ c => cnt c + 1
  | .seq c d => cnt c + cnt d
  | .ifLt _ _ c d => cnt c + cnt d
  | .forLoop _ _ c => cnt c
  | _ => 0

def Bv (N d : ℕ) : ℕ := N + 2 + 3 * d
def Nv (N d : ℕ) : ℕ := N + 3 + 3 * d
def Fv (N d : ℕ) : ℕ := N + 4 + 3 * d

def callArgs (N : ℕ) (args : List ℕ) : List ℕ :=
  args ++ List.replicate (N - args.length) (N + 1) ++ [N]

def comp (N base : ℕ) : Cmd → ℕ → ℕ → Cmd
  | .seq c d, o, dp => .seq (comp N base c o dp) (comp N base d (o + cnt c) dp)
  | .ifLt x y c d, o, dp => .ifLt x y (comp N base c o dp) (comp N base d (o + cnt c) dp)
  | .forLoop i x c, o, dp => .forLoop i x (comp N base c o dp)
  | .lamLoop i c, o, dp =>
      .seq (.call (Bv N dp) (base + 2 * o + 1) (List.range (N + 2)))
        (.seq (.add (Bv N dp) N (Bv N dp))
          (.seq (.forLoop i (Bv N dp) (comp N base c (o + 1) (dp + 1))) (.const (Bv N dp) 0)))
  | .call x f args, _, _ => .call x f (callArgs N args)
  | .skip, _, _ => .skip
  | .const x n, _, _ => .const x n
  | .copy x y, _, _ => .copy x y
  | .succ x y, _, _ => .succ x y
  | .pred x y, _, _ => .pred x y
  | .add x y z, _, _ => .add x y z
  | .mul x y z, _, _ => .mul x y z
  | .pair x y z, _, _ => .pair x y z
  | .fst x y, _, _ => .fst x y
  | .snd x y, _, _ => .snd x y
  | .brk, _, _ => .brk

def testBody (N i : ℕ) (c' : Cmd) (dp : ℕ) : Cmd :=
  .seq (.add (Bv N dp) N (Nv N dp))
    (.seq (.forLoop i (Bv N dp) (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))))
      (.copy 0 (Fv N dp)))

def searchBody (N base o dp : ℕ) : Cmd :=
  .seq (.succ (Nv N dp) (Nv N dp))
    (.seq (.call (Fv N dp) (base + 2 * o) (List.range (N + 4 + 3 * dp)))
      (.ifLt (N + 1) (Fv N dp) (.copy 0 (Nv N dp))
        (.call 0 (base + 2 * o + 1) (List.range (N + 4 + 3 * dp)))))

def gen (N base : ℕ) : Cmd → ℕ → ℕ → List Cmd
  | .lamLoop i c, o, dp =>
      [testBody N i (comp N base c (o + 1) (dp + 1)) dp, searchBody N base o dp] ++
        gen N base c (o + 1) (dp + 1)
  | .seq c d, o, dp => gen N base c o dp ++ gen N base d (o + cnt c) dp
  | .ifLt _ _ c d, o, dp => gen N base c o dp ++ gen N base d (o + cnt c) dp
  | .forLoop _ _ c, o, dp => gen N base c o dp
  | _, _, _ => []

def Good (Q : List Cmd) (N base : ℕ) : Cmd → ℕ → ℕ → Prop
  | .lamLoop i c, o, dp =>
      Q[base + 2 * o]? = some (testBody N i (comp N base c (o + 1) (dp + 1)) dp) ∧
      Q[base + 2 * o + 1]? = some (searchBody N base o dp) ∧ Good Q N base c (o + 1) (dp + 1)
  | .seq c d, o, dp => Good Q N base c o dp ∧ Good Q N base d (o + cnt c) dp
  | .ifLt _ _ c d, o, dp => Good Q N base c o dp ∧ Good Q N base d (o + cnt c) dp
  | .forLoop _ _ c, o, dp => Good Q N base c o dp
  | _, _, _ => True

def Wf (N : ℕ) : Cmd → Prop
  | .skip => True
  | .const x _ => x < N
  | .copy x y => x < N ∧ y < N
  | .succ x y => x < N ∧ y < N
  | .pred x y => x < N ∧ y < N
  | .add x y z => x < N ∧ y < N ∧ z < N
  | .mul x y z => x < N ∧ y < N ∧ z < N
  | .pair x y z => x < N ∧ y < N ∧ z < N
  | .fst x y => x < N ∧ y < N
  | .snd x y => x < N ∧ y < N
  | .seq c d => Wf N c ∧ Wf N d
  | .ifLt x y c d => x < N ∧ y < N ∧ Wf N c ∧ Wf N d
  | .brk => True
  | .forLoop i x c => i < N ∧ x < N ∧ Wf N c
  | .lamLoop i c => i < N ∧ Wf N c
  | .call x _ args => x < N ∧ args.length ≤ N ∧ ∀ a ∈ args, a < N

def glue (N : ℕ) (σ w : State) : State := fun v => if v < N then σ v else w v

def WOK (N : ℕ) (α : Ordinal.{0}) (w : State) (dp : ℕ) : Prop :=
  w N = α ∧ w (N + 1) = 0 ∧ ∀ d', dp ≤ d' → w (Bv N d') = 0

theorem glue_lt {N : ℕ} {σ w : State} {v : ℕ} (h : v < N) : glue N σ w v = σ v := by
  simp [glue, h]

theorem glue_ge {N : ℕ} {σ w : State} {v : ℕ} (h : N ≤ v) : glue N σ w v = w v := by
  simp [glue, Nat.not_lt.2 h]

theorem glue_upd_lo {N : ℕ} {σ w : State} {x : ℕ} (a : Ordinal.{0}) (h : x < N) :
    Function.update (glue N σ w) x a = glue N (Function.update σ x a) w := by
  funext v
  by_cases hv : v = x
  · subst hv; simp [glue, h]
  · simp only [Function.update_apply, hv, if_false, glue]

theorem glue_upd_hi {N : ℕ} {σ w : State} {x : ℕ} (a : Ordinal.{0}) (h : N ≤ x) :
    Function.update (glue N σ w) x a = glue N σ (Function.update w x a) := by
  funext v
  by_cases hv : v = x
  · subst hv; simp [glue, Nat.not_lt.2 h]
  · simp only [Function.update_apply, hv, if_false, glue]

theorem olimsup_congr {u u' : Ordinal.{0} → Ordinal.{0}} {β : Ordinal.{0}}
    (h : ∀ γ < β, u γ = u' γ) : olimsup u β = olimsup u' β := by
  unfold olimsup
  congr 1
  ext o
  constructor
  · rintro ⟨δ, hδ, hh⟩; exact ⟨δ, hδ, fun γ h1 h2 => (h γ h2) ▸ hh γ h1 h2⟩
  · rintro ⟨δ, hδ, hh⟩; exact ⟨δ, hδ, fun γ h1 h2 => (h γ h2).symm ▸ hh γ h1 h2⟩

theorem olimsup_const (c β : Ordinal.{0}) (hβ : β ≠ 0) : olimsup (fun _ => c) β = c := by
  unfold olimsup
  have hpos : 0 < β := pos_iff_ne_zero.2 hβ
  apply le_antisymm
  · apply csInf_le'
    exact ⟨0, hpos, fun _ _ _ => le_rfl⟩
  · apply le_csInf
    · exact ⟨c, 0, hpos, fun _ _ _ => le_rfl⟩
    rintro o ⟨δ, hδ, hh⟩
    exact hh δ le_rfl hδ

theorem limState_glue {N : ℕ} {s : Ordinal.{0} → State} {w : State} {β : Ordinal.{0}}
    (hβ : β ≠ 0) : limState (fun γ => glue N (s γ) w) β = glue N (limState s β) w := by
  funext v
  by_cases hv : v < N
  · simp only [limState, glue, hv, if_true]
  · simp only [limState, glue, hv, if_false]
    exact olimsup_const _ _ hβ

section Loops
variable {Q : List Cmd} {N : ℕ}

theorem loopDone {i x : ℕ} {body : Cmd} {σ w : State} {s : Ordinal.{0} → State} {X : Ordinal.{0}}
    (hi : i < N) (hX : glue N σ w x = X) (h0 : s 0 = σ)
    (hit : ∀ β < X, Exec 0 Q body (glue N (Function.update (s β) i β) w) (glue N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ X, IsLim β → s β = limState s β) :
    Exec 0 Q (.forLoop i x body) (glue N σ w) (glue N (s X) w, false) := by
  have := Exec.forDone (lam := 0) (P := Q) (i := i) (x := x) (c := body) (σ := glue N σ w)
    (fun β => glue N (s β) w) (by simp [h0])
    (fun β hβ => by rw [hX] at hβ; rw [glue_upd_lo _ hi]; exact hit β hβ)
    (fun β hβ hl => by
      rw [hX] at hβ
      rw [limState_glue hl.1, ← hlim β hβ hl])
  rw [hX] at this
  exact this

theorem loopBreak {i x : ℕ} {body : Cmd} {σ w : State} {s : Ordinal.{0} → State} {X θ : Ordinal.{0}}
    {τ : State}
    (hi : i < N) (hX : glue N σ w x = X) (hθ : θ < X) (h0 : s 0 = σ)
    (hit : ∀ β < θ, Exec 0 Q body (glue N (Function.update (s β) i β) w) (glue N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : Exec 0 Q body (glue N (Function.update (s θ) i θ) w) (τ, true)) :
    Exec 0 Q (.forLoop i x body) (glue N σ w) (τ, false) := by
  refine Exec.forBreak (fun β => glue N (s β) w) θ (by rw [hX]; exact hθ) (by simp [h0])
    (fun β hβ => by rw [glue_upd_lo _ hi]; exact hit β hβ)
    (fun β hβ hl => by
      rw [limState_glue hl.1, ← hlim β hβ hl]) ?_
  rw [glue_upd_lo _ hi]; exact hlast

end Loops

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def w0 (N : ℕ) (α : Ordinal.{0}) : State := fun v => if v = N then α else 0

def wS (N : ℕ) (α : Ordinal.{0}) (m dp : ℕ) : State :=
  fun v => if v = N then α else if v = N + 3 + 3 * dp then (m : Ordinal.{0}) else 0

theorem init_range (n : ℕ) (g : State) :
    initState ((List.range n).map g) = fun v => if v < n then g v else 0 := by
  funext v
  simp only [initState, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : v < n <;> simp [h]

theorem frame_call {N : ℕ} {α : Ordinal.{0}} {w σ : State} {dp : ℕ} {args : List ℕ}
    (hw : WOK N α w dp) (hl : args.length ≤ N) (ha : ∀ a ∈ args, a < N) :
    initState ((callArgs N args).map (glue N σ w)) = glue N (initState (args.map σ)) (w0 N α) := by
  funext v
  simp only [initState, callArgs, List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  by_cases h2 : v < N
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    by_cases h1 : v < args.length
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem (hn := by simp; omega)]
      simp only [glue, h2, if_true, List.getElem_map, initState]
      rw [List.getD_eq_getElem (hn := by simp; omega)]
      simp [ha _ (List.getElem_mem h1)]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_replicate (h := by simp; omega)]
      simp only [glue, h2, if_true, show ¬ (N + 1 < N) by omega, if_false, initState]
      rw [List.getD_eq_default (hn := by simp; omega), hw.2.1]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_replicate]
    by_cases h3 : v = N
    · subst h3
      simp [glue, w0, hw.1, show args.length + (v - args.length) = v by omega]
    · rw [List.getD_eq_default (hn := by simp; omega)]
      simp [glue, h2, w0, h3]

theorem frame_range {N : ℕ} {α : Ordinal.{0}} {σ w : State} {dp m : ℕ} (k : ℕ) (hk : N ≤ k)
    (hk2 : Nv N dp < k)
    (hw : ∀ v, N ≤ v → v < k → w v = wS N α m dp v) :
    initState ((List.range k).map (glue N σ w)) = glue N σ (wS N α m dp) := by
  rw [init_range]
  funext v
  by_cases h : v < N
  · simp [glue, h, show v < k by omega]
  · by_cases h2 : v < k
    · simp [glue, h, h2, hw v (by omega) h2]
    · have : N ≤ Nv N dp := by simp only [Nv]; omega
      have e1 : v ≠ N := by omega
      have e2 : v ≠ N + 3 + 3 * dp := by simp only [Nv] at hk2; omega
      simp [h2, glue, h, wS, e1, e2]

theorem atom_ok {N base o dp : ℕ} {c : Cmd} {σ σ' w : State} (h : atomStep c σ = some σ')
    (hw : Wf N c) : comp N base c o dp = c ∧ atomStep c (glue N σ w) = some (glue N σ' w) := by
  cases c <;> simp only [atomStep, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp only [Wf] at hw <;> simp only [comp, true_and, atomStep, Option.some.injEq]
  all_goals first
    | rfl
    | (obtain ⟨h1, h2, h3⟩ := hw; rw [glue_lt h2, glue_lt h3, glue_upd_lo _ h1])
    | (obtain ⟨h1, h2⟩ := hw; rw [glue_lt h2, glue_upd_lo _ h1])
    | (rw [glue_upd_lo _ hw])

theorem wT_F {N : ℕ} {α : Ordinal.{0}} {n dp : ℕ} :
    Function.update (wS N α n dp) (Bv N dp) (α + n) (Fv N dp) = 0 := by
  simp only [Function.update_apply, wS, Fv, Bv, Nv]
  split_ifs <;> first | rfl | omega | skip

theorem wT_ok {N : ℕ} {α : Ordinal.{0}} {n dp : ℕ} (a : Ordinal.{0}) :
    WOK N α (Function.update (Function.update (wS N α n dp) (Bv N dp) (α + n)) (Fv N dp) a)
      (dp + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip
  · simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip
  · intro d' hd
    simp only [Function.update_apply, wS, Fv, Bv, Nv]
    split_ifs <;> first | rfl | omega | skip

section Sim
variable {κ α : Ordinal.{0}} {P Q : List Cmd} {N base : ℕ}

theorem wrapped_iter {c' : Cmd} {dp : ℕ} {X Y wT : State} (hF : wT (Fv N dp) = 0)
    (h : Exec 0 Q c' (glue N X (Function.update wT (Fv N dp) 1))
      (glue N Y (Function.update wT (Fv N dp) 1), false)) :
    Exec 0 Q (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))) (glue N X wT)
      (glue N Y wT, false) := by
  have hF' : N ≤ Fv N dp := by simp [Fv]; omega
  refine Exec.seqNormal (Exec.atom ?_) (Exec.seqNormal h (Exec.atom ?_))
  · simp [atomStep, glue_upd_hi _ hF']
  · simp only [atomStep, glue_upd_hi _ hF', Function.update_idem, Nat.cast_zero]
    rw [← hF, Function.update_eq_self]

theorem wrapped_break {c' : Cmd} {dp : ℕ} {X wT τ : State}
    (h : Exec 0 Q c' (glue N X (Function.update wT (Fv N dp) 1)) (τ, true)) :
    Exec 0 Q (.seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0))) (glue N X wT)
      (τ, true) := by
  have hF' : N ≤ Fv N dp := by simp [Fv]; omega
  refine Exec.seqNormal (Exec.atom ?_) (Exec.seqBreak h)
  simp [atomStep, glue_upd_hi _ hF']

theorem test_run {i : ℕ} {c' : Cmd} {dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (n : ℕ) (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s β) i β) w) (glue N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s θ) i θ) w) (glue N σo w, true)) :
    ∃ τ b, Exec 0 Q (testBody N i c' dp) (glue N σ (wS N α n dp)) (τ, b) ∧
      τ 0 = (if θ < α + n then 1 else 0) := by
  set wT := Function.update (wS N α n dp) (Bv N dp) (α + n) with hwT
  have hB : N ≤ Bv N dp := by simp [Bv]; omega
  have hadd : atomStep (.add (Bv N dp) N (Nv N dp)) (glue N σ (wS N α n dp)) =
      some (glue N σ wT) := by
    simp only [atomStep, Option.some.injEq]
    rw [glue_ge le_rfl, glue_ge (by simp [Nv]; omega), glue_upd_hi _ hB]
    simp [wS, Nv, wT, show ¬ (N + 3 + 3 * dp = N) by omega]
  have hF : wT (Fv N dp) = 0 := wT_F
  have hok : ∀ a, WOK N α (Function.update wT (Fv N dp) a) (dp + 1) := fun a => wT_ok a
  have hX : glue N σ wT (Bv N dp) = α + n := by
    rw [glue_ge hB]; simp [wT]
  have hF0 : N ≤ Fv N dp := by simp [Fv]; omega
  by_cases hb : θ < α + n
  · have hl := loopBreak (Q := Q) (body := .seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0)))
      hi hX hb h0 (fun β hβ => wrapped_iter hF (hit β hβ _ (hok 1))) hlim
      (wrapped_break (hlast _ (hok 1)))
    refine ⟨_, false, Exec.seqNormal (Exec.atom hadd) (Exec.seqNormal hl (Exec.atom rfl)), ?_⟩
    simp [hb, glue_ge hF0]
  · have hl := loopDone (Q := Q) (body := .seq (.const (Fv N dp) 1) (.seq c' (.const (Fv N dp) 0)))
      hi hX h0 (fun β hβ => wrapped_iter hF (hit β (lt_of_lt_of_le hβ (not_lt.1 hb)) _ (hok 1)))
      (fun β hβ hl => hlim β (le_trans hβ (not_lt.1 hb)) hl)
    refine ⟨_, false, Exec.seqNormal (Exec.atom hadd) (Exec.seqNormal hl (Exec.atom rfl)), ?_⟩
    simp [hb, glue_ge hF0, hF]

end Sim

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

section Sim2
variable {κ α : Ordinal.{0}} {P Q : List Cmd} {N base : ℕ}

theorem search_core {i : ℕ} {c' : Cmd} {o dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s β) i β) w) (glue N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s θ) i θ) w) (glue N σo w, true))
    (hT : Q[base + 2 * o]? = some (testBody N i c' dp))
    (hS : Q[base + 2 * o + 1]? = some (searchBody N base o dp)) (m : ℕ)
    (hrec : ¬ θ < α + ((m + 1 : ℕ) : Ordinal.{0}) → ∃ (n : ℕ) (τ : State) (b : Bool),
      θ < α + n ∧ Exec 0 Q (searchBody N base o dp) (glue N σ (wS N α (m + 1) dp)) (τ, b) ∧
        τ 0 = n) :
    ∃ (n : ℕ) (τ : State) (b : Bool), θ < α + n ∧
      Exec 0 Q (searchBody N base o dp) (glue N σ (wS N α m dp)) (τ, b) ∧ τ 0 = n := by
  have hNv : N ≤ Nv N dp := by simp only [Nv]; omega
  have hFv : N ≤ Fv N dp := by simp only [Fv]; omega
  have hsucc : atomStep (.succ (Nv N dp) (Nv N dp)) (glue N σ (wS N α m dp)) =
      some (glue N σ (wS N α (m + 1) dp)) := by
    simp only [atomStep, Option.some.injEq]
    rw [glue_ge hNv, glue_upd_hi _ hNv]
    congr 1
    funext v
    by_cases hv : v = Nv N dp
    · subst hv
      rw [Function.update_self]
      simp only [wS, Nv, if_neg (show ¬ (N + 3 + 3 * dp = N) by omega), if_true]
      push_cast; rfl
    · rw [Function.update_of_ne hv]
      simp only [Nv] at hv
      simp only [wS, if_neg hv]
  obtain ⟨τt, bt, hte, hτt⟩ := test_run (Q := Q) (m + 1) hi h0 hit hlim hlast
  have hframeT : initState ((List.range (N + 4 + 3 * dp)).map (glue N σ (wS N α (m + 1) dp))) =
      glue N σ (wS N α (m + 1) dp) :=
    frame_range _ (by omega) (by simp only [Nv]; omega) (fun v _ _ => rfl)
  have hcallT : Exec 0 Q (.call (Fv N dp) (base + 2 * o) (List.range (N + 4 + 3 * dp)))
      (glue N σ (wS N α (m + 1) dp))
      (glue N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)), false) := by
    rw [← glue_upd_hi _ hFv]
    exact Exec.call hT (by rw [hframeT]; exact hte)
  have e1 : (N + 1) ≠ Fv N dp := by simp only [Fv]; omega
  have hv1 : glue N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)) (N + 1) = 0 := by
    rw [glue_ge (by omega), Function.update_of_ne e1]
    simp only [wS, if_neg (show ¬ (N + 1 = N) by omega), if_neg (show ¬ (N + 1 = N + 3 + 3 * dp) by omega)]
  have hvF : glue N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)) (Fv N dp) = τt 0 := by
    rw [glue_ge hFv, Function.update_self]
  by_cases hb : θ < α + ((m + 1 : ℕ) : Ordinal.{0})
  · have h1 : τt 0 = 1 := by rw [hτt, if_pos hb]
    refine ⟨m + 1, _, false, hb, Exec.seqNormal (Exec.atom hsucc)
      (Exec.seqNormal hcallT (Exec.ifTrue ?_ (Exec.atom rfl))), ?_⟩
    · rw [hv1, hvF, h1]; exact zero_lt_one
    · simp only [Function.update_self]
      rw [glue_ge hNv, Function.update_of_ne (by simp only [Nv, Fv]; omega)]
      simp only [wS, Nv, if_neg (show ¬ (N + 3 + 3 * dp = N) by omega), if_true]
  · have h1 : τt 0 = 0 := by rw [hτt, if_neg hb]
    obtain ⟨n, τr, br, hn, hre, hτr⟩ := hrec hb
    have hframeR : initState ((List.range (N + 4 + 3 * dp)).map
        (glue N σ (Function.update (wS N α (m + 1) dp) (Fv N dp) (τt 0)))) =
        glue N σ (wS N α (m + 1) dp) :=
      frame_range _ (by omega) (by simp only [Nv]; omega)
        (fun v _ hv => Function.update_of_ne (by simp only [Fv]; omega) _ _)
    refine ⟨n, _, false, hn, Exec.seqNormal (Exec.atom hsucc)
      (Exec.seqNormal hcallT (Exec.ifFalse ?_ (Exec.call hS (by rw [hframeR]; exact hre)))), ?_⟩
    · rw [hv1, hvF, h1]; exact lt_irrefl 0
    · simp only [Function.update_self]; exact hτr

theorem search_run {i : ℕ} {c' : Cmd} {o dp : ℕ} {σ σo : State} {s : Ordinal.{0} → State}
    {θ : Ordinal.{0}} (hi : i < N) (h0 : s 0 = σ)
    (hit : ∀ β < θ, ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s β) i β) w) (glue N (s (β + 1)) w, false))
    (hlim : ∀ β ≤ θ, IsLim β → s β = limState s β)
    (hlast : ∀ w, WOK N α w (dp + 1) →
      Exec 0 Q c' (glue N (Function.update (s θ) i θ) w) (glue N σo w, true))
    (hT : Q[base + 2 * o]? = some (testBody N i c' dp))
    (hS : Q[base + 2 * o + 1]? = some (searchBody N base o dp)) (K : ℕ) (hK : θ < α + K) :
    ∀ j m : ℕ, K - m ≤ j → ∃ (n : ℕ) (τ : State) (b : Bool), θ < α + n ∧
      Exec 0 Q (searchBody N base o dp) (glue N σ (wS N α m dp)) (τ, b) ∧ τ 0 = n := by
  intro j
  induction j with
  | zero =>
    intro m hm
    refine search_core hi h0 hit hlim hlast hT hS m (fun hb => absurd ?_ hb)
    refine lt_of_lt_of_le hK ?_
    gcongr
    exact_mod_cast (by omega : K ≤ m + 1)
  | succ j ih =>
    intro m hm
    exact search_core hi h0 hit hlim hlast hT hS m (fun _ => ih (m + 1) (by omega))

theorem frame0 {N dp : ℕ} {α : Ordinal.{0}} {σ w : State} (hw : WOK N α w dp) :
    initState ((List.range (N + 2)).map (glue N σ w)) = glue N σ (wS N α 0 dp) := by
  rw [init_range]
  funext v
  by_cases h : v < N
  · simp [glue, h, show v < N + 2 by omega]
  · by_cases h2 : v = N
    · subst h2; simp [glue, wS, hw.1]
    · by_cases h3 : v = N + 1
      · subst h3; simp [glue, wS, hw.2.1]
      · simp [glue, wS, h, h2, show ¬ v < N + 2 by omega]

theorem sim (hN : 0 < N) (hκ : ∀ θ < κ, ∃ K : ℕ, θ < α + K)
    (hP : ∀ (f : ℕ) (body : Cmd), P[f]? = some body →
      Wf N body ∧ ∃ o', Q[f]? = some (comp N base body o' 0) ∧ Good Q N base body o' 0)
    {c : Cmd} {σ : State} {r : State × Bool} (h : Exec κ P c σ r) :
    ∀ o dp w, Wf N c → Good Q N base c o dp → WOK N α w dp →
      Exec 0 Q (comp N base c o dp) (glue N σ w) (glue N r.1 w, r.2) := by
  induction h with
  | atom hst =>
    intro o dp w hw _ _
    obtain ⟨e, h2⟩ := atom_ok (base := base) (o := o) (dp := dp) (w := w) hst hw
    rw [e]; exact Exec.atom h2
  | brk σ =>
    intro o dp w _ _ _
    simp only [comp]; exact Exec.brk _
  | seqNormal _ _ ih1 ih2 =>
    intro o dp w hw hg hok
    simp only [comp]
    exact Exec.seqNormal (ih1 o dp w hw.1 hg.1 hok) (ih2 _ dp w hw.2 hg.2 hok)
  | seqBreak _ ih =>
    intro o dp w hw hg hok
    simp only [comp]
    exact Exec.seqBreak (ih o dp w hw.1 hg.1 hok)
  | ifTrue hlt _ ih =>
    intro o dp w hw hg hok
    simp only [comp]
    exact Exec.ifTrue (by rw [glue_lt hw.1, glue_lt hw.2.1]; exact hlt) (ih o dp w hw.2.2.1 hg.1 hok)
  | ifFalse hlt _ ih =>
    intro o dp w hw hg hok
    simp only [comp]
    exact Exec.ifFalse (by rw [glue_lt hw.1, glue_lt hw.2.1]; exact hlt)
      (ih _ dp w hw.2.2.2 hg.2 hok)
  | forDone s h0 _ hlim ih =>
    intro o dp w hw hg hok
    simp only [comp]
    exact loopDone hw.1 (glue_lt hw.2.1) h0 (fun β hβ => ih β hβ o dp w hw.2.2 hg hok) hlim
  | forBreak s θ hθ h0 _ hlim _ ih ih2 =>
    intro o dp w hw hg hok
    simp only [comp]
    exact loopBreak hw.1 (glue_lt hw.2.1) hθ h0 (fun β hβ => ih β hβ o dp w hw.2.2 hg hok) hlim
      (ih2 o dp w hw.2.2 hg hok)
  | @lamBreak i c σ σ' s θ hθ h0 _ hlim _ ihit ihlast =>
    intro o dp w hw hg hok
    simp only [comp]
    obtain ⟨hT, hS, hg'⟩ := hg
    obtain ⟨K, hK⟩ := hκ θ hθ
    have hit' : ∀ β < θ, ∀ w', WOK N α w' (dp + 1) →
        Exec 0 Q (comp N base c (o + 1) (dp + 1)) (glue N (Function.update (s β) i β) w')
          (glue N (s (β + 1)) w', false) :=
      fun β hβ w' hw' => ihit β hβ (o + 1) (dp + 1) w' hw.2 hg' hw'
    have hlast' : ∀ w', WOK N α w' (dp + 1) →
        Exec 0 Q (comp N base c (o + 1) (dp + 1)) (glue N (Function.update (s θ) i θ) w')
          (glue N σ' w', true) :=
      fun w' hw' => ihlast (o + 1) (dp + 1) w' hw.2 hg' hw'
    obtain ⟨n, τ, b, hn, hex, hτ⟩ :=
      search_run (σ := σ) hw.1 h0 hit' hlim hlast' hT hS K hK (K - 0) 0 le_rfl
    have hB : N ≤ Bv N dp := by simp only [Bv]; omega
    have hcall : Exec 0 Q (.call (Bv N dp) (base + 2 * o + 1) (List.range (N + 2))) (glue N σ w)
        (glue N σ (Function.update w (Bv N dp) n), false) := by
      rw [← glue_upd_hi _ hB, ← hτ]
      exact Exec.call hS (by rw [frame0 hok]; exact hex)
    have eNB : N ≠ Bv N dp := by simp only [Bv]; omega
    have hadd : atomStep (.add (Bv N dp) N (Bv N dp)) (glue N σ (Function.update w (Bv N dp) n)) =
        some (glue N σ (Function.update w (Bv N dp) (α + n))) := by
      simp only [atomStep, Option.some.injEq]
      rw [glue_ge le_rfl, glue_ge hB, glue_upd_hi _ hB, Function.update_idem,
        Function.update_of_ne eNB, Function.update_self, hok.1]
    have hok' : WOK N α (Function.update w (Bv N dp) (α + n)) (dp + 1) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne eNB, hok.1]
      · rw [Function.update_of_ne (by simp only [Bv]; omega), hok.2.1]
      · intro d' hd
        rw [Function.update_of_ne (by simp only [Bv]; omega), hok.2.2 d' (by omega)]
    have hX : glue N σ (Function.update w (Bv N dp) (α + n)) (Bv N dp) = α + n := by
      rw [glue_ge hB, Function.update_self]
    have hloop := loopBreak (Q := Q) hw.1 hX hn h0 (fun β hβ => hit' β hβ _ hok') hlim
      (hlast' _ hok')
    have hfin : atomStep (.const (Bv N dp) 0) (glue N σ' (Function.update w (Bv N dp) (α + n))) =
        some (glue N σ' w) := by
      simp only [atomStep, Option.some.injEq]
      rw [glue_upd_hi _ hB, Function.update_idem, Nat.cast_zero, ← hok.2.2 dp le_rfl,
        Function.update_eq_self]
    exact Exec.seqNormal hcall (Exec.seqNormal (Exec.atom hadd)
      (Exec.seqNormal hloop (Exec.atom hfin)))
  | @call x f args body σ τ b hf _ ih =>
    intro o dp w hw hg hok
    simp only [comp]
    obtain ⟨hwf, o', hQ, hg'⟩ := hP _ _ hf
    have hw0 : WOK N α (w0 N α) 0 := by
      refine ⟨by simp [w0], by simp [w0], fun d' _ => ?_⟩
      simp only [w0]; rw [if_neg (by simp only [Bv]; omega)]
    have h1 := ih o' 0 (w0 N α) hwf hg' hw0
    have hex := Exec.call (x := x) (σ := glue N σ w) hQ
      (by rw [frame_call hok hw.2.1 hw.2.2]; exact h1)
    rw [glue_lt hN, glue_upd_lo _ hw.1] at hex
    exact hex

end Sim2

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def mv : Cmd → ℕ
  | .skip => 0
  | .const x _ => x + 1
  | .copy x y => x + y + 1
  | .succ x y => x + y + 1
  | .pred x y => x + y + 1
  | .add x y z => x + y + z + 1
  | .mul x y z => x + y + z + 1
  | .pair x y z => x + y + z + 1
  | .fst x y => x + y + 1
  | .snd x y => x + y + 1
  | .seq c d => mv c + mv d
  | .ifLt x y c d => x + y + 1 + mv c + mv d
  | .brk => 0
  | .forLoop i x c => i + x + 1 + mv c
  | .lamLoop i c => i + 1 + mv c
  | .call x _ args => x + 1 + args.length + args.sum + 1

theorem wf_mv (c : Cmd) : ∀ M, mv c ≤ M → Wf M c := by
  induction c with
  | seq c d ihc ihd => intro M h; simp only [mv] at h; exact ⟨ihc M (by omega), ihd M (by omega)⟩
  | ifLt x y c d ihc ihd =>
    intro M h; simp only [mv] at h; exact ⟨by omega, by omega, ihc M (by omega), ihd M (by omega)⟩
  | forLoop i x c ih => intro M h; simp only [mv] at h; exact ⟨by omega, by omega, ih M (by omega)⟩
  | lamLoop i c ih => intro M h; simp only [mv] at h; exact ⟨by omega, ih M (by omega)⟩
  | call x f args =>
    intro M h; simp only [mv] at h
    refine ⟨by omega, by omega, fun a ha => ?_⟩
    have := List.le_sum_of_mem ha
    omega
  | _ => intro M h; simp only [mv] at h; simp only [Wf]; all_goals omega

def compL (N base : ℕ) : List Cmd → ℕ → List Cmd
  | [], _ => []
  | c :: cs, o => comp N base c o 0 :: compL N base cs (o + cnt c)

def genL (N base : ℕ) : List Cmd → ℕ → List Cmd
  | [], _ => []
  | c :: cs, o => gen N base c o 0 ++ genL N base cs (o + cnt c)

theorem length_gen (N base : ℕ) (c : Cmd) : ∀ o dp, (gen N base c o dp).length = 2 * cnt c := by
  induction c with
  | seq c d ihc ihd => intro o dp; simp only [gen, cnt, List.length_append, ihc, ihd]; ring
  | ifLt x y c d ihc ihd => intro o dp; simp only [gen, cnt, List.length_append, ihc, ihd]; ring
  | forLoop i x c ih => intro o dp; simp only [gen, cnt, ih]
  | lamLoop i c ih =>
    intro o dp; simp only [gen, cnt, List.length_append, ih]; simp; ring
  | _ => intro o dp; simp [gen, cnt]

theorem length_compL (N base : ℕ) (cs : List Cmd) : ∀ o, (compL N base cs o).length = cs.length := by
  induction cs with
  | nil => intro o; rfl
  | cons c cs ih => intro o; simp [compL, ih]

theorem good_of_gen (Q : List Cmd) (N base : ℕ) (c : Cmd) :
    ∀ o dp (A B : List Cmd), A.length = base + 2 * o → Q = A ++ gen N base c o dp ++ B →
      Good Q N base c o dp := by
  induction c with
  | seq c d ihc ihd =>
    intro o dp A B hA hQ
    simp only [gen, List.append_assoc] at hQ
    refine ⟨ihc o dp A _ hA (by rw [hQ, List.append_assoc]), ihd _ dp (A ++ gen N base c o dp) B
      (by rw [List.length_append, length_gen, hA]; ring) (by rw [hQ]; simp)⟩
  | ifLt x y c d ihc ihd =>
    intro o dp A B hA hQ
    simp only [gen, List.append_assoc] at hQ
    refine ⟨ihc o dp A _ hA (by rw [hQ, List.append_assoc]), ihd _ dp (A ++ gen N base c o dp) B
      (by rw [List.length_append, length_gen, hA]; ring) (by rw [hQ]; simp)⟩
  | forLoop i x c ih => intro o dp A B hA hQ; exact ih o dp A B hA hQ
  | lamLoop i c ih =>
    intro o dp A B hA hQ
    simp only [gen] at hQ
    refine ⟨?_, ?_, ih (o + 1) (dp + 1) (A ++ [testBody N i (comp N base c (o + 1) (dp + 1)) dp,
      searchBody N base o dp]) B (by simp [hA]; ring) (by rw [hQ]; simp)⟩
    · rw [hQ, ← hA]; simp
    · rw [hQ, ← hA]; simp
  | _ => intro o dp A B _ _; trivial

theorem good_of_genL (Q : List Cmd) (N base : ℕ) (cs : List Cmd) :
    ∀ o (A B : List Cmd), A.length = base + 2 * o → Q = A ++ genL N base cs o ++ B →
      ∀ (f : ℕ) (body : Cmd), cs[f]? = some body →
        ∃ o', (compL N base cs o)[f]? = some (comp N base body o' 0) ∧ Good Q N base body o' 0 := by
  induction cs with
  | nil => intro o A B _ _ f body h; simp at h
  | cons c cs ih =>
    intro o A B hA hQ f body hf
    simp only [genL, List.append_assoc] at hQ
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      exact ⟨o, by simp [compL], good_of_gen Q N base _ o 0 A _ hA (by rw [hQ, List.append_assoc])⟩
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨o', h1, h2⟩ := ih (o + cnt c) (A ++ gen N base c o 0) B
        (by rw [List.length_append, length_gen, hA]; ring) (by rw [hQ]; simp) f body hf
      exact ⟨o', by simpa [compL] using h1, h2⟩

theorem noLam_comp (N base : ℕ) (c : Cmd) : ∀ o dp, NoLam (comp N base c o dp) := by
  induction c with
  | seq c d ihc ihd => intro o dp; exact ⟨ihc _ _, ihd _ _⟩
  | ifLt x y c d ihc ihd => intro o dp; exact ⟨ihc _ _, ihd _ _⟩
  | forLoop i x c ih => intro o dp; exact ih _ _
  | lamLoop i c ih => intro o dp; exact ⟨trivial, trivial, ih _ _, trivial⟩
  | _ => intro o dp; trivial

theorem noLam_gen (N base : ℕ) (c : Cmd) : ∀ o dp, ∀ d ∈ gen N base c o dp, NoLam d := by
  induction c with
  | seq c d ihc ihd =>
    intro o dp e he; simp only [gen, List.mem_append] at he
    rcases he with he | he; exacts [ihc _ _ e he, ihd _ _ e he]
  | ifLt x y c d ihc ihd =>
    intro o dp e he; simp only [gen, List.mem_append] at he
    rcases he with he | he; exacts [ihc _ _ e he, ihd _ _ e he]
  | forLoop i x c ih => intro o dp e he; exact ih _ _ e he
  | lamLoop i c ih =>
    intro o dp e he
    simp only [gen, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | he
    · subst he; exact ⟨trivial, ⟨trivial, noLam_comp N base c _ _, trivial⟩, trivial⟩
    · subst he; exact ⟨trivial, trivial, trivial, trivial⟩
    · exact ih _ _ e he
  | _ => intro o dp e he; simp [gen] at he

theorem noLam_compL (N base : ℕ) (cs : List Cmd) : ∀ o, ∀ d ∈ compL N base cs o, NoLam d := by
  induction cs with
  | nil => intro o d hd; simp [compL] at hd
  | cons c cs ih =>
    intro o d hd
    simp only [compL, List.mem_cons] at hd
    rcases hd with hd | hd
    · subst hd; exact noLam_comp N base c _ _
    · exact ih _ d hd

theorem noLam_genL (N base : ℕ) (cs : List Cmd) : ∀ o, ∀ d ∈ genL N base cs o, NoLam d := by
  induction cs with
  | nil => intro o d hd; simp [genL] at hd
  | cons c cs ih =>
    intro o d hd
    simp only [genL, List.mem_append] at hd
    rcases hd with hd | hd
    · exact noLam_gen N base c _ _ d hd
    · exact ih _ d hd

end OMA.P_mo_108949

namespace OMA.P_mo_108949
open OMA.S_mo_108949

def wrapper (N f r : ℕ) : Cmd :=
  .seq (.copy N 0) (.call 0 f (callArgs N ((List.range r).map (· + 1))))

theorem w0_ok (N : ℕ) (α : Ordinal.{0}) : WOK N α (w0 N α) 0 := by
  refine ⟨by simp [w0], by simp [w0], fun d' _ => ?_⟩
  simp only [w0]; rw [if_neg (by simp only [Bv]; omega)]

theorem final : ∀ α κ : Ordinal.{0}, IsLeast {κ' : Ordinal.{0} | α < κ' ∧ Admissible κ'} κ →
      ∀ (r : ℕ) (F : (Fin r → Ordinal.{0}) → Ordinal.{0}),
        (∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) → F x < κ) →
        (∃ (P : List Cmd) (f : ℕ), ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
          Computes κ P f (List.ofFn x) (F x)) →
        ∃ (Q : List Cmd) (g : ℕ), (∀ c ∈ Q, NoLam c) ∧
          ∀ x : Fin r → Ordinal.{0}, (∀ i, x i < κ) →
            Computes 0 Q g (α :: List.ofFn x) (F x) := by
  intro α κ hκ r F _ hex0
  obtain ⟨P, f, hPF⟩ := hex0
  obtain ⟨N, hNdef⟩ : ∃ N, N = r + 1 + (P.map mv).sum := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hrN : r < N := by omega
  have hWf : ∀ body ∈ P, Wf N body := fun body hb => wf_mv body N (by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := mv) hb); omega)
  obtain ⟨base, hbase⟩ : ∃ base, base = P.length + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = compL N base P 0 ++ [wrapper N f r] ++ genL N base P 0 := ⟨_, rfl⟩
  have hP' : ∀ (g : ℕ) (body : Cmd), P[g]? = some body →
      Wf N body ∧ ∃ o', Q[g]? = some (comp N base body o' 0) ∧ Good Q N base body o' 0 := by
    intro g body hg
    refine ⟨hWf body (List.mem_of_getElem? hg), ?_⟩
    obtain ⟨o', h1, h2⟩ := good_of_genL Q N base P 0 (compL N base P 0 ++ [wrapper N f r]) []
      (by simp [length_compL, hbase]) (by simp [hQ]) g body hg
    refine ⟨o', ?_, h2⟩
    have hlt : g < (compL N base P 0).length := by
      rw [length_compL]; exact (List.getElem?_eq_some_iff.1 hg).1
    rw [hQ, List.append_assoc, List.getElem?_append_left hlt]
    exact h1
  refine ⟨Q, P.length, ?_, ?_⟩
  · intro c hc
    rw [hQ] at hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact noLam_compL N base P 0 c hc
    · subst hc; exact ⟨trivial, trivial⟩
    · exact noLam_genL N base P 0 c hc
  · intro x hx
    obtain ⟨body, τ, b, hbody, hex, hτ⟩ := hPF x hx
    obtain ⟨hwf, o', hQf, hg⟩ := hP' f body hbody
    have hs := sim (κ := κ) (α := α) (base := base) hN0 (fun θ hθ => bound_nat α κ hκ θ hθ) hP'
      hex o' 0 (w0 N α) hwf hg (w0_ok N α)
    obtain ⟨σw, hσwdef⟩ : ∃ σw, σw = Function.update (initState (α :: List.ofFn x)) N α :=
      ⟨_, rfl⟩
    have hσw : glue N σw σw = σw := by
      funext v; simp only [glue]; split_ifs <;> rfl
    have hlen : (α :: List.ofFn x).length = r + 1 := by simp
    have hok : WOK N α σw 0 := by
      refine ⟨by rw [hσwdef, Function.update_self], ?_, ?_⟩
      · rw [hσwdef, Function.update_of_ne (by omega)]
        simp only [initState]
        rw [List.getD_eq_default (hn := by rw [hlen]; omega)]
      · intro d' _
        rw [hσwdef, Function.update_of_ne (by simp only [Bv]; omega)]
        simp only [initState]
        rw [List.getD_eq_default (hn := by rw [hlen]; simp only [Bv]; omega)]
    have hargs : ((List.range r).map (· + 1)).map σw = List.ofFn x := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hk : k < r := by simpa using h1
        rw [hσwdef, Function.update_of_ne (by omega)]
        simp only [initState, List.getD_cons_succ]
        rw [List.getD_eq_getElem (hn := by simpa using hk)]
        simp
    have hfr := frame_call (σ := σw) hok (args := (List.range r).map (· + 1)) (by simp; omega)
      (by intro a ha; simp at ha; omega)
    rw [hσw, hargs] at hfr
    have hcopy : atomStep (.copy N 0) (initState (α :: List.ofFn x)) = some σw := by
      simp [atomStep, hσwdef, initState]
    refine ⟨wrapper N f r, _, false, ?_,
      Exec.seqNormal (Exec.atom hcopy) (Exec.call hQf (by rw [hfr]; exact hs)), ?_⟩
    · rw [hQ, List.append_assoc, List.getElem?_append_right (by rw [length_compL])]
      simp [length_compL]
    · simp only [Function.update_self]
      rw [glue_lt hN0, hτ]

end OMA.P_mo_108949

theorem OMA.solution : type_of% @OMA.S_mo_108949.main := OMA.P_mo_108949.final
