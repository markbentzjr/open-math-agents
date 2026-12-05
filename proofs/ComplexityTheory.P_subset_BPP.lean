import FormalConjectures.Millennium.PvsNP

open Turing Computability ComplexityTheory

namespace OMAPBPP

def RIn {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) :=
  let ⟨n₁, l₁, e₁⟩ := h₁; let ⟨n₂, l₂, e₂⟩ := h₂
  ⟨n₂ + n₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

lemma ev_le (q : Polynomial ℕ) {a b} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add _ _ hp hq => simpa using add_le_add hp hq
  | monomial _ _ => simpa using Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

inductive Ph | p | r | m deriving DecidableEq

instance : Fintype Ph := ⟨{.p, .r, .m}, by rintro (_ | _ | _) <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ

def lS : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

def prg : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .inl l => lS M (M.m l)
  | .inr .p =>
    .pop (.inl false) (fun v o => (v.1, o)) <| .branch (·.2 == some true)
      (.pop (.inl false) (fun v o => (v.1, o)) <|
        .push (.inl true) (·.2.getD false) <| .goto fun _ => .inr .p)
      (.goto fun _ => .inr .r)
  | .inr .r =>
    .pop (.inl false) (fun v o => (v.1, o)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr .r) (.goto fun _ => .inr .m)
  | .inr .m =>
    .pop (.inl true) (fun v o => (v.1, o)) <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) <| .goto fun _ => .inr .m)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr .p, σ := M.σ × Option Bool, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prg M e }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i | .inl true => a | .inr k => S k

variable {M e}

@[simp] lemma u0 (i a : List Bool) (i' : List (G M (.inl false))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (.inl false) i' = mk M i' a S := by
  funext k; rcases k with (_ | _) | _ <;> simp [Function.update, mk]

@[simp] lemma u1 (i a : List Bool) (a' : List (G M (.inl true))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (.inl true) a' = mk M i a' S := by
  funext k; rcases k with (_ | _) | _ <;> simp [Function.update, mk]

@[simp] lemma ur (i a : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (G M (.inr k))) :
    Function.update (mk M i a S) (.inr k) v = mk M i a (Function.update S k v) := by
  funext k'; rcases k' with (_ | _) | k' <;> [simp [Function.update, mk]; simp [Function.update, mk]; skip]
  by_cases h : k' = k <;> subst_vars <;> simp [Function.update, mk, *]
def lC (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] [] c.stk⟩
def cf (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState, o), mk M i a S⟩

lemma sA (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lS M q) (v, none) (mk M [] [] S) = lC (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, TM2.stepAux, ur]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, TM2.stepAux]; exact ih _ _
  | branch f _ _ ih₁ ih₂ => simp only [lS, TM2.stepAux, ih₁, ih₂]; cases f v <;> rfl
  | goto | halt => rfl

lemma it_l (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC := by
  refine ((Function.Semiconj.iterate_right ?_ n) o).symm
  rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (M.m l) v S).symm]

lemma st1 (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) {d : (N M e).Cfg}
    (h : TM2.stepAux (prg M e (.inr l)) (M.initialState, o) (mk M i a S) = d) :
    RIn (N M e).step (cf l o i a S) (some d) 1 := ⟨1, le_rfl, congrArg some h⟩

lemma p_run (s r a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cf .p o (BitstringEncoding.delimit s ++ r) a S)
      (some (cf .r (some false) r (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st1 .p o _ a S (by simp [prg, TM2.stepAux, mk, cf]; rfl)
  | cons c s ih =>
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using
      (st1 .p o _ a S (by simp [prg, TM2.stepAux, mk, cf]; rfl)).tr (ih (c :: a) (some c))

lemma r_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cf .r o t a S) (some (cf .m none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact st1 .r o [] a S (by simp [prg, TM2.stepAux, mk, cf]; rfl)
  | cons b t ih =>
    simpa [Nat.add_comm] using (st1 .r o (b :: t) a S (by simp [prg, TM2.stepAux, mk, cf]; rfl)).tr (ih (some b))

lemma m_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cf .m o [] a S)
      (some (lC ⟨some M.main, M.initialState, Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil => simpa using st1 .m o [] [] S (by simp [prg, TM2.stepAux, mk, lC]; rfl)
  | cons c a ih =>
    have := (st1 .m o [] (c :: a) S (by simp [prg, TM2.stepAux, mk, cf]; rfl)).tr (ih (some c) _)
    simpa [Function.update_idem, List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma hhl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC, haltList]; congr 1; funext k; rcases k with (_ | _) | k <;> [rfl; rfl; skip]
  by_cases h : k = M.k₁
  · subst h; simp only [mk]; split <;> [split <;> [rfl; contradiction]; contradiction]
  · simp only [mk, dif_neg h]; split
    · rename_i heq; exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ M.K) = .inr M.k₁)) h
    · rfl

end OMAPBPP

open OMAPBPP in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N M.tm M.inputAlphabet, inputAlphabet := Equiv.refl Bool,
    outputAlphabet := M.outputAlphabet, time := Polynomial.X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := BitstringEncoding.bitEncode p.1
  let t := BitstringEncoding.bitEncode p.2
  let E := (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode p
  have he : E = BitstringEncoding.delimit s ++ t := rfl
  have hi : initList (N M.tm M.inputAlphabet) (BitstringEncoding.delimit s ++ t) =
      cf .p none (BitstringEncoding.delimit s ++ t) [] (fun _ => []) := by
    simp only [initList, cf]; congr 1; funext k; rcases k with (_ | _) | _ <;> rfl
  have hM : lC (e := M.inputAlphabet) ⟨some M.tm.main, M.tm.initialState,
      Function.update (fun _ => []) M.tm.k₀ (s.map M.inputAlphabet.symm)⟩ =
      lC (e := M.inputAlphabet) (initList M.tm (s.map M.inputAlphabet.invFun)) := by
    simp only [initList]; congr 3; funext k; by_cases h : k = M.tm.k₀ <;> subst_vars <;> simp [Function.update, *]
  have h4 : RIn (N M.tm M.inputAlphabet).step
      (lC (initList M.tm (s.map M.inputAlphabet.invFun)))
      (some (haltList (N M.tm M.inputAlphabet)
        ((BitstringEncoding.toEncoding (α := Bool)).encode (L p.1) |>.map M.outputAlphabet.invFun)))
      (M.time.eval s.length) := by
    obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
    refine ⟨k, hkl, ?_⟩
    have := it_l (M := M.tm) (e := M.inputAlphabet) k (some (initList M.tm (s.map M.inputAlphabet.invFun)))
    change (flip bind (N M.tm M.inputAlphabet).step)^[k] (Option.map lC (some _)) = _
    rw [this]; exact (congrArg (Option.map lC) hk).trans (congrArg some (hhl _))
  have h1 := p_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
  have h2 := r_run (M := M.tm) (e := M.inputAlphabet) t s.reverse (some false) (fun _ => [])
  have h3 := m_run (M := M.tm) (e := M.inputAlphabet) s.reverse none (fun _ => [])
  simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at h1 h2 h3
  rw [hM] at h3
  have hrun := hi ▸ ((h1.tr h2).tr h3).tr h4
  have hn : E.length = 2 * s.length + 1 + t.length := by rw [he]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval E.length := by
    rw [hn]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := ev_le M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega); omega
  change TM2OutputsInTime (N M.tm M.inputAlphabet) (List.map id E) _ _
  erw [List.map_id, he]
  exact Classical.choice (let ⟨n, hle, h⟩ := hrun; ⟨⟨⟨n, h⟩, hle.trans hb⟩⟩)
