import OMAReductions.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, lean/OAI/Computability/TypeSystem, Apache-2.0. -/

namespace OMA
namespace S_wpc_barendregt_geuvers_klop
universe u



namespace Expr

variable {S : Type u}

@[simp] theorem liftRen_zero (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl
@[simp] theorem liftRen_succ (ρ : Nat → Nat) (n : Nat) :
    liftRen ρ (n + 1) = ρ n + 1 := rfl

@[simp] theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

theorem liftRen_comp (ρ τ : Nat → Nat) : liftRen (ρ ∘ τ) = liftRen ρ ∘ liftRen τ := by
  funext n
  cases n <;> rfl

@[simp] theorem rename_id (M : Expr S) : rename id M = M := by
  induction M with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp [rename, ihf, iha]
  | lam A b ihA ihb => simp [rename, ihA, ihb]
  | pi A B ihA ihB => simp [rename, ihA, ihB]

theorem rename_comp (M : Expr S) (ρ τ : Nat → Nat) :
    rename ρ (rename τ M) = rename (ρ ∘ τ) M := by
  induction M generalizing ρ τ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [rename, ihf, iha]
  | lam A b ihA ihb => simp only [rename, ihA, ihb, liftRen_comp]
  | pi A B ihA ihB => simp only [rename, ihA, ihB, liftRen_comp]

@[simp] theorem liftSub_zero (σ : Nat → Expr S) : liftSub σ 0 = var 0 := rfl
@[simp] theorem liftSub_succ (σ : Nat → Expr S) (n : Nat) :
    liftSub σ (n + 1) = rename Nat.succ (σ n) := rfl

@[simp] theorem liftSub_var : liftSub (var : Nat → Expr S) = var := by
  funext n
  cases n <;> rfl

@[simp] theorem subst_var (M : Expr S) : subst var M = M := by
  induction M with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp [subst, ihf, iha]
  | lam A b ihA ihb => simp [subst, ihA, ihb]
  | pi A B ihA ihB => simp [subst, ihA, ihB]

theorem subst_rename (M : Expr S) (σ : Nat → Expr S) (ρ : Nat → Nat) :
    subst σ (rename ρ M) = subst (σ ∘ ρ) M := by
  have hlift : ∀ (σ : Nat → Expr S) (ρ : Nat → Nat),
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ) := by
    intro σ ρ
    funext n
    cases n <;> rfl
  induction M generalizing σ ρ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | lam A b ihA ihb => simp only [rename, subst, ihA, ihb, hlift]
  | pi A B ihA ihB => simp only [rename, subst, ihA, ihB, hlift]

theorem rename_subst (M : Expr S) (ρ : Nat → Nat) (σ : Nat → Expr S) :
    rename ρ (subst σ M) = subst (fun n => rename ρ (σ n)) M := by
  have hlift : ∀ (ρ : Nat → Nat) (σ : Nat → Expr S),
      (fun n => rename (liftRen ρ) (liftSub σ n)) =
        liftSub (fun n => rename ρ (σ n)) := by
    intro ρ σ
    funext n
    cases n with
    | zero => rfl
    | succ n =>
        simp only [liftSub_succ, rename_comp]
        rfl
  induction M generalizing ρ σ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [subst, rename, ihf, iha]
  | lam A b ihA ihb => simp only [subst, rename, ihA, ihb, hlift]
  | pi A B ihA ihB => simp only [subst, rename, ihA, ihB, hlift]

theorem subst_subst (M : Expr S) (σ τ : Nat → Expr S) :
    subst σ (subst τ M) = subst (fun n => subst σ (τ n)) M := by
  have hlift : ∀ (σ τ : Nat → Expr S),
      (fun n => subst (liftSub σ) (liftSub τ n)) =
        liftSub (fun n => subst σ (τ n)) := by
    intro σ τ
    funext n
    cases n with
    | zero => rfl
    | succ n =>
        simp only [liftSub_succ, subst_rename, rename_subst]
        rfl
  induction M generalizing σ τ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | lam A b ihA ihb => simp only [subst, ihA, ihb, hlift]
  | pi A B ihA ihB => simp only [subst, ihA, ihB, hlift]

theorem instantiate_rename (b a : Expr S) (ρ : Nat → Nat) :
    (b.rename (liftRen ρ)).instantiate (a.rename ρ) = (b.instantiate a).rename ρ := by
  simp only [instantiate, subst_rename, rename_subst]
  congr 1
  funext n
  cases n <;> rfl

theorem instantiate_subst (b a : Expr S) (σ : Nat → Expr S) :
    (b.subst (liftSub σ)).instantiate (a.subst σ) = (b.instantiate a).subst σ := by
  simp only [instantiate, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [liftSub_succ, subst_rename]
      exact subst_var (σ n)

end Expr

namespace Beta

variable {S : Type u} {M N : Expr S}

theorem rename (h : Beta M N) (ρ : Nat → Nat) : Beta (M.rename ρ) (N.rename ρ) := by
  induction h generalizing ρ with
  | head A b a =>
      simpa only [Expr.rename, ← Expr.instantiate_rename] using
        (Beta.head (A.rename ρ) (b.rename (Expr.liftRen ρ)) (a.rename ρ))
  | app_left _ ih => exact .app_left (ih ρ)
  | app_right _ ih => exact .app_right (ih ρ)
  | lam_domain _ ih => exact .lam_domain (ih ρ)
  | lam_body _ ih => exact .lam_body (ih (Expr.liftRen ρ))
  | pi_domain _ ih => exact .pi_domain (ih ρ)
  | pi_body _ ih => exact .pi_body (ih (Expr.liftRen ρ))

theorem subst (h : Beta M N) (σ : Nat → Expr S) : Beta (M.subst σ) (N.subst σ) := by
  induction h generalizing σ with
  | head A b a =>
      simpa only [Expr.subst, ← Expr.instantiate_subst] using
        (Beta.head (A.subst σ) (b.subst (Expr.liftSub σ)) (a.subst σ))
  | app_left _ ih => exact .app_left (ih σ)
  | app_right _ ih => exact .app_right (ih σ)
  | lam_domain _ ih => exact .lam_domain (ih σ)
  | lam_body _ ih => exact .lam_body (ih (Expr.liftSub σ))
  | pi_domain _ ih => exact .pi_domain (ih σ)
  | pi_body _ ih => exact .pi_body (ih (Expr.liftSub σ))

end Beta

end S_wpc_barendregt_geuvers_klop

end OMA



namespace OMA

namespace S_wpc_barendregt_geuvers_klop

universe u

/-- Parallel reduction is used only to establish the beta metatheory. -/
inductive Parallel {S : Type u} : Expr S → Expr S → Prop
  | var (n) : Parallel (.var n) (.var n)
  | sort (s) : Parallel (.sort s) (.sort s)
  | app {f f' a a'} : Parallel f f' → Parallel a a' →
      Parallel (.app f a) (.app f' a')
  | lam {A A' b b'} : Parallel A A' → Parallel b b' →
      Parallel (.lam A b) (.lam A' b')
  | pi {A A' B B'} : Parallel A A' → Parallel B B' →
      Parallel (.pi A B) (.pi A' B')
  | head {b b' a a'} (A) : Parallel b b' → Parallel a a' →
      Parallel (.app (.lam A b) a) (b'.instantiate a')

namespace Parallel

variable {S : Type u} {M N : Expr S}

theorem refl (M : Expr S) : Parallel M M := by
  induction M with
  | var n => exact .var n
  | sort s => exact .sort s
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB

theorem of_beta (h : Beta M N) : Parallel M N := by
  induction h with
  | head A b a => exact .head A (refl b) (refl a)
  | app_left _ ih => exact .app ih (refl _)
  | app_right _ ih => exact .app (refl _) ih
  | lam_domain _ ih => exact .lam ih (refl _)
  | lam_body _ ih => exact .lam (refl _) ih
  | pi_domain _ ih => exact .pi ih (refl _)
  | pi_body _ ih => exact .pi (refl _) ih

theorem rename (h : Parallel M N) (ρ : Nat → Nat) :
    Parallel (M.rename ρ) (N.rename ρ) := by
  induction h generalizing ρ with
  | var n => exact .var _
  | sort s => exact .sort _
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam _ _ ihA ihb => exact .lam (ihA ρ) (ihb (Expr.liftRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (Expr.liftRen ρ))
  | head A _ _ ihb iha =>
      simpa only [Expr.rename, ← Expr.instantiate_rename] using
        (Parallel.head (A.rename ρ) (ihb (Expr.liftRen ρ)) (iha ρ))

theorem subst (h : Parallel M N) (σ τ : Nat → Expr S)
    (hστ : ∀ n, Parallel (σ n) (τ n)) : Parallel (M.subst σ) (N.subst τ) := by
  have hlift (σ τ : Nat → Expr S) (hστ : ∀ n, Parallel (σ n) (τ n)) :
      ∀ n, Parallel (Expr.liftSub σ n) (Expr.liftSub τ n) := by
    intro n
    cases n with
    | zero => exact .var 0
    | succ n => exact (hστ n).rename Nat.succ
  induction h generalizing σ τ with
  | var n => exact hστ n
  | sort s => exact .sort s
  | app _ _ ihf iha => exact .app (ihf σ τ hστ) (iha σ τ hστ)
  | lam _ _ ihA ihb => exact .lam (ihA σ τ hστ) (ihb _ _ (hlift σ τ hστ))
  | pi _ _ ihA ihB => exact .pi (ihA σ τ hστ) (ihB _ _ (hlift σ τ hστ))
  | head A _ _ ihb iha =>
      simpa only [Expr.subst, ← Expr.instantiate_subst] using
        (Parallel.head (A.subst σ) (ihb _ _ (hlift σ τ hστ)) (iha σ τ hστ))

theorem instantiate {b b' a a' : Expr S} (hb : Parallel b b') (ha : Parallel a a') :
    Parallel (b.instantiate a) (b'.instantiate a') := by
  apply hb.subst
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact .var n

end Parallel

namespace Expr

variable {S : Type u}

/-- Takahashi's complete development, including type annotations. -/
def develop : Expr S → Expr S
  | var n => var n
  | sort s => sort s
  | app (lam _ b) a => (develop b).instantiate (develop a)
  | app f a => app (develop f) (develop a)
  | lam A b => lam (develop A) (develop b)
  | pi A B => pi (develop A) (develop B)

end Expr

namespace Parallel

variable {S : Type u} {M N : Expr S}

theorem triangle (h : Parallel M N) : Parallel N M.develop := by
  induction h with
  | var n => exact .var n
  | sort s => exact .sort s
  | @app f f' a a' hf ha ihf iha =>
      cases f with
      | var n => exact .app ihf iha
      | sort s => exact .app ihf iha
      | app f b => exact .app ihf iha
      | pi A B => exact .app ihf iha
      | lam A b =>
          cases hf with
          | lam hA hb =>
              cases ihf with
              | lam ihA ihb => exact .head _ ihb iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | head A _ _ ihb iha => exact ihb.instantiate iha

theorem diamond {a b c : Expr S} (hab : Parallel a b) (hac : Parallel a c) :
    ∃ d, Parallel b d ∧ Parallel c d := ⟨a.develop, hab.triangle, hac.triangle⟩

end Parallel

abbrev Reduces {S : Type u} := Relation.ReflTransGen (@Beta S)

namespace Reduces

variable {S : Type u} {f f' a a' A A' b b' : Expr S}

theorem app (hf : Reduces f f') (ha : Reduces a a') :
    Reduces (.app f a) (.app f' a') := by
  exact (hf.lift (fun x => Expr.app x a) (fun _ _ h => Beta.app_left h)).trans
    (ha.lift (fun x => Expr.app f' x) (fun _ _ h => Beta.app_right h))

theorem lam (hA : Reduces A A') (hb : Reduces b b') :
    Reduces (.lam A b) (.lam A' b') := by
  exact (hA.lift (fun x => Expr.lam x b) (fun _ _ h => Beta.lam_domain h)).trans
    (hb.lift (fun x => Expr.lam A' x) (fun _ _ h => Beta.lam_body h))

theorem pi (hA : Reduces A A') (hb : Reduces b b') :
    Reduces (.pi A b) (.pi A' b') := by
  exact (hA.lift (fun x => Expr.pi x b) (fun _ _ h => Beta.pi_domain h)).trans
    (hb.lift (fun x => Expr.pi A' x) (fun _ _ h => Beta.pi_body h))

theorem rename {M N : Expr S} (h : Reduces M N) (ρ : Nat → Nat) :
    Reduces (M.rename ρ) (N.rename ρ) := h.lift _ (fun _ _ h => h.rename ρ)

theorem subst {M N : Expr S} (h : Reduces M N) (σ : Nat → Expr S) :
    Reduces (M.subst σ) (N.subst σ) := h.lift _ (fun _ _ h => h.subst σ)

end Reduces

namespace Parallel

variable {S : Type u} {M N : Expr S}

theorem reduces (h : Parallel M N) : Reduces M N := by
  induction h with
  | var n => exact .refl
  | sort s => exact .refl
  | app _ _ ihf iha => exact Reduces.app ihf iha
  | lam _ _ ihA ihb => exact Reduces.lam ihA ihb
  | pi _ _ ihA ihB => exact Reduces.pi ihA ihB
  | head A _ _ ihb iha =>
      exact (Reduces.app (Reduces.lam .refl ihb) iha).tail (.head _ _ _)

theorem rtc_reduces {M N : Expr S} (h : Relation.ReflTransGen Parallel M N) :
    Reduces M N := Relation.reflTransGen_closed (fun _ _ h => h.reduces) _ _ h

end Parallel

namespace Reduces

variable {S : Type u} {M N : Expr S}

theorem parallel (h : Reduces M N) : Relation.ReflTransGen Parallel M N :=
  Relation.ReflTransGen.mono (fun _ _ h => Parallel.of_beta h) _ _ h

theorem confluent {a b c : Expr S} (hab : Reduces a b) (hac : Reduces a c) :
    Relation.Join Reduces b c := by
  have hd : ∀ a b c : Expr S, Parallel a b → Parallel a c →
      ∃ d, Relation.ReflGen Parallel b d ∧ Relation.ReflTransGen Parallel c d := by
    intro a b c hab hac
    obtain ⟨d, hb, hc⟩ := Parallel.diamond hab hac
    exact ⟨d, .single hb, .single hc⟩
  obtain ⟨d, hb, hc⟩ := Relation.church_rosser hd hab.parallel hac.parallel
  exact ⟨d, Parallel.rtc_reduces hb, Parallel.rtc_reduces hc⟩

end Reduces

namespace Converts

variable {S : Type u} {M N : Expr S}

theorem join (h : Converts M N) : Relation.Join Reduces M N := by
  induction h with
  | rel a b h => exact ⟨b, .single h, .refl⟩
  | refl a => exact ⟨a, .refl, .refl⟩
  | symm a b _ ih =>
      obtain ⟨c, ha, hb⟩ := ih
      exact ⟨c, hb, ha⟩
  | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨d, ha, hb⟩ := ih₁
      obtain ⟨e, hb', hc⟩ := ih₂
      obtain ⟨f, hd, he⟩ := Reduces.confluent hb hb'
      exact ⟨f, ha.trans hd, hc.trans he⟩

end Converts

namespace Normal

variable {S : Type u} {M N : Expr S}

theorem reduces_eq (hM : Normal M) (h : Reduces M N) : M = N := by
  induction h with
  | refl => rfl
  | @tail N N' _ h ih => exact False.elim (hM N' (ih ▸ h))

theorem eq_of_converts (hM : Normal M) (hN : Normal N) (h : Converts M N) : M = N := by
  obtain ⟨K, hMK, hNK⟩ := h.join
  exact (hM.reduces_eq hMK).trans (hN.reduces_eq hNK).symm

end Normal

namespace Reduces

variable {S : Type u} {A B N : Expr S}

theorem pi_inv (h : Reduces (.pi A B) N) :
    ∃ A' B', N = .pi A' B' ∧ Reduces A A' ∧ Reduces B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ h ih =>
      obtain ⟨A', B', rfl, hA, hB⟩ := ih
      cases h with
      | pi_domain h => exact ⟨_, _, rfl, hA.tail h, hB⟩
      | pi_body h => exact ⟨_, _, rfl, hA, hB.tail h⟩

theorem converts {M N : Expr S} (h : Reduces M N) : Converts M N :=
  Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h

end Reduces

namespace Converts

variable {S : Type u}

theorem product_compatibility {A B A' B' : Expr S}
    (h : Converts (.pi A B) (.pi A' B')) : Converts A A' ∧ Converts B B' := by
  obtain ⟨T, hT, hT'⟩ := h.join
  obtain ⟨D, E, hDE, hA, hB⟩ := hT.pi_inv
  obtain ⟨D', E', hDE', hA', hB'⟩ := hT'.pi_inv
  have heq := Expr.pi.inj (hDE.symm.trans hDE')
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨.trans _ _ _ hA.converts (.symm _ _ hA'.converts),
    .trans _ _ _ hB.converts (.symm _ _ hB'.converts)⟩

end Converts



namespace StronglyNormalizing

variable {S : Type u} {M N : Expr S}

theorem step (hM : StronglyNormalizing M) (h : Beta M N) : StronglyNormalizing N :=
  hM.inv h

theorem reduces (hM : StronglyNormalizing M) (h : Reduces M N) : StronglyNormalizing N := by
  induction h with
  | refl => exact hM
  | tail _ h ih => exact ih.step h

/-- SN of an image reflects along any map preserving individual reduction steps. -/
theorem of_map {f : Expr S → Expr S}
    (hf : ∀ {M N}, Beta M N → Beta (f M) (f N)) {M : Expr S}
    (h : StronglyNormalizing (f M)) : StronglyNormalizing M := by
  have aux : ∀ N, StronglyNormalizing N → ∀ M, f M = N → StronglyNormalizing M := by
    intro N hN
    induction hN with
    | intro N _ ih =>
        intro M heq
        apply Acc.intro
        intro M' hM
        exact ih (f M') (heq ▸ hf hM) M' rfl
  exact aux _ h M rfl

theorem app_left {f a : Expr S} (h : StronglyNormalizing (.app f a)) :
    StronglyNormalizing f := of_map (fun h => Beta.app_left h) h

theorem app_right {f a : Expr S} (h : StronglyNormalizing (.app f a)) :
    StronglyNormalizing a := of_map (fun h => Beta.app_right h) h

theorem lam_domain {A b : Expr S} (h : StronglyNormalizing (.lam A b)) :
    StronglyNormalizing A := of_map (fun h => Beta.lam_domain h) h

theorem lam_body {A b : Expr S} (h : StronglyNormalizing (.lam A b)) :
    StronglyNormalizing b := of_map (fun h => Beta.lam_body h) h

theorem pi_domain {A B : Expr S} (h : StronglyNormalizing (.pi A B)) :
    StronglyNormalizing A := of_map (fun h => Beta.pi_domain h) h

theorem pi_body {A B : Expr S} (h : StronglyNormalizing (.pi A B)) :
    StronglyNormalizing B := of_map (fun h => Beta.pi_body h) h

theorem of_subst (σ : Nat → Expr S) (h : StronglyNormalizing (M.subst σ)) :
    StronglyNormalizing M := of_map (fun h => h.subst σ) h

theorem of_rename (ρ : Nat → Nat) (h : StronglyNormalizing (M.rename ρ)) :
    StronglyNormalizing M := of_map (fun h => h.rename ρ) h

theorem lam {A b : Expr S} (hA : StronglyNormalizing A) (hb : StronglyNormalizing b) :
    StronglyNormalizing (.lam A b) := by
  induction hA generalizing b with
  | intro A hA ihA =>
      induction hb with
      | intro b hb ihb =>
          apply Acc.intro
          intro N hN
          cases hN with
          | lam_domain h => exact ihA _ h (Acc.intro _ hb)
          | lam_body h => exact ihb _ h

theorem pi {A B : Expr S} (hA : StronglyNormalizing A) (hB : StronglyNormalizing B) :
    StronglyNormalizing (.pi A B) := by
  induction hA generalizing B with
  | intro A hA ihA =>
      induction hB with
      | intro B hB ihB =>
          apply Acc.intro
          intro N hN
          cases hN with
          | pi_domain h => exact ihA _ h (Acc.intro _ hB)
          | pi_body h => exact ihB _ h

end StronglyNormalizing

namespace Expr

variable {S : Type u}

def apps (f : Expr S) : List (Expr S) → Expr S
  | [] => f
  | a :: as => apps (.app f a) as

@[simp] theorem apps_nil (f : Expr S) : apps f [] = f := rfl
@[simp] theorem apps_cons (f a : Expr S) (as : List (Expr S)) :
    apps f (a :: as) = apps (.app f a) as := rfl

theorem apps_append (f : Expr S) (as bs : List (Expr S)) :
    apps f (as ++ bs) = apps (apps f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

end Expr

/-- Exactly one reduction step in one term of an argument list. -/
inductive ArgsStep {S : Type u} : List (Expr S) → List (Expr S) → Prop
  | head {a a' as} : Beta a a' → ArgsStep (a :: as) (a' :: as)
  | tail {a as as'} : ArgsStep as as' → ArgsStep (a :: as) (a :: as')

def StronglyNormalizingArgs {S : Type u} (as : List (Expr S)) : Prop :=
  Acc (fun bs as => ArgsStep as bs) as

namespace Beta

variable {S : Type u} {f f' : Expr S}

theorem apps (h : Beta f f') (as : List (Expr S)) :
    Beta (f.apps as) (f'.apps as) := by
  induction as generalizing f f' with
  | nil => exact h
  | cons a as ih => exact ih (.app_left h)

/-- If the head is not a lambda, a spine step comes from its head or an argument. -/
theorem apps_inv {as : List (Expr S)} {N : Expr S}
    (hf : ∀ A b, f ≠ .lam A b) (h : Beta (f.apps as) N) :
    (∃ f', Beta f f' ∧ N = f'.apps as) ∨
    (∃ as', ArgsStep as as' ∧ N = f.apps as') := by
  induction as generalizing f N with
  | nil => exact .inl ⟨N, h, rfl⟩
  | cons a as ih =>
      obtain ⟨g, hg, rfl⟩ | ⟨as', has, rfl⟩ :=
        ih (f := .app f a) (by intro A b heq; cases heq) h
      · cases hg with
        | head A b a => exact False.elim (hf A b rfl)
        | app_left hg => exact .inl ⟨_, hg, rfl⟩
        | app_right hg => exact .inr ⟨_, .head hg, rfl⟩
      · exact .inr ⟨_, .tail has, rfl⟩

end Beta

namespace ArgsStep

variable {S : Type u} {as bs : List (Expr S)}

theorem apps (h : ArgsStep as bs) (f : Expr S) : Beta (f.apps as) (f.apps bs) := by
  induction h generalizing f with
  | head h => exact (Beta.app_right h).apps _
  | tail h ih => exact ih (.app f _)

end ArgsStep

namespace Reduces

variable {S : Type u} {f f' : Expr S}

theorem apps (h : Reduces f f') (as : List (Expr S)) :
    Reduces (f.apps as) (f'.apps as) := h.lift _ (fun _ _ h => h.apps as)

end Reduces

namespace StronglyNormalizingArgs

variable {S : Type u}

theorem nil : StronglyNormalizingArgs ([] : List (Expr S)) := by
  apply Acc.intro
  intro bs h
  cases h

theorem cons {a : Expr S} {as : List (Expr S)} (ha : StronglyNormalizing a)
    (has : StronglyNormalizingArgs as) : StronglyNormalizingArgs (a :: as) := by
  induction ha generalizing as with
  | intro a ha iha =>
      induction has with
      | intro as has ihas =>
          apply Acc.intro
          intro bs h
          cases h with
          | head h => exact iha _ h (Acc.intro _ has)
          | tail h => exact ihas _ h

theorem of_forall {as : List (Expr S)} (h : ∀ a ∈ as, StronglyNormalizing a) :
    StronglyNormalizingArgs as := by
  induction as with
  | nil => exact nil
  | cons a as ih =>
      exact cons (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem head {a : Expr S} {as : List (Expr S)}
    (h : StronglyNormalizingArgs (a :: as)) : StronglyNormalizing a :=
  Subrelation.accessible (fun h => ArgsStep.head h)
    (InvImage.accessible (fun a => a :: as) h)

theorem tail {a : Expr S} {as : List (Expr S)}
    (h : StronglyNormalizingArgs (a :: as)) : StronglyNormalizingArgs as :=
  Subrelation.accessible (fun h => ArgsStep.tail h)
    (InvImage.accessible (fun as => a :: as) h)

theorem of_mem {a : Expr S} {as : List (Expr S)}
    (h : StronglyNormalizingArgs as) (ha : a ∈ as) : StronglyNormalizing a := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.head
      · exact ih h.tail ha

end StronglyNormalizingArgs

namespace StronglyNormalizing

variable {S : Type u}

theorem apps_head {f : Expr S} {as : List (Expr S)}
    (h : StronglyNormalizing (f.apps as)) : StronglyNormalizing f :=
  of_map (fun h => h.apps as) h

theorem var_apps (n : Nat) {as : List (Expr S)} (has : StronglyNormalizingArgs as) :
    StronglyNormalizing ((Expr.var n : Expr S).apps as) := by
  induction has with
  | intro as has ih =>
      apply Acc.intro
      intro N hN
      obtain ⟨f, hf, rfl⟩ | ⟨bs, hbs, rfl⟩ :=
        hN.apps_inv (by intro A b heq; cases heq)
      · cases hf
      · exact ih _ hbs

/-- The source's head-expansion lemma, with any finite argument spine.
The proof uses nested accessibility induction, not a raised recursion budget
or an assumed maximal reduction height. -/
theorem head_expansion {A b a : Expr S} {as : List (Expr S)}
    (hA : StronglyNormalizing A) (hb : StronglyNormalizing b)
    (ha : StronglyNormalizing a) (has : StronglyNormalizingArgs as)
    (hc : StronglyNormalizing ((b.instantiate a).apps as)) :
    StronglyNormalizing ((Expr.app (.lam A b) a).apps as) := by
  induction hA generalizing b a as with
  | intro A hA ihA =>
      induction hb generalizing a as with
      | intro b hb ihb =>
          induction ha generalizing as with
          | intro a ha iha =>
              induction has with
              | intro as has ihas =>
                  apply Acc.intro
                  intro N hN
                  obtain ⟨f, hf, rfl⟩ | ⟨bs, hbs, rfl⟩ :=
                    hN.apps_inv (by intro D c heq; cases heq)
                  · cases hf with
                    | head => exact hc
                    | app_left hf =>
                        cases hf with
                        | lam_domain h =>
                            exact ihA _ h (Acc.intro _ hb) (Acc.intro _ ha)
                              (Acc.intro _ has) hc
                        | lam_body h =>
                            exact ihb _ h (Acc.intro _ ha) (Acc.intro _ has)
                              (hc.step ((h.subst (Expr.single a)).apps as))
                    | app_right h =>
                        exact iha _ h (Acc.intro _ has)
                          (hc.reduces ((Parallel.instantiate (Parallel.refl b)
                            (Parallel.of_beta h)).reduces.apps as))
                  · exact ihas _ hbs (hc.step (hbs.apps _))

end StronglyNormalizing

namespace Expr
variable {S : Type u}
/-- Only literal syntax descent, including both annotations. -/
inductive Child : Expr S → Expr S → Prop
  | app_left (f a) : Child f (.app f a)
  | app_right (f a) : Child a (.app f a)
  | lam_domain (D m) : Child D (.lam D m)
  | lam_body (D m) : Child m (.lam D m)
  | pi_domain (D E) : Child D (.pi D E)
  | pi_body (D E) : Child E (.pi D E)

inductive Subterm : Expr S → Expr S → Prop
  | refl (M) : Subterm M M
  | tail {M N L} : Subterm M N → Child N L → Subterm M L

namespace Child
variable {M N M' : Expr S}
theorem beta_lift (h : Child M N) (hr : Beta M M') :
    ∃ N', Beta N N' ∧ Child M' N' := by
  cases h with
  | app_left f a => exact ⟨_,.app_left hr,.app_left _ _⟩
  | app_right f a => exact ⟨_,.app_right hr,.app_right _ _⟩
  | lam_domain D m => exact ⟨_,.lam_domain hr,.lam_domain _ _⟩
  | lam_body D m => exact ⟨_,.lam_body hr,.lam_body _ _⟩
  | pi_domain D E => exact ⟨_,.pi_domain hr,.pi_domain _ _⟩
  | pi_body D E => exact ⟨_,.pi_body hr,.pi_body _ _⟩

theorem sn (h : Child M N) (hs : StronglyNormalizing N) : StronglyNormalizing M := by
  cases h with
  | app_left => exact hs.app_left
  | app_right => exact hs.app_right
  | lam_domain => exact hs.lam_domain
  | lam_body => exact hs.lam_body
  | pi_domain => exact hs.pi_domain
  | pi_body => exact hs.pi_body
end Child

namespace Subterm
variable {M N L M' : Expr S}
theorem trans (h : Subterm M N) (h' : Subterm N L) : Subterm M L := by
  induction h' with
  | refl => exact h
  | tail _ hc ih => exact .tail ih hc

theorem of_child (h : Child M N) : Subterm M N := .tail (.refl M) h

theorem beta_lift (h : Subterm M N) (hr : Beta M M') :
    ∃ N', Beta N N' ∧ Subterm M' N' := by
  induction h with
  | refl => exact ⟨_,hr,.refl _⟩
  | tail h hc ih =>
    obtain ⟨N',hr',hs'⟩ := ih
    obtain ⟨L',hr'',hc'⟩ := hc.beta_lift hr'
    exact ⟨L',hr'',.tail hs' hc'⟩

theorem sn (h : Subterm M N) (hs : StronglyNormalizing N) : StronglyNormalizing M := by
  induction h with
  | refl => exact hs
  | tail h hc ih => exact ih (hc.sn hs)
end Subterm
end Expr

namespace StronglyNormalizing
variable {S : Type u}
/-- The manuscript's simultaneous reduction-height/syntax-size induction,
proved directly from accessibility, without choosing a height or raising limits. -/
theorem induction_subterms {Q : Expr S → Prop}
    (step : ∀ M, StronglyNormalizing M → (∀ N, Beta M N → Q N) →
      (∀ N, Expr.Child N M → Q N) → Q M)
    {M : Expr S} (hs : StronglyNormalizing M) : Q M := by
  have aux : ∀ M : Expr S, StronglyNormalizing M → ∀ N, Expr.Subterm N M → Q N := by
    intro M hs
    induction hs with
    | intro M hred ih =>
      intro N
      have hreds (N : Expr S) (hNM : Expr.Subterm N M) : ∀ L, Beta N L → Q L := by
        intro L hr
        obtain ⟨M',hr',hLM'⟩ := hNM.beta_lift hr
        exact ih M' hr' L hLM'
      induction N with
      | var n =>
        intro hn
        exact step _ (hn.sn (.intro M hred)) (hreds _ hn) (fun _ hc => by cases hc)
      | sort s =>
        intro hn
        exact step _ (hn.sn (.intro M hred)) (hreds _ hn) (fun _ hc => by cases hc)
      | app f a ihf iha =>
        intro hn
        apply step _ (hn.sn (.intro M hred)) (hreds _ hn)
        intro L hc
        cases hc with
        | app_left => exact ihf ((Expr.Subterm.of_child (.app_left f a)).trans hn)
        | app_right => exact iha ((Expr.Subterm.of_child (.app_right f a)).trans hn)
      | lam D m ihD ihm =>
        intro hn
        apply step _ (hn.sn (.intro M hred)) (hreds _ hn)
        intro L hc
        cases hc with
        | lam_domain => exact ihD ((Expr.Subterm.of_child (.lam_domain D m)).trans hn)
        | lam_body => exact ihm ((Expr.Subterm.of_child (.lam_body D m)).trans hn)
      | pi D E ihD ihE =>
        intro hn
        apply step _ (hn.sn (.intro M hred)) (hreds _ hn)
        intro L hc
        cases hc with
        | pi_domain => exact ihD ((Expr.Subterm.of_child (.pi_domain D E)).trans hn)
        | pi_body => exact ihE ((Expr.Subterm.of_child (.pi_body D E)).trans hn)
  exact aux M hs M (.refl M)
/-- The child hypothesis can equivalently cover every proper syntactic part. -/
theorem induction_descendants {Q : Expr S → Prop}
    (step : ∀ M, StronglyNormalizing M → (∀ N, Beta M N → Q N) →
      (∀ N, (∃ K, Expr.Child K M ∧ Expr.Subterm N K) → Q N) → Q M)
    {M : Expr S} (hs : StronglyNormalizing M) : Q M := by
  have h : Q M ∧ ∀ N, Expr.Subterm N M → Q N := by
    apply induction_subterms (Q := fun M => Q M ∧ ∀ N, Expr.Subterm N M → Q N) _ hs
    intro M hM hr hc
    have hq : Q M := step M hM (fun N h => (hr N h).1) (by
      rintro N ⟨K,hK,hN⟩
      exact (hc K hK).2 N hN)
    refine ⟨hq, ?_⟩
    intro N hN
    cases hN with
    | refl => exact hq
    | tail hN hK => exact (hc _ hK).2 _ hN
  exact h.1
end StronglyNormalizing
end S_wpc_barendregt_geuvers_klop

end OMA



namespace OMA

namespace S_wpc_barendregt_geuvers_klop

universe u

/-- A declaration's type viewed in the full newest-first context. -/
inductive Lookup {S : Type u} : List (Expr S) → Nat → Expr S → Prop
  | zero (A Γ) : Lookup (A :: Γ) 0 (A.rename Nat.succ)
  | succ {Γ n A} (B) : Lookup Γ n A → Lookup (B :: Γ) (n + 1) (A.rename Nat.succ)

namespace HasType

variable {S : Type u} {P : Specification S}

theorem sort_of_valid {Γ : List (Expr S)} (hΓ : ValidContext P Γ)
    {s t : S} (hst : P.sortAxioms s t) : HasType P Γ (.sort s) (.sort t) := by
  induction hΓ with
  | nil => exact .ax hst
  | cons _ hA ih => exact .weaken ih hA

/-- Domain generation alone precedes substitution and does not need
any exchange or context-substitution theorem. -/
theorem product_domain {Γ : List (Expr S)} {M T : Expr S} (h : HasType P Γ M T) :
    ∀ A B, M = .pi A B → ∃ s, HasType P Γ A (.sort s) := by
  induction h with
  | ax h => intro A B heq; cases heq
  | var h ih => intro A B heq; cases heq
  | @weaken Γ M T C s hM hC ihM ihC =>
      intro A B heq
      cases M with
      | var n => cases heq
      | sort t => cases heq
      | app f a => cases heq
      | lam D b => cases heq
      | pi D E =>
          obtain ⟨rfl, rfl⟩ := Expr.pi.inj heq
          obtain ⟨t, ht⟩ := ihM D E rfl
          exact ⟨t, .weaken ht hC⟩
  | product hA hB hr ihA ihB =>
      intro A B heq
      cases heq
      exact ⟨_, hA⟩
  | abstraction hb hT ihb ihT => intro A B heq; cases heq
  | application hf ha ihf iha => intro A B heq; cases heq
  | conversion hM hB hconv ihM ihB => exact ihM

end HasType

namespace Converts

variable {S : Type u} {M N : Expr S}

theorem subst (h : Converts M N) (σ : Nat → Expr S) :
    Converts (M.subst σ) (N.subst σ) := by
  induction h with
  | rel a b h => exact .rel _ _ (h.subst σ)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem rename (h : Converts M N) (ρ : Nat → Nat) :
    Converts (M.rename ρ) (N.rename ρ) := by
  induction h with
  | rel a b h => exact .rel _ _ (h.rename ρ)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Converts

/-- A simultaneous substitution respects each declared variable's exact type.
This is a premise only of the substitution metatheorem, not of the main target. -/
def TypedSubstitution {S : Type u} (P : Specification S)
    (Γ Δ : List (Expr S)) (σ : Nat → Expr S) : Prop :=
  ∀ n A, Lookup Γ n A → HasType P Δ (σ n) (A.subst σ)

namespace TypedSubstitution

variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)}
    {σ : Nat → Expr S}

theorem tail {A : Expr S} (hσ : TypedSubstitution P (A :: Γ) Δ σ) :
    TypedSubstitution P Γ Δ (σ ∘ Nat.succ) := by
  intro n B hB
  have h := hσ (n + 1) (B.rename Nat.succ) (.succ A hB)
  simpa only [Expr.subst_rename, Function.comp_def] using h

theorem lift {A : Expr S} {s : S} (hσ : TypedSubstitution P Γ Δ σ)
    (hA : HasType P Δ (A.subst σ) (.sort s)) :
    TypedSubstitution P (A :: Γ) (A.subst σ :: Δ) (Expr.liftSub σ) := by
  intro n B hn
  cases hn with
  | zero =>
      have ht := HasType.var hA
      simpa only [Expr.liftSub_zero, Expr.subst_rename, Expr.rename_subst,
        Expr.liftSub_succ, Function.comp_def] using ht
  | succ C hn =>
      have ht := HasType.weaken (hσ _ _ hn) hA
      simpa only [Expr.liftSub_succ, Expr.rename_subst, Expr.subst_rename,
        Function.comp_def] using ht

end TypedSubstitution

namespace HasType

variable {S : Type u} {P : Specification S} {Γ : List (Expr S)} {M T : Expr S}

theorem subst (h : HasType P Γ M T) {Δ : List (Expr S)}
    (hΔ : ValidContext P Δ) (σ : Nat → Expr S) (hσ : TypedSubstitution P Γ Δ σ) :
    HasType P Δ (M.subst σ) (T.subst σ) := by
  induction h generalizing Δ σ with
  | ax h => exact sort_of_valid hΔ h
  | var h ih => exact hσ _ _ (.zero _ _)
  | weaken hM hA ihM ihA =>
      simpa only [Expr.subst_rename] using ihM hΔ (σ ∘ Nat.succ) hσ.tail
  | product hA hB hr ihA ihB =>
      have hA' := ihA hΔ σ hσ
      exact .product hA' (ihB (.cons hΔ hA') _ (hσ.lift hA')) hr
  | @abstraction Γ A b B s hb hprod ihb ihprod =>
      have hprod' := ihprod hΔ σ hσ
      obtain ⟨t, hA'⟩ := hprod'.product_domain _ _ rfl
      exact .abstraction (ihb (.cons hΔ hA') _ (hσ.lift hA')) hprod'
  | application hf ha ihf iha =>
      simpa only [Expr.subst, Expr.instantiate_subst] using
        (HasType.application (ihf hΔ σ hσ) (iha hΔ σ hσ))
  | conversion hM hB hconv ihM ihB =>
      exact .conversion (ihM hΔ σ hσ) (ihB hΔ σ hσ) (hconv.subst σ)

end HasType

namespace Expr

variable {S : Type u}

theorem subst_var_rename (M : Expr S) (ρ : Nat → Nat) :
    M.subst (var ∘ ρ) = M.rename ρ := by
  rw [← subst_rename, subst_var]

@[simp] theorem subst_lift_single (M a : Expr S) :
    (M.rename Nat.succ).subst (single a) = M := by
  rw [subst_rename]
  exact subst_var M

end Expr

namespace HasType

variable {S : Type u} {P : Specification S}

theorem lookup {Γ : List (Expr S)} (hΓ : ValidContext P Γ)
    {n : Nat} {A : Expr S} (hn : Lookup Γ n A) : HasType P Γ (.var n) A := by
  induction hΓ generalizing n A with
  | nil => cases hn
  | cons hΓ hB ih =>
      cases hn with
      | zero => exact .var hB
      | succ _ hn => exact .weaken (ih hn) hB

end HasType

namespace TypedSubstitution

variable {S : Type u} {P : Specification S}

theorem identity {Γ : List (Expr S)} (hΓ : ValidContext P Γ) :
    TypedSubstitution P Γ Γ Expr.var := by
  intro n A hn
  simpa only [Expr.subst_var] using HasType.lookup hΓ hn

theorem weaken {Γ : List (Expr S)} {A : Expr S} {s : S}
    (hA : HasType P Γ A (.sort s)) :
    TypedSubstitution P Γ (A :: Γ) (Expr.var ∘ Nat.succ) := by
  intro n B hn
  simpa only [Expr.subst_var_rename, Function.comp_apply, Expr.rename] using
    (HasType.weaken (HasType.lookup hA.valid hn) hA)

theorem single {Γ : List (Expr S)} {a A : Expr S} (ha : HasType P Γ a A) :
    TypedSubstitution P (A :: Γ) Γ (Expr.single a) := by
  intro n B hn
  cases hn with
  | zero => simpa only [Expr.single, Expr.subst_lift_single] using ha
  | succ _ hn =>
      simpa only [Expr.single, Expr.subst_lift_single] using HasType.lookup ha.valid hn

end TypedSubstitution

namespace HasType

section

variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)}

theorem rename {M A : Expr S} (h : HasType P Γ M A)
    (hΔ : ValidContext P Δ) (ρ : Nat → Nat)
    (hρ : ∀ n B, Lookup Γ n B → HasType P Δ (.var (ρ n)) (B.rename ρ)) :
    HasType P Δ (M.rename ρ) (A.rename ρ) := by
  have hσ : TypedSubstitution P Γ Δ (Expr.var ∘ ρ) := by
    intro n B hn
    simpa only [Expr.subst_var_rename, Function.comp_apply] using hρ n B hn
  simpa only [Expr.subst_var_rename] using h.subst hΔ (Expr.var ∘ ρ) hσ

theorem instantiate {A b B a : Expr S}
    (hb : HasType P (A :: Γ) b B) (ha : HasType P Γ a A) :
    HasType P Γ (b.instantiate a) (B.instantiate a) :=
  hb.subst ha.valid _ (TypedSubstitution.single ha)

theorem weaken_under {A D b B : Expr S} {s t : S}
    (hb : HasType P (A :: Γ) b B) (hA : HasType P Γ A (.sort s))
    (hD : HasType P Γ D (.sort t)) :
    HasType P (A.rename Nat.succ :: D :: Γ)
      (b.rename (Expr.liftRen Nat.succ)) (B.rename (Expr.liftRen Nat.succ)) := by
  have hA' : HasType P (D :: Γ) (A.subst (Expr.var ∘ Nat.succ)) (.sort s) := by
    simpa only [Expr.subst_var_rename, Expr.rename] using HasType.weaken hA hD
  have hσ := (TypedSubstitution.weaken hD).lift hA'
  have h := hb.subst (.cons (.cons hD.valid hD) hA') _ hσ
  have heq : Expr.liftSub (Expr.var ∘ Nat.succ : Nat → Expr S) =
      Expr.var ∘ Expr.liftRen Nat.succ := by
    funext n
    cases n <;> rfl
  simpa only [heq, Expr.subst_var_rename] using h

theorem context_head_conversion {A A' b B : Expr S} {s t : S}
    (hb : HasType P (A :: Γ) b B) (hA : HasType P Γ A (.sort s))
    (hA' : HasType P Γ A' (.sort t)) (hc : Converts A A') :
    HasType P (A' :: Γ) b B := by
  have hσ : TypedSubstitution P (A :: Γ) (A' :: Γ) Expr.var := by
    intro n D hn
    rw [Expr.subst_var]
    cases hn with
    | zero =>
        exact .conversion (.var hA') (.weaken hA hA')
          (.symm _ _ (hc.rename Nat.succ))
    | succ _ hn => exact .weaken (lookup hA.valid hn) hA'
  simpa only [Expr.subst_var] using hb.subst (.cons hA'.valid hA') _ hσ

end

variable {S : Type u} {P : Specification S}

/-- Generation is stated up to conversion, without any functionality premise. -/
def Generation (P : Specification S) (Γ : List (Expr S))
    (M T : Expr S) : Prop :=
  match M with
  | .var n => ∃ A, Lookup Γ n A ∧ Converts T A
  | .sort s => ∃ t, P.sortAxioms s t ∧ Converts T (.sort t)
  | .app f a => ∃ A B, HasType P Γ f (.pi A B) ∧ HasType P Γ a A ∧
      Converts T (B.instantiate a)
  | .lam A b => ∃ B s, HasType P (A :: Γ) b B ∧
      HasType P Γ (.pi A B) (.sort s) ∧ Converts T (.pi A B)
  | .pi A B => ∃ s₁ s₂ s₃, HasType P Γ A (.sort s₁) ∧
      HasType P (A :: Γ) B (.sort s₂) ∧ P.rule s₁ s₂ s₃ ∧
      Converts T (.sort s₃)

theorem generation {Γ : List (Expr S)} {M T : Expr S}
    (h : HasType P Γ M T) : Generation P Γ M T := by
  induction h with
  | ax h => exact ⟨_, h, .refl _⟩
  | var h ih => exact ⟨_, .zero _ _, .refl _⟩
  | @weaken Γ M T D s hM hD ihM ihD =>
      cases M with
      | var n =>
          obtain ⟨A, hA, hc⟩ := ihM
          exact ⟨_, .succ D hA, hc.rename Nat.succ⟩
      | sort t =>
          obtain ⟨t', ht, hc⟩ := ihM
          exact ⟨t', ht, hc.rename Nat.succ⟩
      | app f a =>
          obtain ⟨A, B, hf, ha, hc⟩ := ihM
          refine ⟨_, _, .weaken hf hD, .weaken ha hD, ?_⟩
          simpa only [Expr.instantiate_rename] using hc.rename Nat.succ
      | lam A b =>
          obtain ⟨B, t, hb, hPi, hc⟩ := ihM
          obtain ⟨r, hA⟩ := hPi.product_domain _ _ rfl
          exact ⟨_, t, hb.weaken_under hA hD, .weaken hPi hD,
            hc.rename Nat.succ⟩
      | pi A B =>
          obtain ⟨t₁, t₂, t₃, hA, hB, hr, hc⟩ := ihM
          exact ⟨t₁, t₂, t₃, .weaken hA hD, hB.weaken_under hA hD,
            hr, hc.rename Nat.succ⟩
  | product hA hB hr ihA ihB => exact ⟨_, _, _, hA, hB, hr, .refl _⟩
  | abstraction hb hPi ihb ihPi => exact ⟨_, _, hb, hPi, .refl _⟩
  | application hf ha ihf iha => exact ⟨_, _, hf, ha, .refl _⟩
  | @conversion Γ M A B s hM hB hc ihM ihB =>
      cases M with
      | var n =>
          obtain ⟨D, hD, hd⟩ := ihM
          exact ⟨D, hD, .trans _ _ _ (.symm _ _ hc) hd⟩
      | sort t =>
          obtain ⟨r, hr, hd⟩ := ihM
          exact ⟨r, hr, .trans _ _ _ (.symm _ _ hc) hd⟩
      | app f a =>
          obtain ⟨D, E, hf, ha, hd⟩ := ihM
          exact ⟨D, E, hf, ha, .trans _ _ _ (.symm _ _ hc) hd⟩
      | lam D b =>
          obtain ⟨E, r, hb, hPi, hd⟩ := ihM
          exact ⟨E, r, hb, hPi, .trans _ _ _ (.symm _ _ hc) hd⟩
      | pi D E =>
          obtain ⟨r₁, r₂, r₃, hD, hE, hr, hd⟩ := ihM
          exact ⟨r₁, r₂, r₃, hD, hE, hr, .trans _ _ _ (.symm _ _ hc) hd⟩

theorem generation_pi {Γ : List (Expr S)} {A B T : Expr S}
    (h : HasType P Γ (.pi A B) T) :
    ∃ s₁ s₂ s₃, HasType P Γ A (.sort s₁) ∧
      HasType P (A :: Γ) B (.sort s₂) ∧ P.rule s₁ s₂ s₃ ∧
      Converts T (.sort s₃) := h.generation

theorem generation_lam {Γ : List (Expr S)} {A b T : Expr S}
    (h : HasType P Γ (.lam A b) T) :
    ∃ B s, HasType P (A :: Γ) b B ∧ HasType P Γ (.pi A B) (.sort s) ∧
      Converts T (.pi A B) := h.generation

theorem generation_app {Γ : List (Expr S)} {f a T : Expr S}
    (h : HasType P Γ (.app f a) T) :
    ∃ A B, HasType P Γ f (.pi A B) ∧ HasType P Γ a A ∧
      Converts T (B.instantiate a) := h.generation

/-- Correctness of types, including the unsorted literal-sort alternative. -/
theorem regularity {Γ : List (Expr S)} {M A : Expr S} (h : HasType P Γ M A) :
    (∃ s, A = .sort s) ∨ (∃ s, HasType P Γ A (.sort s)) := by
  induction h with
  | ax h => exact .inl ⟨_, rfl⟩
  | var h ih => exact .inr ⟨_, .weaken h h⟩
  | weaken hM hD ihM ihD =>
      obtain ⟨s, rfl⟩ | ⟨s, hA⟩ := ihM
      · exact .inl ⟨s, rfl⟩
      · exact .inr ⟨s, .weaken hA hD⟩
  | product hA hB hr ihA ihB => exact .inl ⟨_, rfl⟩
  | abstraction hb hPi ihb ihPi => exact .inr ⟨_, hPi⟩
  | application hf ha ihf iha =>
      obtain ⟨s, heq⟩ | ⟨s, hPi⟩ := ihf
      · cases heq
      · obtain ⟨s₁, s₂, s₃, hA, hB, hr, hc⟩ := hPi.generation_pi
        exact .inr ⟨s₂, hB.instantiate ha⟩
  | conversion hM hA hc ihM ihA => exact .inr ⟨_, hA⟩

theorem product_type_sorted {Γ : List (Expr S)} {M A B : Expr S}
    (h : HasType P Γ M (.pi A B)) : ∃ s, HasType P Γ (.pi A B) (.sort s) := by
  obtain ⟨s, heq⟩ | hs := h.regularity
  · cases heq
  · exact hs

end HasType

namespace Converts

variable {S : Type u}

theorem pi {A A' B B' : Expr S} (hA : Converts A A') (hB : Converts B B') :
    Converts (.pi A B) (.pi A' B') := by
  obtain ⟨D, hD, hD'⟩ := hA.join
  obtain ⟨E, hE, hE'⟩ := hB.join
  exact .trans _ _ _ (hD.pi hE).converts (.symm _ _ (hD'.pi hE').converts)

theorem pi_not_sort {A B : Expr S} {s : S} : ¬ Converts (.pi A B) (.sort s) := by
  intro h
  obtain ⟨N, hN, hs⟩ := h.join
  have heq := (Normal.sort s).reduces_eq hs
  obtain ⟨D, E, hDE, _, _⟩ := hN.pi_inv
  cases heq.trans hDE

theorem sort_inj {s t : S} (h : Converts (Expr.sort s) (.sort t)) : s = t :=
  Expr.sort.inj ((Normal.sort s).eq_of_converts (Normal.sort t) h)

theorem instantiate_right {a a' : Expr S} (h : Converts a a') (B : Expr S) :
    Converts (B.instantiate a) (B.instantiate a') := by
  induction h with
  | rel a a' h =>
      exact (Parallel.instantiate (Parallel.refl B) (Parallel.of_beta h)).reduces.converts
  | refl a => exact .refl _
  | symm a b h ih => exact .symm _ _ ih
  | trans a b c hab hbc ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Converts

namespace HasType

variable {S : Type u} {P : Specification S}

theorem application_type_sorted_aux {Γ : List (Expr S)} {M T : Expr S}
    (h : HasType P Γ M T) :
    ∀ f a, M = .app f a → ∃ s, HasType P Γ T (.sort s) := by
  induction h with
  | ax h => intro f a heq; cases heq
  | var h ih => intro f a heq; cases heq
  | @weaken Γ M T D s hM hD ihM ihD =>
      intro f a heq
      cases M with
      | var n => cases heq
      | sort t => cases heq
      | lam A b => cases heq
      | pi A B => cases heq
      | app g b =>
          obtain ⟨r, hr⟩ := ihM g b rfl
          exact ⟨r, .weaken hr hD⟩
  | product hA hB hr ihA ihB => intro f a heq; cases heq
  | abstraction hb hPi ihb ihPi => intro f a heq; cases heq
  | application hf ha ihf iha =>
      intro f a heq
      obtain ⟨s, hPi⟩ := hf.product_type_sorted
      obtain ⟨s₁, s₂, s₃, hA, hB, hr, hc⟩ := hPi.generation_pi
      exact ⟨s₂, hB.instantiate ha⟩
  | conversion hM hT hc ihM ihT => intro f a heq; exact ⟨_, hT⟩

theorem application_type_sorted {Γ : List (Expr S)} {f a T : Expr S}
    (h : HasType P Γ (.app f a) T) : ∃ s, HasType P Γ T (.sort s) :=
  h.application_type_sorted_aux f a rfl

theorem abstraction_type_sorted {Γ : List (Expr S)} {A b T : Expr S}
    (h : HasType P Γ (.lam A b) T) : ∃ s, HasType P Γ T (.sort s) := by
  obtain ⟨s, hT⟩ | hs := h.regularity
  · obtain ⟨B, t, hb, hPi, hc⟩ := h.generation_lam
    subst T
    exact False.elim (Converts.pi_not_sort (.symm _ _ hc))
  · exact hs

/-- Reconstructing a sorted expression at its original expected type does not
require a sorting of a terminal (unsorted) sort. -/
theorem conversion_from_sort {Γ : List (Expr S)} {M T : Expr S} {s : S}
    (h : HasType P Γ M (.sort s))
    (hT : (∃ t, T = .sort t) ∨ ∃ t, HasType P Γ T (.sort t))
    (hc : Converts T (.sort s)) : HasType P Γ M T := by
  obtain ⟨t, rfl⟩ | ⟨t, ht⟩ := hT
  · have heq := hc.sort_inj
    subst t
    exact h
  · exact .conversion h ht (.symm _ _ hc)

/-- Subject reduction at the exact original type, including binder annotations. -/
theorem subject_reduction {Γ : List (Expr S)} {M N T : Expr S}
    (h : HasType P Γ M T) (hr : Beta M N) : HasType P Γ N T := by
  induction hr generalizing Γ T with
  | head A b a =>
      obtain ⟨r, hT⟩ := h.application_type_sorted
      obtain ⟨D, E, hf, ha, hc⟩ := h.generation_app
      obtain ⟨B, s, hb, hPi, hp⟩ := hf.generation_lam
      obtain ⟨hDA, hEB⟩ := hp.product_compatibility
      obtain ⟨t, hA⟩ := hPi.product_domain A B rfl
      have haA := HasType.conversion ha hA hDA
      have hresult := hb.instantiate haA
      exact .conversion hresult hT (.trans _ _ _
        (.symm _ _ (hEB.subst (Expr.single a))) (.symm _ _ hc))
  | app_left hr ih =>
      obtain ⟨r, hT⟩ := h.application_type_sorted
      obtain ⟨A, B, hf, ha, hc⟩ := h.generation_app
      exact .conversion (.application (ih hf) ha) hT (.symm _ _ hc)
  | @app_right f a a' hr ih =>
      obtain ⟨r, hT⟩ := h.application_type_sorted
      obtain ⟨A, B, hf, ha, hc⟩ := h.generation_app
      exact .conversion (.application hf (ih ha)) hT (.trans _ _ _
        (.symm _ _ ((show Converts a a' from .rel _ _ hr).instantiate_right B)) (.symm _ _ hc))
  | @lam_domain A A' b hr ih =>
      obtain ⟨r, hT⟩ := h.abstraction_type_sorted
      obtain ⟨B, s, hb, hPi, hc⟩ := h.generation_lam
      obtain ⟨s₁, s₂, s₃, hA, hB, hrule, hs⟩ := hPi.generation_pi
      have hA' := ih hA
      have heq : Converts A A' := .rel _ _ hr
      have hb' := hb.context_head_conversion hA hA' heq
      have hB' := hB.context_head_conversion hA hA' heq
      have hp' := HasType.product hA' hB' hrule
      exact .conversion (.abstraction hb' hp') hT (.trans _ _ _
        (.symm _ _ (heq.pi (.refl B))) (.symm _ _ hc))
  | lam_body hr ih =>
      obtain ⟨r, hT⟩ := h.abstraction_type_sorted
      obtain ⟨B, s, hb, hPi, hc⟩ := h.generation_lam
      exact .conversion (.abstraction (ih hb) hPi) hT (.symm _ _ hc)
  | pi_domain hr ih =>
      obtain ⟨s₁, s₂, s₃, hA, hB, hrule, hc⟩ := h.generation_pi
      have hA' := ih hA
      have hB' := hB.context_head_conversion hA hA' (.rel _ _ hr)
      exact (HasType.product hA' hB' hrule).conversion_from_sort h.regularity hc
  | pi_body hr ih =>
      obtain ⟨s₁, s₂, s₃, hA, hB, hrule, hc⟩ := h.generation_pi
      exact (HasType.product hA (ih hB) hrule).conversion_from_sort h.regularity hc

theorem subject_reduces {Γ : List (Expr S)} {M N T : Expr S}
    (h : HasType P Γ M T) (hr : Reduces M N) : HasType P Γ N T := by
  induction hr with
  | refl => exact h
  | tail _ hr ih => exact ih.subject_reduction hr

end HasType

namespace Normal

variable {S : Type u} {M : Expr S}

end Normal

namespace Expr

variable {S : Type u}

/-- Choice of the unique full beta normal form when it exists. The fallback
is irrelevant on legal syntax under the standing system-wide WN hypothesis. -/
noncomputable def normalForm (M : Expr S) : Expr S := by
  classical
  exact if h : WeaklyNormalizing M then Classical.choose h else M

theorem normalForm_spec {M : Expr S} (h : WeaklyNormalizing M) :
    Reduces M M.normalForm ∧ Normal M.normalForm := by
  rw [normalForm, dif_pos h]
  exact Classical.choose_spec h

theorem normalForm_eq {M N : Expr S} (hr : Reduces M N) (hn : Normal N) :
    M.normalForm = N := by
  have h : WeaklyNormalizing M := ⟨N, hr, hn⟩
  obtain ⟨hm, hnm⟩ := normalForm_spec h
  exact hnm.eq_of_converts hn (.trans _ _ _ (.symm _ _ hm.converts) hr.converts)

@[simp] theorem normalForm_of_normal {M : Expr S} (h : Normal M) : M.normalForm = M :=
  normalForm_eq .refl h

theorem normalForm_converts {M N : Expr S} (hM : WeaklyNormalizing M)
    (hN : WeaklyNormalizing N) (hc : Converts M N) : M.normalForm = N.normalForm := by
  obtain ⟨hm, hnm⟩ := normalForm_spec hM
  obtain ⟨hn, hnn⟩ := normalForm_spec hN
  exact hnm.eq_of_converts hnn (.trans _ _ _ (.symm _ _ hm.converts)
    (.trans _ _ _ hc hn.converts))

theorem normalForm_pi {A B : Expr S}
    (hA : WeaklyNormalizing A) (hB : WeaklyNormalizing B) :
    (Expr.pi A B).normalForm = .pi A.normalForm B.normalForm :=
  normalForm_eq ((normalForm_spec hA).1.pi (normalForm_spec hB).1)
    ((normalForm_spec hA).2.pi (normalForm_spec hB).2)

end Expr

namespace HasType

variable {S : Type u} {P : Specification S} {Γ : List (Expr S)} {M A : Expr S}

theorem weaklyNormalizing (h : HasType P Γ M A) (hw : SystemWeaklyNormalizing P) :
    WeaklyNormalizing M := hw Γ h.valid M ⟨A, .inl h⟩

theorem type_weaklyNormalizing (h : HasType P Γ M A) (hw : SystemWeaklyNormalizing P) :
    WeaklyNormalizing A := hw Γ h.valid A ⟨M, .inr h⟩

theorem normalForm (h : HasType P Γ M A) (hw : SystemWeaklyNormalizing P) :
    HasType P Γ M.normalForm A :=
  h.subject_reduces (Expr.normalForm_spec (h.weaklyNormalizing hw)).1

theorem normalize_type (h : HasType P Γ M A) (hw : SystemWeaklyNormalizing P) :
    HasType P Γ M A.normalForm := by
  obtain ⟨s, rfl⟩ | ⟨s, hA⟩ := h.regularity
  · simpa only [Expr.normalForm_of_normal (Normal.sort s)] using h
  · exact .conversion h (hA.normalForm hw)
      (Expr.normalForm_spec (h.type_weaklyNormalizing hw)).1.converts

end HasType

/-- The variable-headed spines used by the manuscript. -/
inductive Neutral {S : Type u} : Expr S → Prop
  | var (n) : Neutral (.var n)
  | app {f a} : Neutral f → Neutral (.app f a)

namespace HasType

variable {S : Type u} {P : Specification S} {Γ : List (Expr S)}

theorem sort_cannot_have_product_type {s : S} {A B : Expr S}
    (h : HasType P Γ (.sort s) (.pi A B)) : False := by
  obtain ⟨t, ht, hc⟩ := h.generation
  exact Converts.pi_not_sort hc

theorem product_cannot_have_product_type {A B D E : Expr S}
    (h : HasType P Γ (.pi A B) (.pi D E)) : False := by
  obtain ⟨s₁, s₂, s₃, hA, hB, hr, hc⟩ := h.generation_pi
  exact Converts.pi_not_sort hc

theorem lambda_cannot_have_sort_type {A b : Expr S} {s : S}
    (h : HasType P Γ (.lam A b) (.sort s)) : False := by
  obtain ⟨B, t, hb, hPi, hc⟩ := h.generation_lam
  exact Converts.pi_not_sort (.symm _ _ hc)

/-- No functionality is needed for neutral uniqueness: the declaration fixes
its head type, and product compatibility fixes every successive codomain. -/
theorem neutral_unique {M A B : Expr S} (hn : Neutral M)
    (hA : HasType P Γ M A) (hB : HasType P Γ M B) : Converts A B := by
  induction hn generalizing A B with
  | var n =>
      obtain ⟨D, hD, hcD⟩ := hA.generation
      obtain ⟨E, hE, hcE⟩ := hB.generation
      have heq : D = E := by
        clear hA hB hcD hcE
        induction hD generalizing E with
        | zero A Γ => cases hE; rfl
        | succ C hD ih =>
            cases hE with
            | succ _ hE => exact congrArg (Expr.rename Nat.succ) (ih _ hE)
      subst E
      exact .trans _ _ _ hcD (.symm _ _ hcE)
  | @app f a hn ih =>
      obtain ⟨D, E, hf, ha, hc⟩ := hA.generation_app
      obtain ⟨D', E', hf', ha', hc'⟩ := hB.generation_app
      have he := (ih hf hf').product_compatibility.2
      exact .trans _ _ _ hc (.trans _ _ _ (he.subst (Expr.single a)) (.symm _ _ hc'))

theorem normal_shape {M T : Expr S} (h : HasType P Γ M T) (hn : Normal M) :
    (∃ s, M = .sort s) ∨ Neutral M ∨ (∃ A B, M = .pi A B) ∨
      (∃ A b, M = .lam A b) := by
  induction M generalizing T with
  | var n => exact .inr (.inl (.var n))
  | sort s => exact .inl ⟨s, rfl⟩
  | lam A b ihA ihb => exact .inr (.inr (.inr ⟨A, b, rfl⟩))
  | pi A B ihA ihB => exact .inr (.inr (.inl ⟨A, B, rfl⟩))
  | app f a ihf iha =>
      obtain ⟨D, E, hf, ha, hc⟩ := h.generation_app
      obtain ⟨s, rfl⟩ | hnf | ⟨A, B, rfl⟩ | ⟨A, b, rfl⟩ := ihf hf hn.app_left
      · exact False.elim hf.sort_cannot_have_product_type
      · exact .inr (.inl (.app hnf))
      · exact False.elim hf.product_cannot_have_product_type
      · exact False.elim (hn _ (.head A b a))

theorem sorted_normal_shape {M : Expr S} {s : S}
    (h : HasType P Γ M (.sort s)) (hn : Normal M) :
    (∃ t, M = .sort t) ∨ Neutral M ∨ (∃ A B, M = .pi A B) := by
  obtain h | h | h | ⟨A, b, rfl⟩ := h.normal_shape hn
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact False.elim h.lambda_cannot_have_sort_type

end HasType

/-! Finite syntax-directed typing trees, with all generation witnesses
retained; no functionality or unique sort choices are imposed. -/

inductive TypingTree {S : Type u} (P : Specification S) :
    List (Expr S) → Expr S → Expr S → Type u
  | var {Γ n A T} (typing : HasType P Γ (.var n) T)
      (declaration : Lookup Γ n A) (convert : Converts T A) : TypingTree P Γ (.var n) T
  | sort {Γ s t T} (typing : HasType P Γ (.sort s) T)
      (sortAxioms : P.sortAxioms s t) (convert : Converts T (.sort t)) : TypingTree P Γ (.sort s) T
  | product {Γ A B a b c T} (typing : HasType P Γ (.pi A B) T)
      (domain : TypingTree P Γ A (.sort a)) (body : TypingTree P (A :: Γ) B (.sort b))
      (rule : P.rule a b c) (convert : Converts T (.sort c)) : TypingTree P Γ (.pi A B) T
  | abstraction {Γ A b B a s T} (typing : HasType P Γ (.lam A b) T)
      (annotation : TypingTree P Γ A (.sort a)) (body : TypingTree P (A :: Γ) b B)
      (product : HasType P Γ (.pi A B) (.sort s)) (convert : Converts T (.pi A B)) :
      TypingTree P Γ (.lam A b) T
  | application {Γ f a A B T} (typing : HasType P Γ (.app f a) T)
      (function : TypingTree P Γ f (.pi A B)) (argument : TypingTree P Γ a A)
      (convert : Converts T (B.instantiate a)) : TypingTree P Γ (.app f a) T

namespace TypingTree
variable {S : Type u} {P : Specification S} {Γ : List (Expr S)} {M T : Expr S}

/-- Root expected judgment, including the potentially unsorted final sort. -/
theorem typing (t : TypingTree P Γ M T) : HasType P Γ M T := by
  cases t with
  | var h _ _ => exact h
  | sort h _ _ => exact h
  | product h _ _ _ _ => exact h
  | abstraction h _ _ _ _ => exact h
  | application h _ _ _ => exact h

/-- Retarget only the root; all core data and all children are unchanged. -/
def retarget {T' : Expr S} (t : TypingTree P Γ M T)
    (ht : HasType P Γ M T') (hc : Converts T' T) : TypingTree P Γ M T' := by
  cases t with
  | var _ hd he => exact .var ht hd (.trans _ _ _ hc he)
  | sort _ ha he => exact .sort ht ha (.trans _ _ _ hc he)
  | product _ d b hr he => exact .product ht d b hr (.trans _ _ _ hc he)
  | abstraction _ d b hp he => exact .abstraction ht d b hp (.trans _ _ _ hc he)
  | application _ f a he => exact .application ht f a (.trans _ _ _ hc he)

/-- Generation proves existence of finite stored trees without eliminating a
Prop-valued typing derivation into data or assuming unique formation triples. -/
theorem nonempty (h : HasType P Γ M T) : Nonempty (TypingTree P Γ M T) := by
  induction M generalizing Γ T with
  | var n =>
      obtain ⟨A, hd, hc⟩ := h.generation
      exact ⟨.var h hd hc⟩
  | sort s =>
      obtain ⟨t, ha, hc⟩ := h.generation
      exact ⟨.sort h ha hc⟩
  | pi A B ihA ihB =>
      obtain ⟨a, b, c, hA, hB, hr, hc⟩ := h.generation_pi
      exact ⟨.product h (ihA hA).some (ihB hB).some hr hc⟩
  | lam A b ihA ihb =>
      obtain ⟨B, s, hb, hp, hc⟩ := h.generation_lam
      obtain ⟨a, a', c, hA, _, _, _⟩ := hp.generation_pi
      exact ⟨.abstraction h (ihA hA).some (ihb hb).some hp hc⟩
  | app f a ihf iha =>
      obtain ⟨A, B, hf, ha, hc⟩ := h.generation_app
      exact ⟨.application h (ihf hf).some (iha ha).some hc⟩

noncomputable def ofTyping (h : HasType P Γ M T) : TypingTree P Γ M T := (nonempty h).some

/-- A genuine variable renaming sends declarations to declarations, rather
than merely to terms that happen to have convertible types. -/
def DeclRenaming (Γ Δ : List (Expr S)) (ρ : Nat → Nat) : Prop :=
  ∀ n A, Lookup Γ n A → Lookup Δ (ρ n) (A.rename ρ)

namespace DeclRenaming
variable {Δ : List (Expr S)} {ρ : Nat → Nat}
theorem typed (h : DeclRenaming Γ Δ ρ) (hΔ : ValidContext P Δ) :
    ∀ n A, Lookup Γ n A → HasType P Δ (.var (ρ n)) (A.rename ρ) :=
  fun n A hn => HasType.lookup hΔ (h n A hn)

theorem lift (h : DeclRenaming Γ Δ ρ) (A : Expr S) :
    DeclRenaming (A :: Γ) (A.rename ρ :: Δ) (Expr.liftRen ρ) := by
  intro n B hn
  cases hn with
  | zero =>
      simpa only [Expr.liftRen, Expr.rename_comp, Function.comp_def] using Lookup.zero (A.rename ρ) Δ
  | succ _ hn =>
      have hh := Lookup.succ (A.rename ρ) (h _ _ hn)
      simpa only [Expr.liftRen, Expr.rename_comp, Function.comp_def] using hh
end DeclRenaming

/-- Thinning/reindexing transports every stored witness and preserves the
whole tree shape. Binder annotations are transported too. -/
noncomputable def rename (t : TypingTree P Γ M T) {Δ : List (Expr S)} (hΔ : ValidContext P Δ)
    (ρ : Nat → Nat) (hρ : DeclRenaming Γ Δ ρ) :
    TypingTree P Δ (M.rename ρ) (T.rename ρ) := by
  induction t generalizing Δ ρ with
  | var h hd hc => exact .var (h.rename hΔ ρ (hρ.typed hΔ)) (hρ _ _ hd) (hc.rename ρ)
  | sort h ha hc => exact .sort (h.rename hΔ ρ (hρ.typed hΔ)) ha (hc.rename ρ)
  | @product Γ A B a b c T h d e hr hc ihd ihe =>
      have hA : HasType P Δ (A.rename ρ) (.sort a) := d.typing.rename hΔ ρ (hρ.typed hΔ)
      exact .product (h.rename hΔ ρ (hρ.typed hΔ)) (ihd hΔ ρ hρ)
        (ihe (.cons hΔ hA) _ (hρ.lift A)) hr (hc.rename ρ)
  | @abstraction Γ A b B a s T h d e hp hc ihd ihe =>
      have hA : HasType P Δ (A.rename ρ) (.sort a) := d.typing.rename hΔ ρ (hρ.typed hΔ)
      exact .abstraction (h.rename hΔ ρ (hρ.typed hΔ)) (ihd hΔ ρ hρ)
        (ihe (.cons hΔ hA) _ (hρ.lift A)) (hp.rename hΔ ρ (hρ.typed hΔ)) (hc.rename ρ)
  | application h f a hc ihf iha =>
      apply TypingTree.application (h.rename hΔ ρ (hρ.typed hΔ)) (ihf hΔ ρ hρ) (iha hΔ ρ hρ)
      simpa only [Expr.instantiate_rename] using hc.rename ρ

namespace DeclRenaming
variable {Δ : List (Expr S)}
theorem weaken (A : Expr S) : DeclRenaming Γ (A :: Γ) Nat.succ :=
  fun _ _ h => .succ A h
end DeclRenaming

/-- Substitution carries stored trees at all declaration occurrences. -/
abbrev StoredSubstitution (P : Specification S) (Γ Δ : List (Expr S))
    (σ : Nat → Expr S) : Type u :=
  ∀ n A, Lookup Γ n A → TypingTree P Δ (σ n) (A.subst σ)

namespace StoredSubstitution
variable {Δ : List (Expr S)} {σ : Nat → Expr S}
theorem typed (ts : StoredSubstitution P Γ Δ σ) : TypedSubstitution P Γ Δ σ :=
  fun n A hn => (ts n A hn).typing

noncomputable def lift (ts : StoredSubstitution P Γ Δ σ) {A : Expr S} {s : S}
    (hA : HasType P Δ (A.subst σ) (.sort s)) :
    StoredSubstitution P (A :: Γ) (A.subst σ :: Δ) (Expr.liftSub σ) :=
  fun n => match n with
  | 0 => fun B hn => by
      have he : B = A.rename Nat.succ := by cases hn; rfl
      have he' : B.subst (Expr.liftSub σ) = (A.subst σ).rename Nat.succ := by
        rw [he,Expr.subst_rename,Expr.rename_subst]
        rfl
      exact .var (he'.symm ▸ HasType.var hA) (.zero _ _) (by rw [he']; exact .refl _)
  | n+1 => fun B hn => by
      let hex : ∃ B', Lookup Γ n B' ∧ B = B'.rename Nat.succ := by
        cases hn with
        | succ _ h => exact ⟨_, h, rfl⟩
      let tt := (ts _ _ hex.choose_spec.1).rename (.cons hA.valid hA) Nat.succ (DeclRenaming.weaken _)
      have he : B.subst (Expr.liftSub σ) = (hex.choose.subst σ).rename Nat.succ := by
        calc
          B.subst (Expr.liftSub σ) = (hex.choose.rename Nat.succ).subst (Expr.liftSub σ) :=
            congrArg (Expr.subst (Expr.liftSub σ)) hex.choose_spec.2
          _ = (hex.choose.subst σ).rename Nat.succ := by
            rw [Expr.subst_rename,Expr.rename_subst]
            rfl
      exact tt.retarget (he.symm ▸ tt.typing) (by rw [he]; exact .refl _)

end StoredSubstitution

/-- Capture-avoiding substitution grafts the given trees at variables. It
retains core choices and recurses through the annotation at each binder. -/
noncomputable def subst (t : TypingTree P Γ M T) {Δ : List (Expr S)}
    (hΔ : ValidContext P Δ) (σ : Nat → Expr S) (ts : StoredSubstitution P Γ Δ σ) :
    TypingTree P Δ (M.subst σ) (T.subst σ) := by
  induction t generalizing Δ σ with
  | var h hd hc => exact (ts _ _ hd).retarget (h.subst hΔ σ ts.typed) (hc.subst σ)
  | sort h ha hc => exact .sort (h.subst hΔ σ ts.typed) ha (hc.subst σ)
  | @product Γ A B a b c T h d e hr hc ihd ihe =>
      have hA : HasType P Δ (A.subst σ) (.sort a) := d.typing.subst hΔ σ ts.typed
      exact .product (h.subst hΔ σ ts.typed) (ihd hΔ σ ts)
        (ihe (.cons hΔ hA) _ (ts.lift hA)) hr (hc.subst σ)
  | @abstraction Γ A b B a s T h d e hp hc ihd ihe =>
      have hA : HasType P Δ (A.subst σ) (.sort a) := d.typing.subst hΔ σ ts.typed
      exact .abstraction (h.subst hΔ σ ts.typed) (ihd hΔ σ ts)
        (ihe (.cons hΔ hA) _ (ts.lift hA)) (hp.subst hΔ σ ts.typed) (hc.subst σ)
  | application h f a hc ihf iha =>
      apply TypingTree.application (h.subst hΔ σ ts.typed) (ihf hΔ σ ts) (iha hΔ σ ts)
      simpa only [Expr.instantiate_subst] using hc.subst σ

end TypingTree

namespace Expr
variable {S : Type u}
def ProperPart (N M : Expr S) : Prop := ∃ K, Child K M ∧ Subterm N K
namespace ProperPart
variable {N M L : Expr S}
theorem child (h : Child N M) : ProperPart N M := ⟨N,h,.refl N⟩
theorem subterm (h : ProperPart N M) : Subterm N M := by
  obtain ⟨K,hK,hN⟩ := h
  exact .tail hN hK
theorem trans_right (h : ProperPart N M) (hML : Subterm M L) : ProperPart N L := by
  induction hML with
  | refl => exact h
  | tail hML hL ih => exact ⟨_,hL,h.subterm.trans hML⟩
theorem trans_left (hNM : Subterm N M) (h : ProperPart M L) : ProperPart N L := by
  obtain ⟨K,hK,hM⟩ := h
  exact ⟨K,hK,hNM.trans hM⟩
end ProperPart
namespace Subterm
variable {M : Expr S}
theorem apps_head (ns : List (Expr S)) : Subterm M (M.apps ns) := by
  induction ns generalizing M with
  | nil => exact .refl M
  | cons n ns ih => exact (of_child (.app_left M n)).trans (ih (M := .app M n))
end Subterm
namespace ProperPart
variable {M n : Expr S} {ns : List (Expr S)}
theorem apps_arg (hn : n ∈ ns) : ProperPart n (M.apps ns) := by
  induction ns generalizing M with
  | nil => cases hn
  | cons a ns ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (child (.app_right M n)).trans_right (Subterm.apps_head ns)
    · exact ih hn
end ProperPart
@[simp] theorem subst_apps (M : Expr S) (ns : List (Expr S)) (σ : Nat → Expr S) :
    (M.apps ns).subst σ = (M.subst σ).apps (ns.map (Expr.subst σ)) := by
  induction ns generalizing M with
  | nil => rfl
  | cons n ns ih => exact ih (.app M n)
end Expr

namespace HasType
variable {S : Type u} {P : Specification S} {Γ : List (Expr S)}
theorem spine_shape {M T : Expr S} (h : HasType P Γ M T) :
    (∃ s, M = .sort s) ∨ Neutral M ∨ (∃ A B, M = .pi A B) ∨
      (∃ A b ns, M = (Expr.lam A b).apps ns) := by
  induction M generalizing T with
  | var n => exact .inr (.inl (.var n))
  | sort s => exact .inl ⟨s,rfl⟩
  | lam A b => exact .inr (.inr (.inr ⟨A,b,[],rfl⟩))
  | pi A B => exact .inr (.inr (.inl ⟨A,B,rfl⟩))
  | app f a ihf iha =>
    obtain ⟨D,E,hf,_,_⟩ := h.generation_app
    rcases ihf hf with ⟨s,rfl⟩ | hn | ⟨A,B,rfl⟩ | ⟨A,b,ns,rfl⟩
    · exact False.elim hf.sort_cannot_have_product_type
    · exact .inr (.inl (.app hn))
    · exact False.elim hf.product_cannot_have_product_type
    · exact .inr (.inr (.inr ⟨A,b,ns ++ [a],by simp only [Expr.apps_append,Expr.apps]⟩))

theorem app_spine {f a T : Expr S} (h : HasType P Γ (.app f a) T) :
    Neutral f ∨ ∃ D b n ns, Expr.app f a = (Expr.app (.lam D b) n).apps ns := by
  obtain ⟨D,E,hf,_,_⟩ := h.generation_app
  rcases hf.spine_shape with ⟨s,rfl⟩ | hn | ⟨A,B,rfl⟩ | ⟨A,b,ns,rfl⟩
  · exact False.elim hf.sort_cannot_have_product_type
  · exact .inl hn
  · exact False.elim hf.product_cannot_have_product_type
  · right
    cases ns with
    | nil => exact ⟨A,b,a,[],rfl⟩
    | cons n ns => exact ⟨A,b,n,ns ++ [a],by simp only [Expr.apps_append,Expr.apps]⟩

theorem apps_head {M T : Expr S} {ns : List (Expr S)} (h : HasType P Γ (M.apps ns) T) :
    ∃ A, HasType P Γ M A := by
  induction ns generalizing M T with
  | nil => exact ⟨T,h⟩
  | cons n ns ih =>
    obtain ⟨A,hA⟩ := ih h
    obtain ⟨D,E,hf,_,_⟩ := hA.generation_app
    exact ⟨_,hf⟩

theorem apps_arg {M T n : Expr S} {ns : List (Expr S)}
    (h : HasType P Γ (M.apps ns) T) (hn : n ∈ ns) : ∃ A, HasType P Γ n A := by
  induction ns generalizing M T with
  | nil => cases hn
  | cons a ns ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · obtain ⟨T,hT⟩ := h.apps_head (M := .app M n) (ns := ns)
      obtain ⟨D,E,_,ha,_⟩ := hT.generation_app
      exact ⟨D,ha⟩
    · exact ih h hn
end HasType

/-- The syntactic application principle implying strong normalization.
This principle is proved from candidate interfaces, not assumed
on the PTS normalization theorem. -/
theorem stronglyNormalizing_of_application
    {S : Type u} {P : Specification S}
    (applySN : ∀ {Γ f a D E}, HasType P Γ f (.pi D E) → HasType P Γ a D →
      StronglyNormalizing f → StronglyNormalizing a → StronglyNormalizing (.app f a)) :
    SystemStronglyNormalizing P := by
  have typed : ∀ M : Expr S, ∀ {Γ A}, HasType P Γ M A → StronglyNormalizing M := by
    intro M
    induction M with
    | var n => intro Γ A h; exact (Normal.var n).stronglyNormalizing
    | sort s => intro Γ A h; exact (Normal.sort s).stronglyNormalizing
    | app f a ihf iha =>
        intro Γ A h
        obtain ⟨D, E, hf, ha, _⟩ := h.generation_app
        exact applySN hf ha (ihf hf) (iha ha)
    | lam D b ihD ihb =>
        intro Γ A h
        obtain ⟨E, s, hb, hpi, _⟩ := h.generation_lam
        obtain ⟨s₁, s₂, s₃, hD, _, _, _⟩ := hpi.generation_pi
        exact (ihD hD).lam (ihb hb)
    | pi D E ihD ihE =>
        intro Γ A h
        obtain ⟨s₁, s₂, s₃, hD, hE, _, _⟩ := h.generation_pi
        exact (ihD hD).pi (ihE hE)
  intro Γ _ M h
  obtain ⟨A, h | h⟩ := h
  · exact typed M h
  · obtain ⟨s, rfl⟩ | ⟨s, hs⟩ := h.regularity
    · exact (Normal.sort s).stronglyNormalizing
    · exact typed M hs

/-- A failed full-normalization theorem has an exact, well-typed application
counterexample whose two children are already strongly normalizing. -/
theorem exists_bad_application {S : Type u} {P : Specification S}
    (h : ¬ SystemStronglyNormalizing P) :
    ∃ Γ f a D E, HasType P Γ f (.pi D E) ∧ HasType P Γ a D ∧
      StronglyNormalizing f ∧ StronglyNormalizing a ∧ ¬ StronglyNormalizing (.app f a) := by
  classical
  by_contra hn
  apply h
  apply stronglyNormalizing_of_application
  intro Γ f a D E hf ha hfs has
  by_contra hb
  exact hn ⟨Γ, f, a, D, E, hf, ha, hfs, has, hb⟩

namespace Normal

variable {S : Type u}

theorem rename {M : Expr S} (h : Normal M) (ρ : Nat → Nat) :
    Normal (M.rename ρ) := by
  induction M generalizing ρ with
  | var n => exact Normal.var _
  | sort s => exact Normal.sort _
  | pi A B ihA ihB => exact (ihA h.pi_domain ρ).pi (ihB h.pi_body _)
  | lam A b ihA ihb => exact (ihA h.lam_domain ρ).lam (ihb h.lam_body _)
  | app f a ihf iha =>
      have hf := ihf h.app_left ρ
      have ha := iha h.app_right ρ
      cases f with
      | lam D b => exact False.elim (h _ (.head D b a))
      | var n | sort s | app f b | pi D B =>
          intro N hN
          cases hN with
          | app_left hr => exact hf _ hr
          | app_right hr => exact ha _ hr

end Normal

end S_wpc_barendregt_geuvers_klop

end OMA



namespace OMA

namespace S_wpc_barendregt_geuvers_klop

universe u

/-- Sorts assigned to the full normal form. -/
def Profile {S : Type u} (P : Specification S) (Γ : List (Expr S))
    (T : Expr S) : Set S := {s | HasType P Γ T.normalForm (.sort s)}

def AxProfile {S : Type u} (P : Specification S) (s : S) : Set S :=
  {t | P.sortAxioms s t}

def OutProfile {S : Type u} (P : Specification S) (I J : Set S) : Set S :=
  {c | ∃ a ∈ I, ∃ b ∈ J, P.rule a b c}

/-- Semantic feasible profiles. Normal witnesses are retained, rather than
assuming the manuscript's characterization of this finite set. -/
def FeasibleProfile {S : Type u} (P : Specification S) (I : Set S) : Prop :=
  I.Nonempty ∧ ∃ Γ T, ValidContext P Γ ∧ Normal T ∧ Profile P Γ T = I

structure ProfileTriple {S : Type u} (P : Specification S) (I J K : Set S) : Prop where
  domain : FeasibleProfile P I
  codomain : FeasibleProfile P J
  product : FeasibleProfile P K
  output : K = OutProfile P I J

/-- The sign is true for a domain edge and false for a positive edge. -/
inductive PrimaryEdge {S : Type u} (P : Specification S) :
    Set S → Set S → Bool → Prop
  | inclusion {I J} : FeasibleProfile P I → FeasibleProfile P J →
      J ⊂ I → PrimaryEdge P I J false
  | domain {I J K} : ProfileTriple P I J K → PrimaryEdge P I K true
  | codomain {I J K} : ProfileTriple P I J K → PrimaryEdge P J K false

/-- Finite directed walks, with repeated edges permitted and parity retained. -/
inductive SignedPath {V : Type*} (E : V → V → Bool → Prop) : V → V → Bool → Prop
  | nil (v) : SignedPath E v v false
  | cons {u v w p q} : E u v p → SignedPath E v w q →
      SignedPath E u w (Bool.xor p q)

def Reach {V : Type*} (E : V → V → Bool → Prop) (v w : V) : Prop :=
  ∃ b, SignedPath E v w b

def PositivePath {V : Type*} (E : V → V → Bool → Prop) : V → V → Prop :=
  Relation.ReflTransGen (fun v w => E v w false)

/-- A full strongly connected component, not merely a connected subset. -/
def IsComponent {V : Type*} (E : V → V → Bool → Prop) (C : Set V) : Prop :=
  ∃ r ∈ C, ∀ v, v ∈ C ↔ Reach E r v ∧ Reach E v r

namespace SignedPath

variable {V : Type*} {E : V → V → Bool → Prop}

theorem singleton {v w : V} {p : Bool} (h : E v w p) : SignedPath E v w p := by
  simpa only [Bool.xor_false] using SignedPath.cons h (.nil w)

theorem append {v w z : V} {p q : Bool}
    (h : SignedPath E v w p) (k : SignedPath E w z q) :
    SignedPath E v z (Bool.xor p q) := by
  induction h with
  | nil v => simpa using k
  | cons he ht ih => simpa only [Bool.xor_assoc] using SignedPath.cons he (ih k)

theorem parity_unique {v w : V} {p q : Bool}
    (h : SignedPath E v w p) (k : SignedPath E v w q)
    (hr : Reach E w v) (hodd : ¬ SignedPath E v v true) : p = q := by
  obtain ⟨r, hr⟩ := hr
  have hpr := h.append hr
  have hqr := k.append hr
  cases p <;> cases q <;> cases r <;> simp_all

end SignedPath

namespace Reach

variable {V : Type*} {E : V → V → Bool → Prop} {v w z : V}

theorem refl (v : V) : Reach E v v := ⟨false, .nil v⟩

theorem trans (h : Reach E v w) (k : Reach E w z) : Reach E v z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨_, hp.append hq⟩

theorem single {p : Bool} (h : E v w p) : Reach E v w := ⟨p, .singleton h⟩

end Reach

namespace PositivePath

variable {V : Type*} {E : V → V → Bool → Prop} {v w : V}

theorem parity (h : PositivePath E v w) : SignedPath E v w false := by
  induction h with
  | refl => exact .nil _
  | tail _ he ih => exact ih.append (.singleton he)

theorem reach (h : PositivePath E v w) : Reach E v w := ⟨false, h.parity⟩

end PositivePath

namespace IsComponent

variable {V : Type*} {E : V → V → Bool → Prop} {C : Set V} {v w z : V}

theorem connected (h : IsComponent E C) (hv : v ∈ C) (hw : w ∈ C) : Reach E v w := by
  obtain ⟨r, hr, hc⟩ := h
  exact ((hc v).1 hv).2.trans ((hc w).1 hw).1

theorem between (h : IsComponent E C) (hv : v ∈ C) (hw : w ∈ C)
    (hvz : Reach E v z) (hzw : Reach E z w) : z ∈ C := by
  obtain ⟨r, hr, hc⟩ := h
  exact (hc z).2 ⟨((hc v).1 hv).1.trans hvz, hzw.trans ((hc w).1 hw).2⟩

end IsComponent

/-- Positive closure of the sort-profile seeds. -/
def ObservationLayers {S : Type u} (P : Specification S) (C : Set (Set S)) :
    Set (Set S) := {I | ∃ s, {s} ∈ C ∧ (AxProfile P s).Nonempty ∧
      PositivePath (PrimaryEdge P) (AxProfile P s) I}

inductive SecondaryEdge {S : Type u} (P : Specification S) (C : Set (Set S)) :
    Set S → Set S → Bool → Prop
  | positive {I J} : I ∈ ObservationLayers P C → J ∈ ObservationLayers P C →
      PrimaryEdge P I J false → SecondaryEdge P C I J false
  | negative {I J K} : I ∈ ObservationLayers P C → J ∈ ObservationLayers P C →
      K ∈ ObservationLayers P C → ProfileTriple P I J K →
      SecondaryEdge P C I K true

def DirectLayer {S : Type u} (P : Specification S) (C : Set (Set S))
    (I : Set S) : Prop := I ∈ ObservationLayers P C ∧
      ∃ J ∈ C, ∃ K ∈ C, ProfileTriple P I J K

def ActiveLayer {S : Type u} (P : Specification S) (C : Set (Set S))
    (I : Set S) : Prop := ∃ D, DirectLayer P C D ∧ Reach (SecondaryEdge P C) I D

def PlainLayer {S : Type u} (P : Specification S) (C : Set (Set S))
    (I : Set S) : Prop :=
  (∃ D, DirectLayer P C D ∧ SignedPath (SecondaryEdge P C) I D false) ∧
  (∃ D, DirectLayer P C D ∧ SignedPath (SecondaryEdge P C) I D true)

def FreeLayer {S : Type u} (P : Specification S) (C : Set (Set S))
    (I : Set S) (sign : Bool) : Prop := ¬ PlainLayer P C I ∧
      ∃ D, DirectLayer P C D ∧ SignedPath (SecondaryEdge P C) I D sign

/-- The finite-graph obstruction excluded by system-wide weak normalization.
It is not an extra hypothesis on the normalization theorem. -/

def ForbiddenConfiguration {S : Type u} (P : Specification S) (C : Set (Set S)) : Prop :=
  ∃ D : Set (Set S), IsComponent (SecondaryEdge P C) D ∧
    (∀ I ∈ D, PlainLayer P C I) ∧
    (∃ I ∈ D, ∃ K ∈ D, SecondaryEdge P C I K true) ∧
    ∃ I J K s, ProfileTriple P I J K ∧ J ∈ D ∧ K ∈ D ∧ {s} ∈ D ∧
      (AxProfile P s).Nonempty ∧ PositivePath (PrimaryEdge P) (AxProfile P s) I

namespace PlainLayer

variable {S : Type u} {P : Specification S} {C : Set (Set S)} {I J : Set S}

theorem active (h : PlainLayer P C I) : ActiveLayer P C I := by
  obtain ⟨D, hD, hp⟩ := h.1
  exact ⟨D, hD, false, hp⟩

theorem predecessor {b : Bool} (h : PlainLayer P C J) (e : SecondaryEdge P C I J b) :
    PlainLayer P C I := by
  obtain ⟨⟨D, hD, hp⟩, ⟨D', hD', hp'⟩⟩ := h
  cases b with
  | false => exact ⟨⟨D, hD, .cons e hp⟩, ⟨D', hD', .cons e hp'⟩⟩
  | true => exact ⟨⟨D', hD', .cons e hp'⟩, ⟨D, hD, .cons e hp⟩⟩

end PlainLayer

namespace FreeLayer

variable {S : Type u} {P : Specification S} {C : Set (Set S)} {I J : Set S}

theorem active {s : Bool} (h : FreeLayer P C I s) : ActiveLayer P C I := by
  obtain ⟨D, hD, hp⟩ := h.2
  exact ⟨D, hD, s, hp⟩

theorem sign_unique {s t : Bool} (h : FreeLayer P C I s) (k : FreeLayer P C I t) : s = t := by
  obtain ⟨hn, D, hD, hp⟩ := h
  obtain ⟨_, D', hD', hp'⟩ := k
  cases s <;> cases t
  · rfl
  · exact False.elim (hn ⟨⟨D, hD, hp⟩, ⟨D', hD', hp'⟩⟩)
  · exact False.elim (hn ⟨⟨D', hD', hp'⟩, ⟨D, hD, hp⟩⟩)
  · rfl

theorem edge_sign {s t b : Bool} (h : FreeLayer P C I s) (k : FreeLayer P C J t)
    (e : SecondaryEdge P C I J b) : s = Bool.xor b t := by
  obtain ⟨D, hD, hp⟩ := k.2
  exact h.sign_unique ⟨h.1, D, hD, .cons e hp⟩

theorem direct_sign {s : Bool} (h : FreeLayer P C I s) (hd : DirectLayer P C I) :
    s = false := h.sign_unique ⟨h.1, I, hd, .nil I⟩

end FreeLayer

namespace Expr

variable {S : Type u}

@[simp] theorem normalForm_idem (M : Expr S) : M.normalForm.normalForm = M.normalForm := by
  classical
  by_cases h : WeaklyNormalizing M
  · exact normalForm_of_normal (normalForm_spec h).2
  · simp only [normalForm, dif_neg h]

theorem normalForm_rename {M : Expr S} (h : WeaklyNormalizing M) (ρ : Nat → Nat) :
    (M.rename ρ).normalForm = M.normalForm.rename ρ :=
  normalForm_eq ((normalForm_spec h).1.rename ρ) ((normalForm_spec h).2.rename ρ)

end Expr

namespace HasType

variable {S : Type u} {P : Specification S} {Γ : List (Expr S)}

theorem lookup_sorted (hΓ : ValidContext P Γ) {n : Nat} {A : Expr S}
    (hn : Lookup Γ n A) : ∃ s, HasType P Γ A (.sort s) := by
  induction hΓ generalizing n A with
  | nil => cases hn
  | cons hΓ hB ih =>
      cases hn with
      | zero => exact ⟨_, .weaken hB hB⟩
      | succ _ hn =>
          obtain ⟨s, hs⟩ := ih hn
          exact ⟨s, .weaken hs hB⟩

theorem neutral_type_sorted {M A : Expr S} (hn : Neutral M)
    (ht : HasType P Γ M A) : ∃ s, HasType P Γ A (.sort s) := by
  cases hn with
  | var n =>
      obtain ⟨D, hD, hc⟩ := ht.generation
      obtain ⟨s, hs⟩ := lookup_sorted ht.valid hD
      obtain ⟨t, rfl⟩ | hA := ht.regularity
      · obtain ⟨Q, hDQ, hsQ⟩ := (show Converts D (.sort t) from .symm _ _ hc).join
        have heq := (Normal.sort t).reduces_eq hsQ
        subst Q
        exact ⟨s, hs.subject_reduces hDQ⟩
      · exact hA
  | app _ => exact ht.application_type_sorted

end HasType

namespace Profile

variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)}

@[simp] theorem normalForm (T : Expr S) : Profile P Γ T.normalForm = Profile P Γ T := by
  simp only [Profile, Expr.normalForm_idem]

theorem of_normal {T : Expr S} (hn : Normal T) :
    Profile P Γ T = {s | HasType P Γ T (.sort s)} := by
  simp only [Profile, Expr.normalForm_of_normal hn]

theorem sort (hΓ : ValidContext P Γ) (s : S) :
    Profile P Γ (.sort s) = AxProfile P s := by
  rw [of_normal (Normal.sort s)]
  ext t
  constructor
  · intro h
    obtain ⟨u, hu, hc⟩ := h.generation
    have he := hc.sort_inj
    subst u
    exact hu
  · exact HasType.sort_of_valid hΓ

theorem neutral {M : Expr S} {s : S} (hn : Normal M) (hne : Neutral M)
    (ht : HasType P Γ M (.sort s)) : Profile P Γ M = {s} := by
  rw [of_normal hn]
  ext t
  constructor
  · intro h
    exact (ht.neutral_unique hne h).sort_inj.symm
  · intro h
    have he : t = s := h
    subst t
    exact ht

theorem neutral_axiom {M : Expr S} {s : S} (hne : Neutral M)
    (ht : HasType P Γ M (.sort s)) : (AxProfile P s).Nonempty := by
  obtain ⟨t, ht⟩ := ht.neutral_type_sorted hne
  obtain ⟨u, hu, hc⟩ := ht.generation
  exact ⟨u, hu⟩

theorem pi {A B : Expr S} (hnA : Normal A) (hnB : Normal B) :
    Profile P Γ (.pi A B) = OutProfile P (Profile P Γ A) (Profile P (A :: Γ) B) := by
  rw [of_normal (hnA.pi hnB), of_normal hnA, of_normal hnB]
  ext s
  constructor
  · intro ht
    obtain ⟨a, b, c, hA, hB, hr, hc⟩ := ht.generation_pi
    have he := hc.sort_inj
    subst c
    exact ⟨a, hA, b, hB, hr⟩
  · rintro ⟨a, hA, b, hB, hr⟩
    exact .product hA hB hr

theorem converts {A B : Expr S} (hA : WeaklyNormalizing A) (hB : WeaklyNormalizing B)
    (hc : Converts A B) : Profile P Γ A = Profile P Γ B := by
  simp only [Profile, Expr.normalForm_converts hA hB hc]

theorem growth (hw : SystemWeaklyNormalizing P) {T : Expr S}
    (hT : WeaklyNormalizing T) (hΔ : ValidContext P Δ) (σ : Nat → Expr S)
    (hσ : TypedSubstitution P Γ Δ σ) : Profile P Γ T ⊆ Profile P Δ (T.subst σ) := by
  intro s hs
  have ht : HasType P Δ (T.normalForm.subst σ) (.sort s) :=
    hs.subst hΔ σ hσ
  have hr := (Expr.normalForm_spec hT).1.subst σ
  have hrn := (Expr.normalForm_spec (ht.weaklyNormalizing hw)).1
  have hn := (Expr.normalForm_spec (ht.weaklyNormalizing hw)).2
  have heq := Expr.normalForm_eq (hr.trans hrn) hn
  change HasType P Δ (T.subst σ).normalForm (.sort s)
  rw [heq]
  exact ht.normalForm hw

theorem feasible {T : Expr S} (hT : WeaklyNormalizing T)
    (hne : (Profile P Γ T).Nonempty) : FeasibleProfile P (Profile P Γ T) := by
  obtain ⟨s, hs⟩ := hne
  exact ⟨⟨s, hs⟩, Γ, T.normalForm, hs.valid, (Expr.normalForm_spec hT).2, normalForm T⟩

end Profile

/-! Finite component order for the exact signed graphs of the manuscript. -/
namespace Reach
variable {V : Type u} (E : V → V → Bool → Prop)

def component (v : V) : Set V := {w | Reach E v w ∧ Reach E w v}

theorem mem_component (v : V) : v ∈ component E v := ⟨.refl v, .refl v⟩

theorem component_isComponent (v : V) : IsComponent E (component E v) :=
  ⟨v, mem_component E v, fun _ => Iff.rfl⟩

theorem component_eq {v w : V} (h : Reach E v w) (k : Reach E w v) :
    component E v = component E w := by
  ext z
  exact ⟨fun hz => ⟨k.trans hz.1, hz.2.trans h⟩,
    fun hz => ⟨h.trans hz.1, hz.2.trans k⟩⟩

variable [Fintype V]
open Classical

noncomputable def predecessors (v : V) : Finset V := Finset.univ.filter fun w => Reach E w v
noncomputable def rank (v : V) : Nat := (predecessors E v).card

@[simp] theorem mem_predecessors {v w : V} : w ∈ predecessors E v ↔ Reach E w v := by
  simp [predecessors]

theorem rank_mono {v w : V} (h : Reach E v w) : rank E v ≤ rank E w := by
  apply Finset.card_le_card
  intro z hz
  exact (mem_predecessors E).mpr (((mem_predecessors E).mp hz).trans h)

theorem reverse_of_rank_eq {v w : V} (h : Reach E v w) (he : rank E v = rank E w) :
    Reach E w v := by
  have hs : predecessors E v ⊆ predecessors E w := by
    intro z hz
    exact (mem_predecessors E).mpr (((mem_predecessors E).mp hz).trans h)
  have he' := Finset.eq_of_subset_of_card_le hs (le_of_eq he.symm)
  apply (mem_predecessors E).mp
  rw [he']
  exact (mem_predecessors E).mpr (.refl _)

theorem component_eq_of_rank_eq {v w : V} (h : Reach E v w)
    (he : rank E v = rank E w) : component E v = component E w :=
  component_eq E h (reverse_of_rank_eq E h he)

end Reach

namespace PlainLayer
variable {S : Type u} {P : Specification S} {C : Set (Set S)} {I J : Set S}

theorem predecessor_path (h : PlainLayer P C J) (hp : Reach (SecondaryEdge P C) I J) :
    PlainLayer P C I := by
  obtain ⟨b, hp⟩ := hp
  induction hp with
  | nil => exact h
  | cons he _ ih => exact (ih h).predecessor he

theorem component_plain (h : PlainLayer P C I) :
    ∀ J ∈ Reach.component (SecondaryEdge P C) I, PlainLayer P C J := by
  intro J hJ
  exact h.predecessor_path hJ.2
end PlainLayer

namespace IsComponent
variable {V : Type u} {E : V → V → Bool → Prop} {C : Set V}
open Classical

noncomputable def signing (hc : IsComponent E C) (v : V) : Bool :=
  if h : v ∈ C then (hc.connected hc.choose_spec.1 h).choose else false

theorem signing_path (hc : IsComponent E C) {v : V} (hv : v ∈ C) :
    SignedPath E hc.choose v (hc.signing v) := by
  unfold signing
  rw [dif_pos hv]
  exact (hc.connected hc.choose_spec.1 hv).choose_spec

theorem signing_cross (hc : IsComponent E C)
    (hn : ∀ v ∈ C, ¬ SignedPath E v v true)
    {v w : V} {p : Bool} (hv : v ∈ C) (hw : w ∈ C) (hp : SignedPath E v w p) :
    hc.signing w = Bool.xor (hc.signing v) p := by
  exact (hc.signing_path hw).parity_unique ((hc.signing_path hv).append hp)
    (hc.connected hw hc.choose_spec.1) (hn _ hc.choose_spec.1)
end IsComponent
end S_wpc_barendregt_geuvers_klop

end OMA




namespace OMA
/-! Finite simultaneous normal data witnesses.
Feasibility is semantic, so these lemmas do not assume a profile-generation
conjecture. The extra inhabitants are genuine fresh context variables. -/
namespace S_wpc_barendregt_geuvers_klop

section
universe u

namespace Lookup
variable {S : Type u} {Γ Δ : List (Expr S)} {n : Nat} {A : Expr S}
theorem append_right (h : Lookup Γ n A) (Δ : List (Expr S)) : Lookup (Γ ++ Δ) n A := by
  induction h with
  | zero => exact .zero _ _
  | succ C h ih => exact .succ C ih

theorem append_left (h : Lookup Δ n A) (Γ : List (Expr S)) :
    Lookup (Γ ++ Δ) (n + Γ.length) (A.rename (fun i => i + Γ.length)) := by
  induction Γ with
  | nil => simpa only [List.length_nil, List.nil_append, Nat.add_zero, ← Function.id_def, Expr.rename_id] using h
  | cons B Γ ih =>
      have hh := Lookup.succ B ih
      simpa only [List.length_cons, List.cons_append, Expr.rename_comp, Function.comp_def,
        Nat.add_assoc, Nat.succ_eq_add_one] using hh
end Lookup

namespace ValidContext
variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)}
theorem append (hΓ : ValidContext P Γ) (hΔ : ValidContext P Δ) : ValidContext P (Γ ++ Δ) := by
  induction hΓ with
  | nil => exact hΔ
  | cons hΓ hA ih =>
      apply ValidContext.cons ih
      have hh := hA.rename ih id (fun n A hn => by
        simpa only [Expr.rename_id, id_eq] using HasType.lookup ih (hn.append_right Δ))
      simpa only [Expr.rename_id] using hh
end ValidContext

namespace HasType
variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)} {M A : Expr S}
theorem append_right (h : HasType P Γ M A) (hΔ : ValidContext P Δ) :
    HasType P (Γ ++ Δ) M A := by
  have hv := h.valid.append hΔ
  simpa only [Expr.rename_id] using h.rename hv id (fun n B hn => by
    simpa only [Expr.rename_id, id_eq] using HasType.lookup hv (hn.append_right Δ))

theorem append_left (h : HasType P Δ M A) (hΓ : ValidContext P Γ) :
    HasType P (Γ ++ Δ) (M.rename (fun i => i + Γ.length)) (A.rename (fun i => i + Γ.length)) :=
  h.rename (hΓ.append h.valid) _ (fun _ _ hn => HasType.lookup (hΓ.append h.valid) (hn.append_left Γ))
end HasType

/-- An actual normal witness of a feasible profile, with a declared inhabitant.
All the sorting judgments, rather than one selected sort, are retained. -/
def HasWitness {S : Type u} (P : Specification S) (Γ : List (Expr S)) (I : Set S) : Prop :=
  ∃ T e : Expr S, Normal T ∧ (∀ s ∈ I, HasType P Γ T (.sort s)) ∧ HasType P Γ e T

namespace HasWitness
variable {S : Type u} {P : Specification S} {Γ Δ : List (Expr S)} {I : Set S}
theorem append_left (h : HasWitness P Δ I) (hΓ : ValidContext P Γ) : HasWitness P (Γ ++ Δ) I := by
  obtain ⟨T, e, hT, hs, he⟩ := h
  exact ⟨_, _, hT.rename _, fun s hi => (hs s hi).append_left hΓ, he.append_left hΓ⟩

theorem append_right (h : HasWitness P Γ I) (hΔ : ValidContext P Δ) : HasWitness P (Γ ++ Δ) I := by
  obtain ⟨T, e, hT, hs, he⟩ := h
  exact ⟨T, e, hT, fun s hi => (hs s hi).append_right hΔ, he.append_right hΔ⟩
end HasWitness

namespace FeasibleProfile
variable {S : Type u} {P : Specification S} {I : Set S}
theorem witness (h : FeasibleProfile P I) : ∃ Γ, ValidContext P Γ ∧ HasWitness P Γ I := by
  obtain ⟨⟨s, hs⟩, Γ, T, hΓ, hn, hp⟩ := h
  have ht : ∀ a ∈ I, HasType P Γ T (.sort a) := by
    intro a ha
    rw [← hp] at ha
    simpa only [Profile, Set.mem_ofPred_eq, Expr.normalForm_of_normal hn] using ha
  exact ⟨T :: Γ, .cons hΓ (ht s hs), _, _, hn.rename _,
    fun a ha => .weaken (ht a ha) (ht s hs), .var (ht s hs)⟩

theorem finite_witnesses (F : Finset (Set S)) (hF : ∀ I ∈ F, FeasibleProfile P I) :
    ∃ Γ, ValidContext P Γ ∧ ∀ I ∈ F, HasWitness P Γ I := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨[], .nil, by simp⟩
  | @insert I F hi ih =>
      obtain ⟨Γ, hv, hw⟩ := ih (fun J hJ => hF J (Finset.mem_insert_of_mem hJ))
      obtain ⟨Δ, hd, hI⟩ := (hF I (Finset.mem_insert_self _ _)).witness
      refine ⟨Δ ++ Γ, hd.append hv, ?_⟩
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · exact hI.append_right hv
      · exact (hw J hJ).append_left hd
end FeasibleProfile
end
end S_wpc_barendregt_geuvers_klop
end OMA
namespace OMA.S_wpc_barendregt_geuvers_klop
universe u
private theorem feq {S : Type u} (P : Specification S) :
    (fun (i : Set S) => i.Nonempty ∧ ∃ Γ t, ValidContext P Γ ∧ Normal t ∧ i = {s | HasType P Γ t (.sort s)}) = FeasibleProfile P := by
  funext i
  apply propext
  constructor <;> rintro ⟨hn,Γ,t,hg,ht,he⟩ <;> refine ⟨hn,Γ,t,hg,ht,?_⟩ <;> simpa [Profile,Expr.normalForm_of_normal ht] using he.symm
end OMA.S_wpc_barendregt_geuvers_klop
open OMA.S_wpc_barendregt_geuvers_klop
theorem OMA.solution : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n P
  let F := Finset.univ.filter (FeasibleProfile P)
  obtain ⟨Γ, hv, hw⟩ := FeasibleProfile.finite_witnesses (P := P) F (by simp only [F, Finset.mem_filter]; tauto)
  refine ⟨Γ, hv, ?_⟩
  intro i hi
  have h : FeasibleProfile P i := by rw [← feq]; exact hi
  exact hw i (by simp [F,h])
