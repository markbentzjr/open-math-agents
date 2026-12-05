import OMAStatements.S_oeis_a045739

namespace OMA.P045739

open OMA.S_oeis_a045739

lemma L1 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B) :
    (Nat.choose A' B' : ℚ) * ((A' : ℚ) - (B' : ℚ)) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  by_cases h : B ≤ A + 1
  · have h1 := Nat.choose_mul_succ_eq A B
    have q : (Nat.choose A B : ℚ) * ((A : ℚ) + 1)
        = (Nat.choose (A + 1) B : ℚ) * (((A + 1 - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination -q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L2 (A B A' B' : ℕ) (hA : A' = A) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (Nat.choose A B : ℚ) * ((A : ℚ) - (B : ℚ)) := by
  rw [hA, hB]
  by_cases h : B ≤ A
  · have h1 := Nat.choose_succ_right_eq A B
    have q : (Nat.choose A (B + 1) : ℚ) * ((B : ℚ) + 1)
        = (Nat.choose A B : ℚ) * (((A - B : ℕ)) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub h] at q
    push_cast at q ⊢
    linear_combination q
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma L3 (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B + 1) :
    (Nat.choose A' B' : ℚ) * (B' : ℚ) = (A' : ℚ) * (Nat.choose A B : ℚ) := by
  rw [hA, hB]
  have h1 := Nat.add_one_mul_choose_eq A B
  have q : ((A : ℚ) + 1) * (Nat.choose A B : ℚ)
      = (Nat.choose (A + 1) (B + 1) : ℚ) * ((B : ℚ) + 1) := by exact_mod_cast h1
  push_cast at q ⊢
  linear_combination -q

/-- Polynomial expressions in two variables with integer coefficients. -/
inductive PE where
  | c : ℤ → PE
  | x : PE
  | y : PE
  | add : PE → PE → PE
  | mul : PE → PE → PE

/-- Evaluation of a polynomial expression. -/
def PE.ev (X Y : ℚ) : PE → ℚ
  | .c n => (n : ℚ)
  | .x => X
  | .y => Y
  | .add p q => PE.ev X Y p + PE.ev X Y q
  | .mul p q => PE.ev X Y p * PE.ev X Y q

/-- Substitution of `y + 1` for `y`. -/
def PE.shift : PE → PE
  | .c n => .c n
  | .x => .x
  | .y => .add .y (.c 1)
  | .add p q => .add (PE.shift p) (PE.shift q)
  | .mul p q => .mul (PE.shift p) (PE.shift q)

theorem PE.ev_shift (X Y : ℚ) (p : PE) : PE.ev X (Y + 1) p = PE.ev X Y (PE.shift p) := by
  induction p with
  | c n => simp [PE.ev, PE.shift]
  | x => simp [PE.ev, PE.shift]
  | y => simp [PE.ev, PE.shift]
  | add p q hp hq => simp only [PE.ev, PE.shift, hp, hq]
  | mul p q hp hq => simp only [PE.ev, PE.shift, hp, hq]

theorem PE.ev_y_mul (X : ℚ) (p : PE) : PE.ev X 0 (PE.mul PE.y p) = 0 := by
  simp [PE.ev]

/-- Value of a coefficient list in one variable. -/
def ev1 (X : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: p => (a : ℚ) + X * ev1 X p

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

def smul1 (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: q => (a * b) :: smul1 a q

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

theorem ev1_add1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (add1 p q) = ev1 X p + ev1 X q
  | [], q => by simp [add1, ev1]
  | a :: p, [] => by simp [add1, ev1]
  | a :: p, b :: q => by
      simp only [add1, ev1, ev1_add1 X p q]
      push_cast
      ring

theorem ev1_smul1 (X : ℚ) (a : ℤ) : ∀ q : List ℤ, ev1 X (smul1 a q) = (a : ℚ) * ev1 X q
  | [] => by simp [smul1, ev1]
  | b :: q => by
      simp only [smul1, ev1, ev1_smul1 X a q]
      push_cast
      ring

theorem ev1_mul1 (X : ℚ) : ∀ p q : List ℤ, ev1 X (mul1 p q) = ev1 X p * ev1 X q
  | [], q => by simp [mul1, ev1]
  | a :: p, q => by
      simp only [mul1, ev1_add1, ev1_smul1, ev1, ev1_mul1 X p q]
      push_cast
      ring

/-- Value of a coefficient table in two variables. -/
def ev2 (X Y : ℚ) : List (List ℤ) → ℚ
  | [] => 0
  | a :: p => ev1 X a + Y * ev2 X Y p

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q

def smul2 (a : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | b :: q => mul1 a b :: smul2 a q

def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: p, q => add2 (smul2 a q) ([] :: mul2 p q)

theorem ev2_add2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (add2 p q) = ev2 X Y p + ev2 X Y q
  | [], q => by simp [add2, ev2]
  | a :: p, [] => by simp [add2, ev2]
  | a :: p, b :: q => by
      simp only [add2, ev2, ev1_add1, ev2_add2 X Y p q]
      ring

theorem ev2_smul2 (X Y : ℚ) (a : List ℤ) :
    ∀ q : List (List ℤ), ev2 X Y (smul2 a q) = ev1 X a * ev2 X Y q
  | [] => by simp [smul2, ev2]
  | b :: q => by
      simp only [smul2, ev2, ev1_mul1, ev2_smul2 X Y a q]
      ring

theorem ev2_mul2 (X Y : ℚ) :
    ∀ p q : List (List ℤ), ev2 X Y (mul2 p q) = ev2 X Y p * ev2 X Y q
  | [], q => by simp [mul2, ev2]
  | a :: p, q => by
      simp only [mul2, ev2_add2, ev2_smul2, ev2, ev1, ev2_mul2 X Y p q]
      ring

/-- Strict copy of a coefficient list (continuation passing, forces every entry). -/
def frK {α : Type} : List ℤ → (List ℤ → α) → α
  | [], K => K []
  | a :: p, K => frK p (fun r =>
      match a with
      | Int.ofNat 0 => K ((0 : ℤ) :: r)
      | Int.ofNat (n + 1) => K (Int.ofNat (n + 1) :: r)
      | Int.negSucc 0 => K (Int.negSucc 0 :: r)
      | Int.negSucc (n + 1) => K (Int.negSucc (n + 1) :: r))

theorem frK_eq {α : Type} (l : List ℤ) : ∀ K : List ℤ → α, frK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [frK, ih]
    split <;> rfl

/-- Strict copy of a coefficient table. -/
def ftK {α : Type} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], K => K []
  | a :: p, K => ftK p (fun r => frK a (fun b => K (b :: r)))

theorem ftK_eq {α : Type} (l : List (List ℤ)) : ∀ K : List (List ℤ) → α, ftK l K = K l := by
  induction l with
  | nil => intro K; rfl
  | cons a p ih =>
    intro K
    simp only [ftK, ih, frK_eq]

/-- Strict copy of a coefficient table. -/
def sT (t : List (List ℤ)) : List (List ℤ) := ftK t (fun r => r)

theorem sT_eq (t : List (List ℤ)) : sT t = t := by
  unfold sT
  rw [ftK_eq]

/-- Coefficient table of a polynomial expression. -/
def PE.nf : PE → List (List ℤ)
  | .c n => [[n]]
  | .x => [[0, 1]]
  | .y => [[], [1]]
  | .add p q => sT (add2 (PE.nf p) (PE.nf q))
  | .mul p q => sT (mul2 (PE.nf p) (PE.nf q))

theorem PE.ev_nf (X Y : ℚ) (p : PE) : ev2 X Y (PE.nf p) = PE.ev X Y p := by
  induction p with
  | c n => simp [PE.nf, PE.ev, ev2, ev1]
  | x => simp [PE.nf, PE.ev, ev2, ev1]
  | y => simp [PE.nf, PE.ev, ev2, ev1]
  | add p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_add2, hp, hq]
  | mul p q hp hq => simp only [PE.nf, PE.ev, sT_eq, ev2_mul2, hp, hq]

def z1 : List ℤ → Bool
  | [] => true
  | a :: p => (a == 0) && z1 p

def z2 : List (List ℤ) → Bool
  | [] => true
  | a :: p => z1 a && z2 p

theorem ev1_z1 (X : ℚ) : ∀ p : List ℤ, z1 p = true → ev1 X p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z1, Bool.and_eq_true, beq_iff_eq] at h
      simp [ev1, h.1, ev1_z1 X p h.2]

theorem ev2_z2 (X Y : ℚ) : ∀ p : List (List ℤ), z2 p = true → ev2 X Y p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [z2, Bool.and_eq_true] at h
      simp [ev2, ev1_z1 X a h.1, ev2_z2 X Y p h.2]

theorem PE.zero_of (p : PE) (h : z2 (PE.nf p) = true) (X Y : ℚ) : PE.ev X Y p = 0 := by
  rw [← PE.ev_nf]
  exact ev2_z2 X Y _ h

theorem PE.eq_of (p q : PE) (h : z2 (PE.nf (PE.add p (PE.mul (PE.c (-1)) q))) = true)
    (X Y : ℚ) : PE.ev X Y p = PE.ev X Y q := by
  have h0 := PE.zero_of _ h X Y
  simp only [PE.ev] at h0
  push_cast at h0
  linarith

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  ((k : ℚ) * (1 / ((1 : ℚ) + (N : ℚ) + (k : ℚ)))) * (Nat.choose (N + 1) (k + 1) : ℚ) * (Nat.choose (N + 2 * k) (k) : ℚ)

def tDen : PE := PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2))))))))))

def tNum : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c (-1)) (PE.y)) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.add (PE.add (PE.c (-11004440536800)) (PE.mul PE.x (PE.add (PE.c (-37774949273520)) (PE.mul PE.x (PE.add (PE.c (-54902043364642)) (PE.mul PE.x (PE.add (PE.c (-44818281596337)) (PE.mul PE.x (PE.add (PE.c (-22799426674686)) (PE.mul PE.x (PE.add (PE.c (-7528961406075)) (PE.mul PE.x (PE.add (PE.c (-1618996209978)) (PE.mul PE.x (PE.add (PE.c (-219104498403)) (PE.mul PE.x (PE.add (PE.c (-16963203494)) (PE.mul PE.x (PE.c (-573215265)))))))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-9067561202760)) (PE.mul PE.x (PE.add (PE.c (-22081574833022)) (PE.mul PE.x (PE.add (PE.c (-23639347855839)) (PE.mul PE.x (PE.add (PE.c (-14464274535029)) (PE.mul PE.x (PE.add (PE.c (-5508654968897)) (PE.mul PE.x (PE.add (PE.c (-1332364029902)) (PE.mul PE.x (PE.add (PE.c (-199329836555)) (PE.mul PE.x (PE.add (PE.c (-16834531983)) (PE.mul PE.x (PE.c (-613858013)))))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-354708239076)) (PE.mul PE.x (PE.add (PE.c 384750938316) (PE.mul PE.x (PE.add (PE.c 1579342829828) (PE.mul PE.x (PE.add (PE.c 1482608408719) (PE.mul PE.x (PE.add (PE.c 666451889886) (PE.mul PE.x (PE.add (PE.c 160740117962) (PE.mul PE.x (PE.add (PE.c 20084959522) (PE.mul PE.x (PE.c 1023944379))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 481528484388) (PE.mul PE.x (PE.add (PE.c 1085091498039) (PE.mul PE.x (PE.add (PE.c 1012182105058) (PE.mul PE.x (PE.add (PE.c 495591469326) (PE.mul PE.x (PE.add (PE.c 133357600521) (PE.mul PE.x (PE.add (PE.c 18621923687) (PE.mul PE.x (PE.c 1053796461))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 25285333626) (PE.mul PE.x (PE.add (PE.c 6080250657) (PE.mul PE.x (PE.add (PE.c (-26761550680)) (PE.mul PE.x (PE.add (PE.c (-20789783626)) (PE.mul PE.x (PE.add (PE.c (-5661129926)) (PE.mul PE.x (PE.c (-539138183)))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-3951331758)) (PE.mul PE.x (PE.add (PE.c (-14185059012)) (PE.mul PE.x (PE.add (PE.c (-12214359980)) (PE.mul PE.x (PE.add (PE.c (-4134896659)) (PE.mul PE.x (PE.c (-497415471)))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 155217690) (PE.mul PE.x (PE.add (PE.c 291279303) (PE.mul PE.x (PE.add (PE.c 222647070) (PE.mul PE.x (PE.c 47406333))))))) (PE.mul PE.y (PE.add (PE.c (-51739230)) (PE.mul PE.x (PE.add (PE.c 34928855) (PE.mul PE.x (PE.c 16810375)))))))))))))))))))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tK1 : PE := PE.add (PE.c 6) (PE.x)

def tK2 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.add (PE.c 5) (PE.x)

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK7 : PE := PE.mul tK5 tK3

def tK8 : PE := PE.mul tK6 tK4

def tK9 : PE := PE.add (PE.c 4) (PE.x)

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.add (PE.c 3) (PE.x)

def tK14 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.c 2) (PE.x)

def tK18 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK19 : PE := PE.mul tK17 tK15

def tK20 : PE := PE.mul tK18 tK16

def tK21 : PE := PE.add (PE.c 2) (PE.y)

def tK22 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK23 : PE := PE.mul tK21 tOne

def tK24 : PE := PE.mul tK22 tOne

def tK25 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK26 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK27 : PE := PE.mul tK25 tOne

def tK28 : PE := PE.mul tK26 tOne

def tK29 : PE := PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK30 : PE := PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)

def tK31 : PE := PE.mul tK29 tK27

def tK32 : PE := PE.mul tK30 tK28

def tK33 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK34 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)

def tK35 : PE := PE.mul tK33 tK31

def tK36 : PE := PE.mul tK34 tK32

def tK37 : PE := PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK38 : PE := PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)

def tK39 : PE := PE.mul tK37 tK35

def tK40 : PE := PE.mul tK38 tK36

def tK41 : PE := PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK42 : PE := PE.add (PE.add (PE.c 1) (PE.x)) (PE.y)

def tK43 : PE := PE.mul tK41 tK39

def tK44 : PE := PE.mul tK42 tK40

def tK45 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)

def tK46 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK47 : PE := PE.mul tK45 tOne

def tK48 : PE := PE.mul tK46 tOne

def tK49 : PE := PE.add (PE.c 1) (PE.y)

def tK50 : PE := PE.add (PE.add (PE.c 7) (PE.x)) (PE.mul PE.y (PE.c 2))

def tK51 : PE := PE.mul tK49 tK47

def tK52 : PE := PE.mul tK50 tK48

def tK53 : PE := PE.add (PE.add (PE.c 1) (PE.x)) (PE.y)

def tK54 : PE := PE.y

def tK55 : PE := PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)

def tK56 : PE := PE.y

def tK57 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)

def tK58 : PE := PE.y

def tK59 : PE := PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)

def tK60 : PE := PE.y

def tK61 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK62 : PE := PE.y

def tK63 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)

def tK64 : PE := PE.y

def tK65 : PE := PE.mul (tK53) (PE.mul (tK19) (tK43))

def tK66 : PE := PE.mul (tK54) (PE.mul (tK20) (tK44))

def tK67 : PE := PE.add (PE.add (PE.c 1) (PE.x)) (PE.y)

def tK68 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))))))))

def tK69 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.y) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)))))))))))

def tK70 : PE := PE.mul (tK55) (PE.mul (tK15) (tK39))

def tK71 : PE := PE.mul (tK56) (PE.mul (tK16) (tK40))

def tK72 : PE := PE.add (PE.add (PE.c 2) (PE.x)) (PE.y)

def tK73 : PE := PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))))))

def tK74 : PE := PE.mul (PE.y) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y))))))))

def tK75 : PE := PE.mul (tK57) (PE.mul (tK11) (tK35))

def tK76 : PE := PE.mul (tK58) (PE.mul (tK12) (tK36))

def tK77 : PE := PE.add (PE.add (PE.c 3) (PE.x)) (PE.y)

def tK78 : PE := PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))))

def tK79 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.y) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)))))))

def tK80 : PE := PE.mul (tK59) (PE.mul (tK7) (tK31))

def tK81 : PE := PE.mul (tK60) (PE.mul (tK8) (tK32))

def tK82 : PE := PE.add (PE.add (PE.c 4) (PE.x)) (PE.y)

def tK83 : PE := PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))

def tK84 : PE := PE.mul (PE.y) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y))))

def tK85 : PE := PE.mul (tK61) (PE.mul (tK3) (tK27))

def tK86 : PE := PE.mul (tK62) (PE.mul (tK4) (tK28))

def tK87 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK88 : PE := PE.mul (PE.add (PE.c 6) (PE.x)) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))

def tK89 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.y) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))

def tK90 : PE := PE.mul (tK63) (PE.mul (tOne) (tOne))

def tK91 : PE := PE.mul (tK64) (PE.mul (tOne) (tOne))

def tK92 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK93 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK94 : PE := PE.mul ((PE.shift tDen)) (PE.mul (tK23) (tK51))

def tK95 : PE := PE.mul ((PE.shift tKn)) (PE.mul (tK24) (tK52))

def tK96 : PE := PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c 2) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 7) (PE.x)) (PE.mul PE.y (PE.c 2)))))

def tK97 : PE := PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))))))

def tK98 : PE := PE.mul (PE.y) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-19923744013920)) (PE.mul PE.x (PE.add (PE.c (-58394460270384)) (PE.mul PE.x (PE.add (PE.c (-75988602738810)) (PE.mul PE.x (PE.add (PE.c (-57329233527273)) (PE.mul PE.x (PE.add (PE.c (-27514430698573)) (PE.mul PE.x (PE.add (PE.c (-8682502532511)) (PE.mul PE.x (PE.add (PE.c (-1797187290550)) (PE.mul PE.x (PE.add (PE.c (-234915086007)) (PE.mul PE.x (PE.add (PE.c (-17577061507)) (PE.mul PE.x (PE.c (-573215265)))))))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-8250438420504)) (PE.mul PE.x (PE.add (PE.c (-18101410576902)) (PE.mul PE.x (PE.add (PE.c (-17610780328584)) (PE.mul PE.x (PE.add (PE.c (-10115832489414)) (PE.mul PE.x (PE.add (PE.c (-3800809984621)) (PE.mul PE.x (PE.add (PE.c (-957174575649)) (PE.mul PE.x (PE.add (PE.c (-155998528128)) (PE.mul PE.x (PE.add (PE.c (-14786643225)) (PE.mul PE.x (PE.c (-613858013)))))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 1203317639784) (PE.mul PE.x (PE.add (PE.c 3539759041755) (PE.mul PE.x (PE.add (PE.c 4336868965047) (PE.mul PE.x (PE.add (PE.c 2804006243346) (PE.mul PE.x (PE.add (PE.c 1027583757183) (PE.mul PE.x (PE.add (PE.c 213371059925) (PE.mul PE.x (PE.add (PE.c 23246348905) (PE.mul PE.x (PE.c 1023944379))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 544449982062) (PE.mul PE.x (PE.add (PE.c 974610006532) (PE.mul PE.x (PE.add (PE.c 788033607063) (PE.mul PE.x (PE.add (PE.c 372031494892) (PE.mul PE.x (PE.add (PE.c 105738926107) (PE.mul PE.x (PE.add (PE.c 16465370955) (PE.mul PE.x (PE.c 1053796461))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 6046067136) (PE.mul PE.x (PE.add (PE.c (-59253344933)) (PE.mul PE.x (PE.add (PE.c (-83905281405)) (PE.mul PE.x (PE.add (PE.c (-40753171926)) (PE.mul PE.x (PE.add (PE.c (-8148207281)) (PE.mul PE.x (PE.c (-539138183)))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-4106549448)) (PE.mul PE.x (PE.add (PE.c (-11703877239)) (PE.mul PE.x (PE.add (PE.c (-10525459685)) (PE.mul PE.x (PE.add (PE.c (-3850458661)) (PE.mul PE.x (PE.c (-497415471)))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-206956920)) (PE.mul PE.x (PE.add (PE.c 535781288) (PE.mul PE.x (PE.add (PE.c 340319695) (PE.mul PE.x (PE.c 47406333))))))) (PE.mul PE.y (PE.add (PE.c (-51739230)) (PE.mul PE.x (PE.add (PE.c 34928855) (PE.mul PE.x (PE.c 16810375))))))))))))))))))))

def tK99 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2))))))))))))

def tK100 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)

def tK101 : PE := PE.mul (PE.c (-25)) (PE.mul (PE.add (PE.c (-1)) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 10347846) (PE.mul PE.x (PE.c 3362075)))))

def tK102 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))))

def tK103 : PE := PE.mul (PE.c 5) (PE.add (PE.c 103478460) (PE.mul PE.x (PE.add (PE.c 123001301) (PE.mul PE.x (PE.add (PE.c 106411233) (PE.mul PE.x (PE.c 25384204)))))))

def tK104 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))))))

def tK105 : PE := PE.mul (PE.c 4) (PE.add (PE.c 733889345) (PE.mul PE.x (PE.add (PE.c 1235572439) (PE.mul PE.x (PE.add (PE.c 715861066) (PE.mul PE.x (PE.c 137297737)))))))

def tK106 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))))))))

def tK107 : PE := PE.mul (PE.c (-2)) (PE.add (PE.c (-1252499592)) (PE.mul PE.x (PE.add (PE.c (-854947867)) (PE.mul PE.x (PE.add (PE.c (-110751977)) (PE.mul PE.x (PE.c 8750238)))))))

def tK108 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))))))))))

def tK109 : PE := PE.mul (PE.c (-2)) (PE.mul (PE.add (PE.c 9) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 18249828) (PE.mul PE.x (PE.add (PE.c 4314623) (PE.mul PE.x (PE.c 168044))))))

def tK110 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 3) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c 4) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.mul PE.y (PE.c 2)))))))))))

def tK111 : PE := PE.mul (PE.c (-8)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 11) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 14709) (PE.mul PE.x (PE.c 42011)))))

def tK112 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y))

def tK113 : PE := PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.add (PE.c 1) (PE.x)) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 2) (PE.x)) (PE.mul PE.y (PE.c 2))))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))

lemma ne1 (m k : ℕ) : ((1 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne2 (m k : ℕ) : ((2 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne3 (m k : ℕ) : ((3 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne4 (m k : ℕ) : ((4 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne5 (m k : ℕ) : ((5 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne6 (m k : ℕ) : ((6 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne7 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))
  all_goals push_cast
  all_goals positivity

lemma ne8 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  simp only [tDen, PE.shift, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))
  all_goals push_cast
  all_goals positivity

lemma ne9 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK67 ≠ 0 := by
  simp only [tK67, PE.ev]
  push_cast
  positivity

lemma ne10 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK72 ≠ 0 := by
  simp only [tK72, PE.ev]
  push_cast
  positivity

lemma ne11 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK77 ≠ 0 := by
  simp only [tK77, PE.ev]
  push_cast
  positivity

lemma ne12 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK82 ≠ 0 := by
  simp only [tK82, PE.ev]
  push_cast
  positivity

lemma ne13 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK87 ≠ 0 := by
  simp only [tK87, PE.ev]
  push_cast
  positivity

lemma ne14 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK96 ≠ 0 := by
  simp only [tK96, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))
  all_goals push_cast
  all_goals positivity

lemma ne15 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK99 ≠ 0 := by
  simp only [tK99, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((-25 : ℚ) * ((-1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((10347846 : ℚ) + ((3362075 : ℚ) * (m : ℚ)))) * T (m) k + ((5 : ℚ) * ((103478460 : ℚ) + ((25384204 : ℚ) * (m : ℚ) ^ 3) + ((106411233 : ℚ) * (m : ℚ) ^ 2) + ((123001301 : ℚ) * (m : ℚ)))) * T (m + 1) k + ((4 : ℚ) * ((733889345 : ℚ) + ((137297737 : ℚ) * (m : ℚ) ^ 3) + ((715861066 : ℚ) * (m : ℚ) ^ 2) + ((1235572439 : ℚ) * (m : ℚ)))) * T (m + 2) k + ((-2 : ℚ) * ((-1252499592 : ℚ) + ((-854947867 : ℚ) * (m : ℚ)) + ((-110751977 : ℚ) * (m : ℚ) ^ 2) + ((8750238 : ℚ) * (m : ℚ) ^ 3))) * T (m + 3) k + ((-2 : ℚ) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((18249828 : ℚ) + ((168044 : ℚ) * (m : ℚ) ^ 2) + ((4314623 : ℚ) * (m : ℚ)))) * T (m + 4) k + ((-8 : ℚ) * ((5 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((14709 : ℚ) + ((42011 : ℚ) * (m : ℚ)))) * T (m + 5) k
      = G m (k + 1) - G m k := by
  have fb0 : (Nat.choose (m + 6) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 6) (k + 1) : ℚ) := mul_comm _ _
  have f1 : (Nat.choose ((m + 5) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    rw [show (m + 5) + 1 = m + 6 from by ring]
    exact fb0
  have hf2 := L1 ((m + 4) + 1) (k + 1) (m + 6) (k + 1) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose ((m + 4) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose ((m + 4) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf3 := L1 ((m + 3) + 1) (k + 1) ((m + 4) + 1) (k + 1) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose ((m + 3) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose ((m + 4) + 1) (k + 1) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose ((m + 3) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f2
  have hf4 := L1 ((m + 2) + 1) (k + 1) ((m + 3) + 1) (k + 1) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose ((m + 2) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose ((m + 3) + 1) (k + 1) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose ((m + 2) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f3
  have hf5 := L1 ((m + 1) + 1) (k + 1) ((m + 2) + 1) (k + 1) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose ((m + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose ((m + 2) + 1) (k + 1) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose ((m + 1) + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f4
  have hf6 := L1 (m + 1) (k + 1) ((m + 1) + 1) (k + 1) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose (m + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose ((m + 1) + 1) (k + 1) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf6
  have f6 : (Nat.choose (m + 1) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK15) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK18) * f5
  have hf7 := L2 (m + 6) (k + 1) (m + 6) ((k + 1) + 1) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (m + 6) ((k + 1) + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf7
  have f7 : (Nat.choose (m + 6) ((k + 1) + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + 6) (k + 1) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK22) * fb0
  have fb1 : (Nat.choose (m + 2 * k + 5) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := mul_comm _ _
  have f8 : (Nat.choose ((m + 5) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    rw [show (m + 5) + 2 * k = m + 2 * k + 5 from by ring]
    exact fb1
  have hf9 := L1 ((m + 4) + 2 * k) (k) (m + 2 * k + 5) (k) (by ring) (by ring)
  push_cast at hf9
  have qf9 : (Nat.choose ((m + 4) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf9
  have f9 : (Nat.choose ((m + 4) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf9 + (PE.ev (m : ℚ) (k : ℚ) tK26) * fb1
  have hf10 := L1 ((m + 3) + 2 * k) (k) ((m + 4) + 2 * k) (k) (by ring) (by ring)
  push_cast at hf10
  have qf10 : (Nat.choose ((m + 3) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose ((m + 4) + 2 * k) (k) : ℚ) := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf10
  have f10 : (Nat.choose ((m + 3) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK31, tK32, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK27) * qf10 + (PE.ev (m : ℚ) (k : ℚ) tK30) * f9
  have hf11 := L1 ((m + 2) + 2 * k) (k) ((m + 3) + 2 * k) (k) (by ring) (by ring)
  push_cast at hf11
  have qf11 : (Nat.choose ((m + 2) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * (Nat.choose ((m + 3) + 2 * k) (k) : ℚ) := by
    simp only [tK33, tK34, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf11
  have f11 : (Nat.choose ((m + 2) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK35, tK36, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK31) * qf11 + (PE.ev (m : ℚ) (k : ℚ) tK34) * f10
  have hf12 := L1 ((m + 1) + 2 * k) (k) ((m + 2) + 2 * k) (k) (by ring) (by ring)
  push_cast at hf12
  have qf12 : (Nat.choose ((m + 1) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 * (Nat.choose ((m + 2) + 2 * k) (k) : ℚ) := by
    simp only [tK37, tK38, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf12
  have f12 : (Nat.choose ((m + 1) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK39, tK40, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK35) * qf12 + (PE.ev (m : ℚ) (k : ℚ) tK38) * f11
  have hf13 := L1 (m + 2 * k) (k) ((m + 1) + 2 * k) (k) (by ring) (by ring)
  push_cast at hf13
  have qf13 : (Nat.choose (m + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 * (Nat.choose ((m + 1) + 2 * k) (k) : ℚ) := by
    simp only [tK41, tK42, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf13
  have f13 : (Nat.choose (m + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK43, tK44, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK39) * qf13 + (PE.ev (m : ℚ) (k : ℚ) tK42) * f12
  have hf14 := L1 (m + 2 * k + 5) (k) (m + 2 * k + 6) (k) (by ring) (by ring)
  push_cast at hf14
  have qf14 : (Nat.choose (m + 2 * k + 6) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK45, tK46, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf14
  have f14 : (Nat.choose (m + 2 * k + 6) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK47, tK48, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf14 + (PE.ev (m : ℚ) (k : ℚ) tK46) * fb1
  have hf15 := L3 (m + 2 * k + 6) (k) (m + 2 * (k + 1) + 5) (k + 1) (by ring) (by ring)
  push_cast at hf15
  have qf15 : (Nat.choose (m + 2 * (k + 1) + 5) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 * (Nat.choose (m + 2 * k + 6) (k) : ℚ) := by
    simp only [tK49, tK50, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf15
  have f15 : (Nat.choose (m + 2 * (k + 1) + 5) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * (Nat.choose (m + 2 * k + 5) (k) : ℚ) := by
    simp only [tK51, tK52, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK47) * qf15 + (PE.ev (m : ℚ) (k : ℚ) tK50) * f14
  have hdhF0 : ((1 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne1 m k
  have hrhF0 : (1 : ℚ) / ((1 : ℚ) + (k : ℚ) + (m : ℚ)) * ((1 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF0).mp rfl
  have hphF0 : (1 : ℚ) * ((k : ℚ) * (1 / ((1 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK53 = PE.ev (m : ℚ) (k : ℚ) tK54 := by
    simp only [tK53, tK54, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF0
  have hdhF1 : ((2 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne2 m k
  have hrhF1 : (1 : ℚ) / ((2 : ℚ) + (k : ℚ) + (m : ℚ)) * ((2 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF1).mp rfl
  have hphF1 : (1 : ℚ) * ((k : ℚ) * (1 / ((2 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK55 = PE.ev (m : ℚ) (k : ℚ) tK56 := by
    simp only [tK55, tK56, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF1
  have hdhF2 : ((3 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne3 m k
  have hrhF2 : (1 : ℚ) / ((3 : ℚ) + (k : ℚ) + (m : ℚ)) * ((3 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF2).mp rfl
  have hphF2 : (1 : ℚ) * ((k : ℚ) * (1 / ((3 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK57 = PE.ev (m : ℚ) (k : ℚ) tK58 := by
    simp only [tK57, tK58, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF2
  have hdhF3 : ((4 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne4 m k
  have hrhF3 : (1 : ℚ) / ((4 : ℚ) + (k : ℚ) + (m : ℚ)) * ((4 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF3).mp rfl
  have hphF3 : (1 : ℚ) * ((k : ℚ) * (1 / ((4 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK59 = PE.ev (m : ℚ) (k : ℚ) tK60 := by
    simp only [tK59, tK60, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF3
  have hdhF4 : ((5 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne5 m k
  have hrhF4 : (1 : ℚ) / ((5 : ℚ) + (k : ℚ) + (m : ℚ)) * ((5 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF4).mp rfl
  have hphF4 : (1 : ℚ) * ((k : ℚ) * (1 / ((5 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK61 = PE.ev (m : ℚ) (k : ℚ) tK62 := by
    simp only [tK61, tK62, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF4
  have hdhF5 : ((6 : ℚ) + (k : ℚ) + (m : ℚ)) ≠ 0 := ne6 m k
  have hrhF5 : (1 : ℚ) / ((6 : ℚ) + (k : ℚ) + (m : ℚ)) * ((6 : ℚ) + (k : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF5).mp rfl
  have hphF5 : (1 : ℚ) * ((k : ℚ) * (1 / ((6 : ℚ) + (k : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK63 = PE.ev (m : ℚ) (k : ℚ) tK64 := by
    simp only [tK63, tK64, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF5
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne7 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne8 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK65 = PE.ev (m : ℚ) (k : ℚ) tK66 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK65, tK66, PE.ev]
    linear_combination ((Nat.choose (m + 1) (k + 1) : ℚ) * (Nat.choose (m + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 * PE.ev (m : ℚ) (k : ℚ) tK43) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK54 * (Nat.choose (m + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43) * f6 + (PE.ev (m : ℚ) (k : ℚ) tK54 * PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f13
  have e1hF0 := PE.eq_of tK65 (PE.mul tK68 tK67) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hF0
  have e2hF0 := PE.eq_of tK66 (PE.mul tK69 tK67) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hF0
  have hghF0 : PE.ev (m : ℚ) (k : ℚ) tK67 ≠ 0 := ne9 m k
  have hF0 : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK68 = PE.ev (m : ℚ) (k : ℚ) tK69 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghF0
    linear_combination hF0u - (T (m) k) * e1hF0 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hF0
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK70 = PE.ev (m : ℚ) (k : ℚ) tK71 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK70, tK71, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 1) + 1) (k + 1) : ℚ) * (Nat.choose ((m + 1) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tK39) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK56 * (Nat.choose ((m + 1) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK39) * f5 + (PE.ev (m : ℚ) (k : ℚ) tK56 * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f12
  have e1hF1 := PE.eq_of tK70 (PE.mul tK73 tK72) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hF1
  have e2hF1 := PE.eq_of tK71 (PE.mul tK74 tK72) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hF1
  have hghF1 : PE.ev (m : ℚ) (k : ℚ) tK72 ≠ 0 := ne10 m k
  have hF1 : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK73 = PE.ev (m : ℚ) (k : ℚ) tK74 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghF1
    linear_combination hF1u - (T (m + 1) k) * e1hF1 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hF1
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK75 = PE.ev (m : ℚ) (k : ℚ) tK76 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK75, tK76, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 2) + 1) (k + 1) : ℚ) * (Nat.choose ((m + 2) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tK35) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK58 * (Nat.choose ((m + 2) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK58 * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f11
  have e1hF2 := PE.eq_of tK75 (PE.mul tK78 tK77) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hF2
  have e2hF2 := PE.eq_of tK76 (PE.mul tK79 tK77) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hF2
  have hghF2 : PE.ev (m : ℚ) (k : ℚ) tK77 ≠ 0 := ne11 m k
  have hF2 : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK78 = PE.ev (m : ℚ) (k : ℚ) tK79 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghF2
    linear_combination hF2u - (T (m + 2) k) * e1hF2 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hF2
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK80 = PE.ev (m : ℚ) (k : ℚ) tK81 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK80, tK81, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 3) + 1) (k + 1) : ℚ) * (Nat.choose ((m + 3) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tK31) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK60 * (Nat.choose ((m + 3) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK60 * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f10
  have e1hF3 := PE.eq_of tK80 (PE.mul tK83 tK82) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hF3
  have e2hF3 := PE.eq_of tK81 (PE.mul tK84 tK82) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hF3
  have hghF3 : PE.ev (m : ℚ) (k : ℚ) tK82 ≠ 0 := ne12 m k
  have hF3 : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK83 = PE.ev (m : ℚ) (k : ℚ) tK84 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghF3
    linear_combination hF3u - (T (m + 3) k) * e1hF3 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hF3
  have hF4u : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK85 = PE.ev (m : ℚ) (k : ℚ) tK86 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK85, tK86, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 4) + 1) (k + 1) : ℚ) * (Nat.choose ((m + 4) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tK27) * hphF4 + (PE.ev (m : ℚ) (k : ℚ) tK62 * (Nat.choose ((m + 4) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK62 * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f9
  have e1hF4 := PE.eq_of tK85 (PE.mul tK88 tK87) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hF4
  have e2hF4 := PE.eq_of tK86 (PE.mul tK89 tK87) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hF4
  have hghF4 : PE.ev (m : ℚ) (k : ℚ) tK87 ≠ 0 := ne13 m k
  have hF4 : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK88 = PE.ev (m : ℚ) (k : ℚ) tK89 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghF4
    linear_combination hF4u - (T (m + 4) k) * e1hF4 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hF4
  have hF5u : T (m + 5) k * PE.ev (m : ℚ) (k : ℚ) tK90 = PE.ev (m : ℚ) (k : ℚ) tK91 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [T, tK90, tK91, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 5) + 1) (k + 1) : ℚ) * (Nat.choose ((m + 5) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF5 + (PE.ev (m : ℚ) (k : ℚ) tK64 * (Nat.choose ((m + 5) + 2 * k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK64 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 6) (k + 1) : ℚ)) * f8
  have hF5 := hF5u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK92 = PE.ev (m : ℚ) (k : ℚ) tK93 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [G, tK92, tK93, PE.ev]
    linear_combination ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (Nat.choose (m + 2 * k + 5) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 6) (k + 1) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK94 = PE.ev (m : ℚ) (k : ℚ) tK95 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    simp only [G, tK94, tK95, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination ((Nat.choose (m + 6) ((k + 1) + 1) : ℚ) * (Nat.choose (m + 2 * (k + 1) + 5) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 * PE.ev (m : ℚ) (k : ℚ) tK51) * hphG1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (Nat.choose (m + 2 * (k + 1) + 5) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51) * f7 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + 6) (k + 1) : ℚ)) * f15
  have e1hG1 := PE.eq_of tK94 (PE.mul tK97 tK96) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK95 (PE.mul tK98 tK96) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK96 ≠ 0 := ne14 m k
  have hG1 : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK97 = PE.ev (m : ℚ) (k : ℚ) tK98 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G m (k + 1)) * e1hG1 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK99 ≠ 0 := ne15 m k
  have EhF0 := PE.eq_of (PE.mul tK68 tK100) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK101 = ((-25 : ℚ) * ((-1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((10347846 : ℚ) + ((3362075 : ℚ) * (m : ℚ)))) := by
    simp only [tK101, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK73 tK102) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK103 = ((5 : ℚ) * ((103478460 : ℚ) + ((25384204 : ℚ) * (m : ℚ) ^ 3) + ((106411233 : ℚ) * (m : ℚ) ^ 2) + ((123001301 : ℚ) * (m : ℚ)))) := by
    simp only [tK103, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK78 tK104) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK105 = ((4 : ℚ) * ((733889345 : ℚ) + ((137297737 : ℚ) * (m : ℚ) ^ 3) + ((715861066 : ℚ) * (m : ℚ) ^ 2) + ((1235572439 : ℚ) * (m : ℚ)))) := by
    simp only [tK105, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK83 tK106) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK107 = ((-2 : ℚ) * ((-1252499592 : ℚ) + ((-854947867 : ℚ) * (m : ℚ)) + ((-110751977 : ℚ) * (m : ℚ) ^ 2) + ((8750238 : ℚ) * (m : ℚ) ^ 3))) := by
    simp only [tK107, PE.ev]
    push_cast
    ring
  have EhF4 := PE.eq_of (PE.mul tK88 tK108) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF4
  have hchF4 : PE.ev (m : ℚ) (k : ℚ) tK109 = ((-2 : ℚ) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((18249828 : ℚ) + ((168044 : ℚ) * (m : ℚ) ^ 2) + ((4314623 : ℚ) * (m : ℚ)))) := by
    simp only [tK109, PE.ev]
    push_cast
    ring
  have EhF5 := PE.eq_of (PE.mul tK90 tK110) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF5
  have hchF5 : PE.ev (m : ℚ) (k : ℚ) tK111 = ((-8 : ℚ) * ((5 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((14709 : ℚ) + ((42011 : ℚ) * (m : ℚ)))) := by
    simp only [tK111, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK92 tK112) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK97 tK113) tK99 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK101 (PE.mul tK100 tK69)) (PE.add (PE.mul tK103 (PE.mul tK102 tK74)) (PE.add (PE.mul tK105 (PE.mul tK104 tK79)) (PE.add (PE.mul tK107 (PE.mul tK106 tK84)) (PE.add (PE.mul tK109 (PE.mul tK108 tK89)) (PE.add (PE.mul tK111 (PE.mul tK110 tK91)) (PE.add (PE.mul tK112 tK93) (PE.mul (PE.c (-1)) (PE.mul tK113 tK98))))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((-25 : ℚ) * ((-1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((10347846 : ℚ) + ((3362075 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK100) * hF0 - (((-25 : ℚ) * ((-1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((10347846 : ℚ) + ((3362075 : ℚ) * (m : ℚ)))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK100 * PE.ev (m : ℚ) (k : ℚ) tK69 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF0 + (((5 : ℚ) * ((103478460 : ℚ) + ((25384204 : ℚ) * (m : ℚ) ^ 3) + ((106411233 : ℚ) * (m : ℚ) ^ 2) + ((123001301 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK102) * hF1 - (((5 : ℚ) * ((103478460 : ℚ) + ((25384204 : ℚ) * (m : ℚ) ^ 3) + ((106411233 : ℚ) * (m : ℚ) ^ 2) + ((123001301 : ℚ) * (m : ℚ)))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK102 * PE.ev (m : ℚ) (k : ℚ) tK74 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF1 + (((4 : ℚ) * ((733889345 : ℚ) + ((137297737 : ℚ) * (m : ℚ) ^ 3) + ((715861066 : ℚ) * (m : ℚ) ^ 2) + ((1235572439 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK104) * hF2 - (((4 : ℚ) * ((733889345 : ℚ) + ((137297737 : ℚ) * (m : ℚ) ^ 3) + ((715861066 : ℚ) * (m : ℚ) ^ 2) + ((1235572439 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK104 * PE.ev (m : ℚ) (k : ℚ) tK79 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF2 + (((-2 : ℚ) * ((-1252499592 : ℚ) + ((-854947867 : ℚ) * (m : ℚ)) + ((-110751977 : ℚ) * (m : ℚ) ^ 2) + ((8750238 : ℚ) * (m : ℚ) ^ 3))) * PE.ev (m : ℚ) (k : ℚ) tK106) * hF3 - (((-2 : ℚ) * ((-1252499592 : ℚ) + ((-854947867 : ℚ) * (m : ℚ)) + ((-110751977 : ℚ) * (m : ℚ) ^ 2) + ((8750238 : ℚ) * (m : ℚ) ^ 3))) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK106 * PE.ev (m : ℚ) (k : ℚ) tK84 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF3 + (((-2 : ℚ) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((18249828 : ℚ) + ((168044 : ℚ) * (m : ℚ) ^ 2) + ((4314623 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK108) * hF4 - (((-2 : ℚ) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((18249828 : ℚ) + ((168044 : ℚ) * (m : ℚ) ^ 2) + ((4314623 : ℚ) * (m : ℚ)))) * T (m + 4) k) * EhF4 - (PE.ev (m : ℚ) (k : ℚ) tK108 * PE.ev (m : ℚ) (k : ℚ) tK89 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF4 + (((-8 : ℚ) * ((5 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((14709 : ℚ) + ((42011 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK110) * hF5 - (((-8 : ℚ) * ((5 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((14709 : ℚ) + ((42011 : ℚ) * (m : ℚ)))) * T (m + 5) k) * EhF5 - (PE.ev (m : ℚ) (k : ℚ) tK110 * PE.ev (m : ℚ) (k : ℚ) tK91 * ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ))) * hchF5 + (PE.ev (m : ℚ) (k : ℚ) tK112) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK113) * hG1 + (G m (k + 1)) * EhG1 + ((Nat.choose (m + 6) (k + 1) : ℚ) * (Nat.choose (m + 2 * k + 5) (k) : ℚ)) * hI

lemma aq (N : ℕ) : a (N + 1) = ∑ k ∈ Finset.range (N + 1), T N k := by
  unfold a
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
  have t0 : T N 0 = 0 := by
    unfold T
    simp
  rw [t0]
  simp only [zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  rw [T, show N + 1 + 2 * k - 1 = N + 2 * k from by omega]
  push_cast
  ring

lemma Tz (N k : ℕ) (h : N < k) : T N k = 0 := by
  have z : Nat.choose (N + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aqe (N M : ℕ) (h : N + 1 ≤ M) : a (N + 1) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp only [G, tKn, Nat.cast_zero, PE.ev_y_mul, zero_div, zero_mul]

lemma Gtop (m : ℕ) : G m (m + 5 + 1) = 0 := by
  have z : Nat.choose (m + 6) ((m + 5 + 1) + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp only [Nat.cast_zero, zero_mul, mul_zero]

lemma recQ (m : ℕ) :
    ((-25 : ℚ) * ((-1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((10347846 : ℚ) + ((3362075 : ℚ) * (m : ℚ)))) * a (m + 1) + ((5 : ℚ) * ((103478460 : ℚ) + ((25384204 : ℚ) * (m : ℚ) ^ 3) + ((106411233 : ℚ) * (m : ℚ) ^ 2) + ((123001301 : ℚ) * (m : ℚ)))) * a (m + 1 + 1) + ((4 : ℚ) * ((733889345 : ℚ) + ((137297737 : ℚ) * (m : ℚ) ^ 3) + ((715861066 : ℚ) * (m : ℚ) ^ 2) + ((1235572439 : ℚ) * (m : ℚ)))) * a (m + 2 + 1) + ((-2 : ℚ) * ((-1252499592 : ℚ) + ((-854947867 : ℚ) * (m : ℚ)) + ((-110751977 : ℚ) * (m : ℚ) ^ 2) + ((8750238 : ℚ) * (m : ℚ) ^ 3))) * a (m + 3 + 1) + ((-2 : ℚ) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((18249828 : ℚ) + ((168044 : ℚ) * (m : ℚ) ^ 2) + ((4314623 : ℚ) * (m : ℚ)))) * a (m + 4 + 1) + ((-8 : ℚ) * ((5 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((14709 : ℚ) + ((42011 : ℚ) * (m : ℚ)))) * a (m + 5 + 1) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 5 + 1) = Finset.range (m + 5 + 1))
    (fun k _ => pt m k)
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 5 + 1) (by omega), aqe (m + 1) (m + 5 + 1) (by omega), aqe (m + 2) (m + 5 + 1) (by omega), aqe (m + 3) (m + 5 + 1) (by omega), aqe (m + 4) (m + 5 + 1) (by omega), aqe (m + 5) (m + 5 + 1) (by omega)]
  linear_combination h

end R1

end OMA.P045739

open OMA.S_oeis_a045739 OMA.P045739 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045739.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have e1 : m + 6 - 1 = m + 4 + 1 := by omega
  have e2 : m + 6 - 2 = m + 3 + 1 := by omega
  have e3 : m + 6 - 3 = m + 2 + 1 := by omega
  have e4 : m + 6 - 4 = m + 1 + 1 := by omega
  have e5 : m + 6 - 5 = m + 1 := by omega
  rw [e1, e2, e3, e4, e5]
  have r := R1.recQ m
  push_cast
  linear_combination r
