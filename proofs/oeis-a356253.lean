import OMAStatements.S_oeis_a356253
import Mathlib

/-!
Disproof of the conjecture a(A002110(n)) = A024451(n) for n > 2 (OEIS A356253): it fails at
n = 176. The first 176 primes are listed explicitly (all primes below 1050, checked by trial
division in the kernel, together with their prime counts, which identifies them with
Nat.nth Nat.Prime). The coefficients of Product (x + p) over these primes are computed by a list
convolution in the kernel; the x^2 coefficient exceeds the x^1 coefficient, which is the
numerator of the sum of the reciprocals (also computed in the kernel by decide +kernel).
-/

namespace OMA.P_oeis_a356253

open Polynomial OMA.S_oeis_a356253

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]

def mulLin (p : ℕ) : List ℕ → ℕ → List ℕ
  | [], prev => [prev]
  | c :: cs, prev => (p * c + prev) :: mulLin p cs c

def polyL : List ℕ → List ℕ
  | [] => [1]
  | p :: l => mulLin p (polyL l) 0

def pb (k : ℕ) : Bool := decide (2 ≤ k) && (List.range' 2 (k - 2)).all (fun d => k % d != 0)

theorem pb_iff (k : ℕ) : pb k = true ↔ Nat.Prime k := by
  rw [Nat.prime_def_lt']
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmk hd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun d hd hmod => h d hd.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem count_eq (n : ℕ) : Nat.count Nat.Prime n = (List.range n).countP pb := by
  rw [Nat.count]
  exact List.countP_congr fun k _ => by simp [pb_iff]

theorem count_eq' (q : ℕ → Prop) [DecidablePred q] (b : ℕ → Bool) (hb : ∀ k, b k = true ↔ q k)
    (n : ℕ) : Nat.count q n = (List.range n).countP b := by
  rw [Nat.count]
  exact List.countP_congr fun k _ => by simp [hb]

set_option maxRecDepth 100000 in
theorem L_gaps : ∀ i < 175, L.getD i 0 < L.getD (i + 1) 0 ∧
    (List.range (L.getD (i + 1) 0 - L.getD i 0)).countP (fun k => pb (L.getD i 0 + 1 + k)) = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L_pb : ∀ i < 176, pb (L.getD i 0) = true := by decide +kernel

theorem count_succ_L (i : ℕ) (hi : i < 176) : Nat.count Nat.Prime (L.getD i 0 + 1) = i + 1 := by
  induction i with
  | zero => rw [count_eq]; decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hc⟩ := L_gaps i (by omega)
    have e : L.getD (i + 1) 0 + 1 = (L.getD i 0 + 1) + (L.getD (i + 1) 0 - L.getD i 0) := by omega
    rw [e, Nat.count_add, ih (by omega),
      count_eq' _ (fun k => pb (L.getD i 0 + 1 + k)) (fun k => pb_iff _), hc]

theorem nth_eq (i : ℕ) (hi : i < 176) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have hp : Nat.Prime (L.getD i 0) := (pb_iff _).1 (L_pb i hi)
  have h := count_succ_L i hi
  rw [Nat.count_succ, if_pos hp] at h
  have := Nat.nth_count hp
  rwa [show Nat.count Nat.Prime (L.getD i 0) = i by omega] at this

set_option maxRecDepth 100000 in
theorem L_prod : ∏ i ∈ Finset.range 176, L.getD i 0 = L.prod := by decide +kernel

theorem A002110_eq : A002110 176 = L.prod := by
  rw [A002110, ← L_prod]
  exact Finset.prod_congr rfl fun i hi => nth_eq i (Finset.mem_range.1 hi)

set_option maxRecDepth 100000 in
theorem L_prime_b : L.all pb = true := by decide +kernel

theorem L_prime : ∀ p ∈ L, Nat.Prime p := fun p hp =>
  (pb_iff p).1 (List.all_eq_true.1 L_prime_b p hp)

theorem P_eq : P L.prod = (L.map fun p => X + C p).prod := by
  rw [P]
  exact ((Nat.primeFactorsList_unique rfl L_prime).map _).symm.prod_eq

theorem mulLin_getD (p : ℕ) (cs : List ℕ) (prev k : ℕ) :
    (mulLin p cs prev).getD k 0 = p * cs.getD k 0 + (if k = 0 then prev else cs.getD (k - 1) 0) := by
  induction cs generalizing prev k with
  | nil => cases k <;> simp [mulLin]
  | cons c cs ih =>
    cases k with
    | zero => simp [mulLin]
    | succ k =>
      simp only [mulLin, List.getD_cons_succ, ih]
      cases k <;> simp

theorem coeff_prod (l : List ℕ) (k : ℕ) :
    ((l.map fun p => X + C p).prod : ℕ[X]).coeff k = (polyL l).getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> simp [polyL, coeff_one]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, polyL, mulLin_getD, add_mul, coeff_add, coeff_C_mul]
    cases k with
    | zero => rw [coeff_X_mul_zero, ih, if_pos rfl, zero_add, add_zero]
    | succ k => rw [coeff_X_mul, ih, ih, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, add_comm]

set_option maxRecDepth 100000 in
theorem key : (polyL L).getD 1 0 < (polyL L).getD 2 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem num_eq : (∑ i ∈ Finset.range 176, (1 : ℚ) / (L.getD i 0 : ℚ)).num =
    ((polyL L).getD 1 0 : ℤ) := by decide +kernel

theorem A024451_eq : A024451 176 = ((polyL L).getD 1 0 : ℤ) := by
  rw [A024451, ← num_eq]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [nth_eq i (Finset.mem_range.1 hi)]

theorem a_ge : (polyL L).getD 2 0 ≤ a (A002110 176) := by
  rw [A002110_eq, a]
  have h2 : (P L.prod).coeff 2 = (polyL L).getD 2 0 := by rw [P_eq, coeff_prod]
  rw [← h2]
  apply Finset.le_sup
  rw [mem_support_iff, h2]
  have := key
  omega

end OMA.P_oeis_a356253

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356253.main) := by
  intro h
  have h1 := h 176 (by norm_num)
  rw [OMA.P_oeis_a356253.A024451_eq] at h1
  have h2 := OMA.P_oeis_a356253.a_ge
  have h3 := OMA.P_oeis_a356253.key
  omega
