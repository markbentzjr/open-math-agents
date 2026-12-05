import OMAStatements.S_oeis_a346391

/-!
Zhi-Wei Sun proposed the cyclic product congruence in OEIS A346391.
Source: https://oeis.org/A346391

Reversing an interior interval of length L in the increasing permutation
decreases the cyclic sum by L²−1. Unchanged separators make the losses
additive. For n ≥ 1024, Lagrange's four-square theorem, applied after
one large reversal, supplies enough smaller intervals to obtain the
required residue modulo n². The finite certificate treats the smaller n.
-/

namespace CyclicBuild

def path (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => s*q + path q qs

def body (s : ℕ) (ls : List ℕ) (k : ℕ) : List ℕ :=
  match ls with
  | [] => List.range' (s+1) k
  | x :: xs =>
    (List.range' (s+1) x).reverse ++ (s+x+1) :: body (s+x+1) xs k

end CyclicBuild

namespace CyclicBuild

private def route (s z : ℕ) : List ℕ → ℕ
  | [] => s*z
  | q::qs => s*q + route q z qs

private theorem route_end (s z x : ℕ) (qs : List ℕ) :
    route s z (qs ++ [x]) = route s x qs + x*z := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append, route, ih, Nat.add_assoc]

private theorem route_reverse (s z : ℕ) (qs : List ℕ) :
    route s z qs.reverse = route z s qs := by
  induction qs generalizing s z with
  | nil => simp [route, Nat.mul_comm]
  | cons q qs ih =>
    rw [List.reverse_cons, route_end, ih, route, Nat.add_comm, Nat.mul_comm q z]

private theorem path_attach (s z : ℕ) (qs rest : List ℕ) :
    path s (qs ++ z::rest) = route s z qs + path z rest := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append, path, route, ih, Nat.add_assoc]

private theorem block_drop (s x : ℕ) (hp : 0<x) :
    route s (s+x+1) (List.range' (s+1) x).reverse + (x*x-1) =
    route s (s+x+1) (List.range' (s+1) x) := by
  rw [route_reverse]
  cases x with
  | zero => omega
  | succ j =>
    cases j with
    | zero => simp [List.range'_succ, route, Nat.mul_comm, Nat.add_comm]
    | succ j =>
      rw [List.range'_succ, List.range'_concat]
      simp only [route, route_end, Nat.one_mul]
      have hh := Nat.sub_add_cancel (show 1 ≤ (j+1+1)*(j+1+1) by nlinarith)
      nlinarith

theorem range_parts (s x k : ℕ) :
    List.range' (s+1) (x+1+k) =
      List.range' (s+1) x ++ (s+x+1) :: List.range' (s+x+1+1) k := by
  have hr := List.range'_append_1 (s := s+1) (m := x) (n := k+1)
  rw [List.range'_succ] at hr
  simpa only [show x+1+k = x+(k+1) by omega, show s+1+x = s+x+1 by omega] using hr.symm

theorem body_sum (s : ℕ) (ls : List ℕ) (k : ℕ) (hp : ∀ x ∈ ls, 0<x) :
    path s (body s ls k) + (ls.map (fun x => x*x-1)).sum =
    path s (List.range' (s+1) ((ls.map (·+1)).sum + k)) := by
  induction ls generalizing s with
  | nil => simp [body]
  | cons x xs ih =>
    have hbd := block_drop s x (hp x (by simp))
    have hj := ih (s+x+1) (fun y hy => hp y (by simp [hy]))
    simp only [body, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc (x+1), range_parts, path_attach, path_attach]
    omega

end CyclicBuild

namespace CyclicBuild

open OMA.S_oeis_a346391

theorem board_positive (n : ℕ) (p : List ℕ) (hp : p.Perm (List.range' 1 n))
    (hend : p.getLast? = some n)
    (horient : p.head?.getD 0 < (p[n-2]?).getD 0)
    (hmod : cyclicProductSum p % n^2 = 0) : 0 < a n := by
  apply List.length_pos_of_mem (a := p)
  apply List.mem_filter.mpr
  exact ⟨List.mem_permutations'.mpr hp, decide_eq_true ⟨hend, horient, hmod⟩⟩

theorem permit (n : ℕ) (hn : 5 < n) (p : List ℕ) (hp : p.Perm (List.range' 1 n))
    (hhead : p.head? = some 1) (hend : p.getLast? = some n)
    (hmod : cyclicProductSum p % n^2 = 0) : 0 < a n := by
  have hl : p.length = n := by simpa using hp.length_eq
  have hi : n-2 < p.length := by omega
  have hz : 0 < p.length := by omega
  have hm := (List.mem_range'_1.mp (hp.mem_iff.mp (List.getElem_mem hi))).1
  have hd : p.Nodup := hp.nodup_iff.mpr (List.nodup_range' 1)
  have he : p[0]? = some 1 := by simpa only [List.head?_eq_getElem?] using hhead
  have hnq := List.nodup_iff_getElem?_ne_getElem?.mp hd 0 (n-2) (by omega) hi
  rw [he, getElem?_pos p (n-2) hi] at hnq
  apply board_positive n p hp hend _ hmod
  rw [hhead, getElem?_pos p (n-2) hi]
  simp only [Option.getD_some]
  simp only [ne_eq, Option.some.injEq] at hnq
  omega

end CyclicBuild

namespace CyclicBuild

open OMA.S_oeis_a346391

private theorem body_perm (s : ℕ) (ls : List ℕ) (k : ℕ) :
    (body s ls k).Perm (List.range' (s+1) ((ls.map (·+1)).sum + k)) := by
  induction ls generalizing s with
  | nil => simp [body]
  | cons x xs ih =>
    simp only [body, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc (x+1), range_parts]
    exact (List.reverse_perm _).append ((ih (s+x+1)).cons _)

private theorem body_last (s : ℕ) (ls : List ℕ) (k : ℕ) (hk : 0 < k) :
    (body s ls k).getLast? = some (s + (ls.map (·+1)).sum + k) := by
  induction ls generalizing s with
  | nil => simp [body, List.getLast?_range', Nat.ne_of_gt hk, Nat.add_right_comm]
  | cons x xs ih =>
    simp [body, List.getLast?_cons, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem plain_path (s k : ℕ) :
    3 * path s (List.range' (s+1) k) + s^3 + (s+k) = (s+k)^3 + s := by
  induction k generalizing s with
  | zero => simp [path]
  | succ k ih =>
    simp only [List.range'_succ, path]
    nlinarith [ih (s+1)]

private theorem zip_chain (u : ℕ) (t : List ℕ) :
    ((((u::t).zip t).map (fun xy => xy.1 * xy.2)).sum) = path u t := by
  induction t generalizing u with
  | nil => rfl
  | cons v t ih =>
    change u*v + _ = u*v + path v t
    exact congrArg (u*v + ·) (ih v)

theorem plan_solution (n : ℕ) (hn : 5 < n) (ls : List ℕ) (hp : ∀ x ∈ ls, 0<x)
    (hw : (ls.map (·+1)).sum + 2 ≤ n)
    (hr : (ls.map (fun x => x*x-1)).sum = ((n%3)*n^2+2*n)/3) : 0 < a n := by
  let w := (ls.map (·+1)).sum
  let k := n - (1+w)
  have hk : 0 < k := by dsimp [k,w]; omega
  have ht : 1 + (w+k) = n := by dsimp [k,w]; omega
  let t := body 1 ls k
  have perm : (1::t).Perm (List.range' 1 n) := by
    have h := (body_perm 1 ls k).cons 1
    change (1::t).Perm (1 :: List.range' 2 (w+k)) at h
    rwa [← ht, Nat.add_comm 1, List.range'_succ]
  have last : (1::t).getLast? = some n := by
    have h := body_last 1 ls k hk
    change t.getLast? = some (1+w+k) at h
    rw [List.getLast?_cons, h]
    simp [Nat.add_assoc, ht]
  apply permit n hn (1::t) perm rfl last
  have z : cyclicProductSum (1::t) = path 1 t + n := by
    simp only [cyclicProductSum, List.tail_cons, zip_chain, last, List.head?_cons,
      Option.getD_some, Nat.mul_one]
  rw [z]
  have hdrop := body_sum 1 ls k hp
  change path 1 t + _ = path 1 (List.range' 2 (w+k)) at hdrop
  have hbase := plain_path 1 (w+k)
  rw [ht] at hbase
  change 3 * path 1 (List.range' 2 (w+k)) + 1 + n = n^3 + 1 at hbase
  have split : n^3+2*n = 3 * ((n/3)*n^2) + ((n%3)*n^2+2*n) := by
    calc
      n^3+2*n = n*n^2+2*n := by ring
      _ = (n%3 + 3*(n/3))*n^2+2*n := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have val : path 1 t + n = (n/3)*n^2 := by omega
  simp [val]

end CyclicBuild

namespace CyclicBuild

private theorem positive_squares (zs : List ℕ) :
    let us := zs.filter (0 < ·)
    us.length ≤ zs.length ∧
    (us.map (· + 1)).sum ≤ zs.sum + us.length ∧
    (us.map (fun j => j*j-1)).sum + us.length = (zs.map (fun j => j*j)).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    by_cases hz : z=0
    · subst z
      dsimp only at ih ⊢
      simp only [List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false,List.length_cons,
        List.map_cons,List.sum_cons,zero_mul,zero_add]
      exact ⟨by omega,ih.2.1,ih.2.2⟩
    · have hp : 0<z := by omega
      have hs := Nat.mul_pos hp hp
      simp only [List.filter_cons,decide_eq_true hp,if_true,List.length_cons,List.map_cons,
        List.sum_cons]
      dsimp only at ih ⊢
      exact ⟨by omega,by omega,by omega⟩

private theorem fill_units (k : ℕ) (hk : k≤4) :
    ∃ us : List ℕ, (∀ x ∈ us, 0<x) ∧
      (us.map (· + 1)).sum ≤ 21 ∧
      (us.map (fun x => x*x-1)).sum = 17+k := by
  interval_cases k
  · exact ⟨[3,2,2,2],by simp,by decide,by decide⟩
  · exact ⟨[2,2,2,2,2,2],by simp,by decide,by decide⟩
  · exact ⟨[3,3,2],by simp,by decide,by decide⟩
  · exact ⟨[3,2,2,2,2],by simp,by decide,by decide⟩
  · exact ⟨[2,2,2,2,2,2,2],by simp,by decide,by decide⟩

private theorem four_bound (a b c d : ℕ) :
    (a+b+c+d)*(a+b+c+d) ≤ 4*(a^2+b^2+c^2+d^2) := by
  have h : ((a:ℤ)+b+c+d)*((a:ℤ)+b+c+d) ≤ 4*((a:ℤ)^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((a:ℤ)-c),sq_nonneg ((a:ℤ)-d),
      sq_nonneg ((b:ℤ)-c),sq_nonneg ((b:ℤ)-d),sq_nonneg ((c:ℤ)-d)]
  exact_mod_cast h

theorem large_plan (n : ℕ) (h : 1024≤n) :
    ∃ ls : List ℕ, (∀ x ∈ ls, 0 < x) ∧ (ls.map (· + 1)).sum + 2 ≤ n ∧
      (ls.map (fun x => x*x-1)).sum = ((n%3)*n^2+2*n)/3 := by
  let R := ((n%3)*n^2+2*n)/3
  let x := Nat.sqrt (R-16)
  let t := R-16-x*x
  have lr : 341≤R := by
    dsimp only [R]
    omega
  have ur : 3*R ≤ 2*n^2+2*n := by
    have hz : n%3≤2 := by omega
    have hmul := Nat.mul_le_mul_right (n^2) hz
    dsimp only [R]
    omega
  have lo : x*x ≤ R-16 := Nat.sqrt_le _
  have hi : R-16 < (x+1)*(x+1) := Nat.lt_succ_sqrt _
  have xp : 0 < x := by
    by_contra! e
    have eq : x=0 := by omega
    simp [eq] at hi
    omega
  have xt : x*x + t + 16 = R := by dsimp only [t]; omega
  have sx : 6*x ≤ 5*n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith [Nat.mul_le_mul_left n (show 24≤n by omega)]
  have rt : R-16 = x*x + t := by omega
  have tt : t ≤ 2*x := by nlinarith
  have xn : x ≤ n := by omega
  obtain ⟨a,b,c,d,sq⟩ := Nat.sum_four_squares t
  have sumBound := four_bound a b c d
  rw [sq] at sumBound
  have scale : 8*(a+b+c+d) ≤ n := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith [Nat.mul_le_mul_left n (show 512≤n by omega)]
  let zs : List ℕ := [a,b,c,d]
  let us := zs.filter (0 < ·)
  obtain ⟨lengthBound,cost,drop⟩ := positive_squares zs
  change us.length ≤ 4 at lengthBound
  change (us.map (·+1)).sum ≤ _ + us.length at cost
  have zsum : zs.sum = a+b+c+d := by simp [zs,Nat.add_assoc]
  rw [zsum] at cost
  have zsq : (zs.map (fun j => j*j)).sum = t := by
    simpa [zs,pow_two,Nat.add_assoc] using sq
  rw [zsq] at drop
  obtain ⟨pads,hp,hcost,hsum⟩ := fill_units us.length lengthBound
  refine ⟨x::(us++pads),?_,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact xp
    rcases List.mem_append.mp hv with hu|hp'
    · simpa using (List.mem_filter.mp hu).2
    · exact hp v hp'
  · simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    omega
  · have pos := Nat.mul_pos xp xp
    change (us.map (fun j => j*j-1)).sum + us.length=t at drop
    change _ = R
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    omega

end CyclicBuild

namespace CyclicBuild
open OMA.S_oeis_a346391

/- For small orders the table records reversal lengths in base 1024.
A few short orders use explicit permutations. The kernel checks each entry. -/
private def planNumbers (i : ℕ) : Array ℕ :=
  match i with
  | 0 => #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x802, 0x0, 0x0, 0x3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x80200802, 0x0, 0x0, 0x300802, 0x3403, 0x0, 0xc03, 0x0, 0x0, 0x1002, 0x0, 0x0, 0x30080200802, 0x1201002]
  | 1 => #[0x0, 0xc0300802, 0x4c07, 0x1d, 0x5, 0x540600802, 0x0, 0x400c02, 0x1701403, 0x0, 0xc030080200802, 0x640400802, 0x0, 0x1004, 0x6c03, 0x0, 0x1403, 0x1c01804, 0x0, 0x100300c02, 0x1d01c07, 0x0, 0x100400802, 0x2000c0300802, 0x0, 0x1802, 0x2101c05, 0x0, 0x500c03, 0x2301c0200802, 0x0, 0x501002]
  | 2 => #[0x940500c03, 0x0, 0x180200802, 0x9c0400802, 0x0, 0x600c02, 0x29, 0x0, 0x7, 0xa80601402, 0x0, 0x1804, 0xb00600802, 0x0, 0x600c0200802, 0x2e01002, 0x0, 0x700802, 0x2f02403, 0x0, 0x1c03, 0xc40601004, 0x0, 0x601003, 0xcc0500c03, 0x20080200849, 0x70080200802, 0xd00901802, 0x244b, 0x601402, 0xd80801004, 0x0]
  | 3 => #[0x700c03, 0x3802002, 0x200200850, 0x2002, 0xe80400c0300802, 0x0, 0x180401002, 0x3c00802, 0x700c55, 0x1806, 0x3d01c07, 0x0, 0x1c05, 0xfc0601004, 0x18020085a, 0x800c02, 0x500c41, 0x0, 0x180600802, 0x240601042, 0x145f, 0x2004, 0x24030080200844, 0x0, 0x9, 0x180500846, 0x0, 0x200300c02, 0xc030080200848, 0x0, 0x200400802, 0x200601849]
  | 4 => #[0x0, 0x900802, 0x701c4b, 0x246b, 0x2403, 0x7008020084d, 0x0, 0x801402, 0x300c4f, 0x60100300870, 0x90080200802, 0xa01850, 0x280800872, 0x240300802, 0x200401052, 0x140300c75, 0x1c07, 0x601054, 0x0, 0x2006, 0xd00c55, 0x3008020087a, 0x180601004, 0x200601857, 0xb008020087c, 0x2802, 0x900c59, 0x0, 0x2405, 0x18020085b, 0xa0080200881, 0x801803]
  | 5 => #[0xd008020085c, 0x0, 0x280200802, 0x24060105e, 0x180601086, 0xa00c02, 0x200400860, 0xe00c0200888, 0x901403, 0x401062, 0x1c02008020088b, 0x2804, 0xd00c63, 0xc010040108d, 0xa00c0200802, 0xa0100300865, 0x100400890, 0x901802, 0x701467, 0x280800892, 0xb, 0x30080200869, 0x100180300894, 0xa01003, 0x30040106a, 0xa0180200897, 0x90180200802, 0x24060086c, 0x3c0700c99, 0xb00802, 0x6010030086e, 0xa00c020089c]
  | 6 => #[0x2c03, 0x38040106f, 0xf010040089e, 0x901804, 0x3471, 0x801002008a1, 0xb0080200802, 0x80180300873, 0xf00ca3, 0x2806, 0x1c75, 0x1804008a6, 0xb00c03, 0x380500876, 0xc01805008a8, 0xb01002, 0x300400878, 0xc0200802008ab, 0x280600802, 0x80187a, 0xd00cad, 0xa01803, 0x10040087c, 0x1101caf, 0x2c05, 0x380300c020087d, 0xa01803008b2, 0x3002, 0xc008020087f, 0x1101002008b4, 0xa0180300802, 0x180601081]
  | 7 => #[0x240500cb7, 0xa01c02, 0x300c83, 0x3c0700cb9, 0x300200802, 0xe01084, 0x800c02008bc, 0xc00c02, 0xb0100200886, 0xe01c02008be, 0xa01c0200802, 0x601888, 0x140300cc1, 0x3004, 0xf01c89, 0xd01cc3, 0x2409, 0x38020088b, 0x4c0401002008c5, 0x2808, 0xb00c8d, 0x3006008c8, 0x300400802, 0x18040088f, 0x1201404008ca, 0xc01003, 0xf0180200890, 0xb014cd, 0xd, 0x2c0601892, 0x1200802008cf, 0xc01402]
  | 8 => #[0xa00c0200894, 0x2802008d2, 0xc0100300802, 0x400c0300896, 0x1100802008d4, 0xd00802, 0x3c0500c97, 0x1c0300cd7, 0x3403, 0xd0080200899, 0x3c0401002008d9, 0x3006, 0x701c9b, 0x1002008dc, 0xd0080200802, 0x120089c, 0xe01003008de, 0x340300802, 0xf010020089e, 0x1401003008e0, 0xd00c03, 0xa020a0, 0x340200802008e3, 0xd01002, 0x800c02008a2, 0x1201804010e5, 0x300401004, 0x440400c02008a3, 0x2806008e8, 0xb01806, 0xf00ca5, 0x1201003008ea]
  | 9 => #[0x3405, 0xa01803008a7, 0x240200802008ed, 0xc01c02, 0x700ca9, 0x1001804008ef, 0x300601002, 0x4404008aa, 0x1004010f2, 0x3802, 0x380300c02008ac, 0xf01802008f4, 0x2c09, 0x2c02008ae, 0x5802008f6, 0xc01805, 0x1004008b0, 0xe00c0300802008f9, 0x380200802, 0x4006008b1, 0x1500cfb, 0xe00c02, 0xb024b3, 0x3004010fe, 0xb02403, 0x2802008b5, 0x500200900, 0x3804, 0xcb7, 0x24060080200903, 0xe00c0200802, 0x400400cb8]
  | 10 => #[0x4d05, 0x380300c02, 0x3006008ba, 0x180600908, 0x3407, 0x800c03008bc, 0x100180400d0a, 0xe01003, 0x4cbd, 0xc02008020090d, 0x380300c0200802, 0x4002008bf, 0x10008020090f, 0xe01402, 0x9024c1, 0x1103d11, 0xf, 0x700802008c3, 0x380400914, 0xc02402, 0x480300c02008c4, 0x500800916, 0x380401002, 0x3c04008c6, 0x902519, 0xf00802, 0x2806008c8, 0x4c0700d1b, 0x3c03, 0x4010ca, 0x28020091e, 0xd02002]
  | 11 => #[0x110140300ccb, 0x120140400920, 0xf0080200802, 0xe01003008cd, 0x1d23, 0x3c0300802, 0x240500ccf, 0x1101525, 0xf00c03, 0x1400c03008d0, 0x17018030080200927, 0xf01002, 0x1101002008d2, 0xf010040092a, 0x3c030080200802, 0xe008d4, 0x16018030092c, 0xe01c02, 0x1806010d6, 0xb0252f, 0x3c05, 0x1301802008d7, 0x54040100200931, 0x3c0400c02, 0x44d9, 0xb0100200934, 0xe01c0200802, 0x3004010db, 0x500300c0200936, 0xf01004, 0x700cdd, 0x2539]
  | 12 => #[0xf01403, 0x4806014de, 0x12018020093b, 0x4002, 0xf01802008e0, 0x3008020093e, 0xf0100400802, 0xc008e2, 0x400601140, 0xf01802, 0xc0300802008e4, 0x600300c0200942, 0x400200802, 0x4806008e5, 0xf00c020080200945, 0x1000c02, 0x3c0300ce7, 0x5c020080200947, 0xf0180200802, 0x2804008e9, 0x30060094a, 0x4004, 0x1501002008ea, 0x15018020094c, 0x3c07, 0x12010ec, 0x2803008020094f, 0x400300c02, 0x3804008ee, 0x140100200951, 0x400400802, 0x2402008f0]
  | 13 => #[0x600c0200954, 0x1001003, 0x54f1, 0x400a00956, 0xf01c03, 0x100180400cf3, 0x190100401158, 0x1001402, 0x340300cf5, 0xc030020095b, 0x100100300802, 0x1804008f7, 0x170255d, 0x300c, 0x5004008f8, 0x380401160, 0x11, 0xc030fa, 0x5c030080200962, 0x4006, 0xa01c02008fc, 0x28070080200965, 0x300c00802, 0x4008fe, 0x1302d67, 0x1100802, 0x4c0500cff, 0x18060116a, 0x4403, 0xf0100400901, 0x1400c020096c, 0x1001803]
  | 14 => #[0x2d03, 0x2008020096f, 0x110080200802, 0x1600c0300904, 0xf02d71, 0x440300802, 0x120140400906, 0x640700d73, 0x1100c03, 0x300900908, 0x400400976, 0x1101002, 0x18060110a, 0x600600978, 0x400601002, 0x50080110b, 0xb0257b, 0x1100c0300802, 0x1101d0d, 0x5c0300d7d, 0x4405, 0x30060110f, 0xa0100300980, 0x440400c02, 0x1d11, 0x150100400982, 0x100180400c02, 0x500700912, 0x1d85, 0x4008, 0x400601114, 0x130140300d87]
  | 15 => #[0x1101403, 0xc01116, 0x1a0200400989, 0xf02006, 0x80200918, 0x40060198c, 0x400800802, 0x500300c0200919, 0x18028030098e, 0x4802, 0xf01d1b, 0xf01591, 0x440500c03, 0x9018020091d, 0x580b0080200993, 0x440501002, 0x160180400d1e, 0xc0100300996, 0x480200802, 0x4c0401120, 0x170080200998, 0x1200c02, 0xd0200200922, 0x900d9b, 0x4407, 0x800c0300924, 0x1500c02008020099d, 0x4804, 0x1103d25, 0x1c018040099f, 0x1200c0200802, 0x400a00927]
  | 16 => #[0x1301002009a2, 0x480300c02, 0xb02529, 0x1b01004009a4, 0x3c0b, 0x18020092b, 0x440200802009a7, 0x1201003, 0x15018020092c, 0x1a00802009a9, 0x480300c0200802, 0x3c080192e, 0x380300c02009ac, 0x1201402, 0x300400930, 0x6004011ae, 0xf02c03, 0x1602c0200931, 0x2c0200802009b1, 0x400a, 0x1500d33, 0x1601802009b3, 0x480401002, 0x400401135, 0x1004011b6, 0x4806, 0x2d37, 0x1401404009b8, 0x13, 0x1800938, 0x1c0180400dba, 0x1201404]
  | 17 => #[0x1400c020093a, 0x1201004009bd, 0x480600802, 0x38070093c, 0x6c0500dbf, 0x1300802, 0x800c020093e, 0x1000c02009c2, 0x4c03, 0x5c03008020093f, 0x600a009c4, 0xf03002, 0x4c0300d41, 0x340200802009c7, 0x130080200802, 0xc0180500943, 0x600300802009c9, 0x4c0300802, 0x500d45, 0x900802009cc, 0x1300c03, 0x580500946, 0x580300c02009ce, 0x1301002, 0x1200c0200948, 0x1e01003009d0, 0x4c030080200802, 0xa0214a, 0x4c0700dd3, 0x1201805, 0x190154b, 0x75d5]
  | 18 => #[0x4c05, 0x15010040094d, 0x4006019d8, 0x4808, 0x1100d4f, 0x6808011da, 0x480601004, 0x280400951, 0xf00ddd, 0x1301004, 0x600600952, 0x1503ddf, 0x1301403, 0x1401954, 0x2806009e2, 0x1202003, 0x3c0400c0200956, 0x1701004011e4, 0x130100400802, 0x601958, 0x140300de7, 0x1301802, 0x1701d59, 0x1302de9, 0x4c0500c03, 0x13010040095b, 0x1e00c0300802009eb, 0x5002, 0x2c0900d5d, 0x1201805009ee, 0x130180200802, 0x10020095f]
  | 19 => #[0x7006011f0, 0x1202402, 0x170080200960, 0x45f3, 0x4c07, 0x480500962, 0x6c0200802009f5, 0x1400c02, 0x300400964, 0xd01002009f8, 0x120240200802, 0x180280300965, 0x1901002009fa, 0x5004, 0x540700d67, 0x900dfd, 0x1301c03, 0x400601169, 0x1700c0200802009ff, 0x500300c02, 0x240500d6b, 0x1f018030080200a01, 0x500400802, 0x600800d6c, 0x150080200a04, 0x1401003, 0x1401c020096e, 0x780400a06, 0x4c0700c03, 0x1000970, 0x1200c030080200a09, 0x1401402]
  | 20 => #[0x60100300972, 0x1c0100300c0200a0b, 0x140100300802, 0x600401173, 0xf0100200a0e, 0x500400c03, 0x1301d75, 0x1a0180300a10, 0x500401002, 0xe00c0200977, 0xa0180200a13, 0x5006, 0xd79, 0x180100401215, 0x500400c0300802, 0x5c0400c030097a, 0x100400a18, 0x1401404, 0x48060097c, 0x580400c0300a1a, 0x15, 0xc0117e, 0x1f010040121c, 0x1401803, 0x1304d7f, 0x48090080200a1f, 0x500401004, 0x580400c0300981, 0x1d01c0300e21, 0x1500802, 0x1101583, 0x400601224]
  | 21 => #[0x5403, 0x280200985, 0x700400a26, 0x1401c02, 0x600a00986, 0xc0180400a29, 0x150080200802, 0x540401188, 0x1a0100200a2b, 0x540300802, 0x40020098a, 0x18060122e, 0x1500c03, 0x60118c, 0x1800c0200a30, 0x1501002, 0x1900d8d, 0x210080200a32, 0x54030080200802, 0x500300c020098f, 0x1302e35, 0x5008, 0x2c0900d91, 0x7c0500e37, 0x5405, 0x1c01192, 0x130080200a3a, 0x480c, 0x580a00994, 0x700a00a3c, 0x500800802, 0x3c0c00996]
  | 22 => #[0x3c0500e3f, 0x1501004, 0xa01c0200998, 0x1b01e41, 0x1501403, 0x680801199, 0xb0100200a44, 0x1203003, 0x1700d9b, 0x190180200a46, 0x150100400802, 0x440400c020099d, 0x1649, 0x1501802, 0x701d9f, 0x170164b, 0x4c0b, 0x1a0100300da0, 0x80060100300a4d, 0x1402402, 0x1402402009a2, 0x500600a50, 0x150180200802, 0x3c06009a4, 0x1e0200300a52, 0x5802, 0x100300c02009a6, 0x440500e55, 0x5407, 0x1901004009a7, 0x1d00c020080200a57, 0x1501804]
  | 23 => #[0x1401004009a9, 0x380200a5a, 0x580200802, 0xc01805009ab, 0x6c030080200a5c, 0x1600c02, 0x7006011ac, 0x265f, 0x1501c03, 0x580b009ae, 0x180180400a61, 0x5804, 0x4c0300802009b0, 0x2200c030080200a63, 0x1600c0200802, 0xc009b2, 0x160100300a66, 0x580300c02, 0x6c0700db3, 0x200140400a68, 0x580400802, 0x5806019b5, 0x12018040126b, 0x1601003, 0x440500db7, 0x780600c0200a6d, 0x580300c0200802, 0x1806011b9, 0xf0180200a70, 0x1601402, 0x1a0180400dba, 0x1c0180300a72]
  | 24 => #[0x440f, 0x16011bc, 0xa0180200a75, 0x580400c03, 0x4002009be, 0x1a0100400a77, 0x580401002, 0x300c02009c0, 0x8c0700e79, 0x5806, 0x640700dc1, 0x580a00a7c, 0x5409, 0x1401404009c3, 0x880200a7e, 0x1601404, 0xb025c5, 0x1500c020080200a81, 0x580600802, 0x1d01003009c6, 0x1f02683, 0x1601803, 0x6006011c8, 0x400801286, 0x17, 0x4806015ca, 0x780400a88, 0x580501003, 0x2806009cc, 0xe0080200a8b, 0x160180300802, 0x7004011cd]
  | 25 => #[0x1c0080200a8d, 0x1700802, 0x170140300dcf, 0x180600a90, 0x5c03, 0x4008009d1, 0x190180200a92, 0x1502006, 0x7015d3, 0x230100300c0200a94, 0x170080200802, 0x6c04011d4, 0x1700e97, 0x5c0300802, 0x1601003009d6, 0x2101e99, 0x1700c03, 0x10009d8, 0x500200a9c, 0x1701002, 0x1b03dd9, 0x7c0600c0200a9e, 0x5c030080200802, 0x1a01003009db, 0xf01ea1, 0x1700c0300802, 0x1500ddd, 0x1d0140300ea3, 0x5c05, 0x3006011df, 0x280600aa6, 0x5c0400c02]
  | 26 => #[0x700a011e0, 0x1b0100200aa8, 0x580601802, 0x6404009e2, 0x2ab, 0x1701004, 0x1201805009e4, 0x180180200aad, 0x1701403, 0x2c02009e6, 0x8c020080200aaf, 0x170100300c02, 0x75e7, 0x150180200ab2, 0x170100400802, 0x6002009e9, 0x84030080200ab4, 0x1701802, 0x440500deb, 0xf02eb7, 0x5c0500c03, 0x700802009ed, 0x7c020080200ab9, 0x5c0501002, 0x1b01804009ee, 0xc0180500abc, 0x170180200802, 0x16019f0, 0x1c01c0200abe, 0x5c0600c02, 0x3c0400c02009f2, 0x1c0300ec1]
  | 27 => #[0x5c07, 0x1e02402009f3, 0x1a00c030080200ac3, 0x6002, 0x1304df5, 0x2401004012c5, 0x5c0600c0200802, 0x1401c02009f7, 0x170100400ac8, 0x580a, 0x340300df9, 0x8806012ca, 0x600200802, 0x7805009fa, 0x140100200acd, 0x1800c02, 0x1901004009fc, 0x2001004012cf, 0x580a00802, 0x12021fe, 0x400300c0200ad2, 0x6004, 0xa00c0200a00, 0x7804012d4, 0x1800c0200802, 0x1d00c030080200a01, 0x2c020080200ad7, 0x600300c02, 0x60030080200a03, 0x1b01c020080200ad9, 0x600400802, 0x440400c0200a05]
  | 28 => #[0x25026db, 0x1801003, 0x140300e07, 0x190100200ade, 0x1701c05, 0x1c00c0300a08, 0x2400c0200ae0, 0x1801402, 0x160140400a0a, 0x58030080200ae3, 0x180100300802, 0x380700a0c, 0x21026e5, 0x1602c02, 0x7c0700e0d, 0x4804012e8, 0x5c09, 0x1b0080200a0f, 0x1e02c0200aea, 0x6006, 0x540300e11, 0xe0080200aed, 0x1602c0200802, 0x300401213, 0x1d0140300eef, 0x1801404, 0x1e01c0200a14, 0x180400af2, 0x600600802, 0x190180300a16, 0x1a0180400ef4, 0x1801803]
  | 29 => #[0x120180500a18, 0x940600c0200af6, 0x600401004, 0x801a1a, 0x180080200af9, 0x600501003, 0x1d01e1b, 0x2301efb, 0x19, 0x180100300a1d, 0x500400c0300afe, 0x1801c02, 0x110161f, 0x800a00b00, 0x600601002, 0x100200a21, 0x3c0700f03, 0x1900802, 0x700600a22, 0x7c0300f05, 0x6403, 0x160140400e24, 0xa0100300b08, 0x1801805, 0xd0200200a26, 0x1c0140400b0a, 0x190080200802, 0x800300c0200a27, 0x270080200b0c, 0x6008, 0x1b01629, 0x1901f0f]
  | 30 => #[0x1900c03, 0x54030080200a2b, 0x94020080200b11, 0x1901002, 0x90262d, 0x580400c0300b14, 0x600800802, 0x7c0400a2e, 0x220200300b16, 0x1802003, 0x680200a30, 0x4f19, 0x6405, 0x480601632, 0x200180400b1b, 0x640400c02, 0x200400a34, 0x380200b1e, 0x180200300802, 0x1d0200200a35, 0x780300c0200b20, 0x1901004, 0x1702637, 0x140300f23, 0x1901403, 0x400601239, 0x6c040100200b25, 0x1802402, 0x23b, 0x980600c0200b27, 0x190100400802, 0x1b0280300a3c]
  | 31 => #[0x60040132a, 0x1901802, 0x58060123e, 0x240140400b2c, 0x540f, 0x300900a40, 0x14010040132f, 0x640501002, 0x800600c0200a41, 0x2200c030080200b31, 0x190180200802, 0x1a0200500a43, 0x100100300b34, 0x640600c02, 0x540300e45, 0x7c060100300b36, 0x6407, 0xa0180300a47, 0x28030080200b39, 0x600a, 0x1f0180200a48, 0x1d00c020080200b3b, 0x600801802, 0x1a0124a, 0x280080200b3d, 0x6802, 0x4c030080200a4c, 0x680300c0200b40, 0x1901c03, 0x180500a4e, 0x980200b42, 0x1802803]
  | _ => #[]

private def readLengths : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count+1, word => if word = 0 then [] else word % 1024 :: readLengths count (word/1024)

private def smallPlan (n : ℕ) := readLengths 7 (((planNumbers (n/32))[n%32]?).getD 0)

private def smallPermutation : ℕ → List ℕ
  | 6 => [2, 4, 1, 3, 5, 6]
  | 7 => [3, 6, 2, 5, 1, 4, 7]
  | 8 => [1, 7, 3, 4, 6, 5, 2, 8]
  | 10 => [7, 2, 4, 1, 9, 3, 6, 5, 8, 10]
  | 11 => [6, 8, 1, 7, 4, 5, 2, 10, 3, 9, 11]
  | 13 => [4, 5, 11, 7, 3, 9, 6, 1, 2, 8, 12, 10, 13]
  | 14 => [9, 10, 3, 13, 7, 1, 5, 8, 4, 2, 12, 6, 11, 14]
  | 15 => [10, 4, 12, 5, 11, 8, 1, 9, 6, 3, 14, 2, 7, 13, 15]
  | 16 => [3, 12, 5, 6, 9, 10, 8, 4, 15, 11, 2, 7, 14, 1, 13, 16]
  | 17 => [5, 2, 15, 14, 16, 9, 6, 12, 13, 1, 3, 4, 7, 10, 11, 8, 17]
  | 19 => [4, 13, 1, 2, 14, 5, 6, 10, 9, 18, 3, 15, 16, 17, 11, 12, 7, 8, 19]
  | 20 => [2, 4, 12, 6, 7, 8, 5, 17, 14, 11, 16, 9, 18, 15, 1, 13, 10, 19, 3, 20]
  | 23 => [12, 10, 18, 11, 8, 9, 22, 16, 2, 7, 4, 5, 1, 13, 19, 20, 21, 14, 15, 3, 6, 17, 23]
  | 25 => [13, 15, 21, 18, 11, 8, 3, 22, 19, 23, 6, 14, 7, 17, 5, 9, 4, 1, 2, 24, 10, 20, 12, 16, 25]
  | 26 => [10, 12, 23, 21, 22, 16, 1, 7, 15, 14, 19, 3, 6, 5, 17, 24, 2, 8, 25, 11, 4, 20, 9, 18, 13, 26]
  | 28 => [1, 13, 15, 22, 7, 4, 12, 25, 19, 9, 18, 10, 23, 16, 21, 14, 11, 5, 27, 2, 24, 6, 3, 8, 26, 20, 17, 28]
  | 29 => [4, 25, 21, 2, 12, 24, 14, 10, 3, 23, 13, 17, 18, 16, 27, 5, 1, 28, 11, 9, 8, 22, 26, 7, 20, 6, 19, 15, 29]
  | 32 => [8, 30, 18, 21, 6, 28, 15, 17, 25, 9, 14, 3, 22, 10, 29, 11, 16, 24, 13, 23, 19, 7, 20, 31, 2, 1, 5, 4, 27, 26, 12, 32]
  | 38 => [34, 1, 36, 12, 17, 31, 21, 33, 32, 15, 2, 19, 28, 22, 3, 4, 35, 20, 26, 10, 24, 8, 25, 29, 18, 5, 27, 16, 23, 14, 6, 7, 9, 11, 30, 13, 37, 38]
  | 41 => [34, 15, 17, 26, 12, 38, 16, 5, 21, 33, 40, 8, 22, 32, 25, 2, 39, 3, 28, 30, 23, 20, 31, 19, 6, 9, 27, 4, 36, 1, 29, 7, 10, 18, 13, 37, 14, 11, 24, 35, 41]
  | 44 => [15, 26, 6, 2, 3, 18, 28, 16, 11, 21, 19, 13, 31, 37, 34, 29, 5, 40, 42, 7, 39, 27, 20, 17, 8, 43, 30, 24, 12, 10, 36, 25, 33, 4, 41, 9, 14, 35, 22, 32, 1, 38, 23, 44]
  | 47 => [4, 28, 23, 13, 44, 38, 36, 25, 22, 35, 11, 32, 43, 16, 42, 3, 27, 31, 21, 9, 10, 7, 17, 8, 14, 37, 46, 19, 1, 20, 15, 26, 34, 24, 29, 2, 33, 5, 40, 39, 6, 18, 45, 30, 12, 41, 47]
  | 50 => [14, 3, 1, 45, 9, 5, 25, 44, 40, 33, 42, 10, 18, 38, 46, 47, 4, 27, 20, 2, 36, 16, 37, 48, 43, 19, 35, 23, 15, 28, 22, 6, 29, 49, 11, 8, 32, 26, 41, 12, 13, 30, 24, 7, 31, 34, 21, 39, 17, 50]
  | 53 => [12, 40, 24, 2, 9, 23, 17, 22, 46, 32, 7, 29, 8, 43, 6, 25, 39, 3, 11, 44, 50, 51, 41, 27, 30, 47, 28, 18, 15, 5, 19, 1, 52, 34, 20, 37, 31, 36, 42, 48, 38, 49, 4, 26, 21, 14, 35, 16, 45, 33, 10, 13, 53]
  | 56 => [28, 23, 15, 22, 47, 12, 48, 45, 35, 7, 6, 4, 38, 14, 20, 25, 27, 21, 49, 54, 46, 50, 26, 29, 13, 9, 19, 11, 39, 42, 51, 10, 36, 1, 17, 40, 55, 5, 31, 3, 8, 52, 2, 16, 33, 44, 24, 43, 34, 18, 41, 53, 30, 37, 32, 56]
  | 59 => [5, 14, 55, 17, 13, 6, 54, 28, 24, 9, 29, 41, 36, 52, 44, 56, 11, 38, 7, 27, 12, 3, 21, 57, 46, 23, 18, 40, 20, 49, 22, 47, 35, 43, 8, 37, 15, 4, 34, 30, 33, 32, 1, 51, 45, 10, 42, 31, 2, 48, 25, 19, 26, 16, 58, 39, 53, 50, 59]
  | 62 => [39, 18, 33, 25, 34, 41, 12, 11, 52, 58, 20, 23, 15, 7, 13, 10, 5, 47, 40, 46, 57, 17, 50, 22, 51, 4, 60, 19, 21, 28, 14, 44, 61, 1, 43, 55, 31, 6, 26, 36, 35, 8, 16, 54, 30, 56, 38, 9, 29, 59, 45, 53, 48, 32, 3, 37, 27, 49, 24, 2, 42, 62]
  | 65 => [9, 38, 61, 13, 57, 23, 19, 4, 55, 46, 28, 59, 52, 60, 24, 40, 6, 63, 49, 1, 41, 43, 33, 47, 18, 7, 48, 3, 56, 5, 20, 22, 26, 17, 50, 8, 53, 54, 11, 42, 39, 12, 27, 25, 16, 2, 31, 10, 45, 37, 21, 44, 64, 34, 51, 29, 35, 36, 32, 15, 30, 14, 58, 62, 65]
  | 68 => [6, 26, 22, 56, 32, 38, 55, 60, 7, 21, 41, 49, 36, 62, 51, 10, 25, 61, 3, 44, 23, 11, 17, 67, 45, 64, 13, 30, 4, 31, 16, 42, 37, 15, 28, 5, 47, 66, 18, 40, 52, 19, 24, 63, 35, 34, 14, 46, 58, 9, 48, 20, 27, 39, 43, 59, 2, 1, 12, 57, 65, 50, 53, 29, 33, 54, 8, 68]
  | 71 => [63, 7, 69, 65, 36, 8, 34, 56, 68, 64, 18, 57, 51, 22, 49, 3, 20, 5, 70, 25, 31, 39, 32, 28, 42, 66, 6, 1, 40, 19, 14, 54, 24, 27, 29, 58, 62, 41, 60, 44, 23, 33, 55, 30, 61, 50, 17, 35, 45, 48, 38, 26, 2, 43, 15, 53, 37, 59, 46, 12, 47, 52, 4, 13, 16, 10, 11, 9, 21, 67, 71]
  | 74 => [37, 21, 47, 62, 46, 43, 13, 29, 30, 25, 73, 55, 3, 58, 19, 36, 10, 32, 11, 52, 49, 1, 34, 60, 5, 56, 20, 68, 57, 28, 39, 38, 59, 42, 67, 71, 63, 70, 53, 7, 64, 8, 31, 48, 72, 40, 15, 16, 50, 6, 66, 61, 22, 26, 17, 23, 12, 41, 4, 35, 54, 24, 69, 27, 2, 14, 18, 51, 9, 45, 33, 44, 65, 74]
  | 77 => [11, 10, 45, 68, 73, 50, 13, 17, 31, 27, 52, 36, 30, 15, 62, 12, 34, 42, 25, 55, 76, 49, 5, 8, 47, 33, 72, 44, 75, 1, 29, 66, 6, 65, 71, 69, 9, 58, 24, 3, 48, 43, 4, 38, 64, 51, 57, 26, 21, 19, 22, 63, 7, 41, 40, 32, 23, 18, 20, 46, 37, 70, 54, 67, 16, 74, 53, 60, 59, 56, 61, 39, 35, 28, 2, 14, 77]
  | 80 => [20, 78, 5, 40, 61, 23, 21, 8, 39, 6, 48, 30, 53, 4, 73, 46, 35, 55, 65, 25, 32, 43, 72, 47, 70, 69, 34, 28, 10, 31, 49, 24, 17, 13, 16, 67, 56, 52, 44, 2, 76, 27, 15, 37, 63, 75, 41, 60, 11, 79, 12, 7, 9, 3, 50, 77, 64, 59, 38, 19, 14, 36, 45, 71, 33, 54, 66, 18, 57, 1, 74, 29, 58, 22, 68, 51, 62, 26, 42, 80]
  | 83 => [18, 75, 68, 5, 7, 59, 45, 46, 66, 42, 10, 65, 14, 69, 11, 12, 53, 62, 76, 78, 30, 20, 52, 17, 26, 29, 57, 39, 2, 50, 19, 22, 54, 47, 58, 60, 37, 80, 74, 55, 72, 28, 13, 9, 24, 81, 79, 48, 73, 40, 27, 61, 23, 32, 31, 49, 15, 77, 4, 43, 33, 3, 51, 34, 56, 71, 41, 8, 16, 67, 25, 21, 64, 36, 1, 63, 6, 70, 82, 38, 44, 35, 83]
  | 86 => [45, 24, 59, 50, 64, 48, 53, 68, 31, 73, 38, 7, 74, 79, 84, 76, 85, 44, 17, 23, 32, 20, 5, 36, 15, 12, 22, 71, 54, 19, 55, 37, 56, 58, 3, 11, 29, 43, 65, 14, 47, 61, 83, 49, 67, 46, 40, 60, 25, 4, 2, 33, 30, 80, 1, 34, 13, 18, 72, 77, 82, 70, 8, 6, 69, 9, 57, 42, 35, 75, 27, 41, 52, 26, 10, 28, 51, 21, 16, 63, 78, 66, 39, 62, 81, 86]
  | 95 => [82, 71, 60, 32, 63, 87, 2, 89, 11, 27, 43, 93, 62, 34, 42, 57, 88, 9, 83, 65, 28, 25, 24, 41, 78, 79, 17, 46, 85, 6, 53, 80, 44, 55, 31, 3, 45, 18, 73, 36, 37, 90, 94, 54, 14, 75, 35, 56, 91, 92, 66, 52, 21, 7, 84, 30, 39, 70, 10, 1, 72, 38, 20, 15, 48, 61, 12, 16, 74, 64, 58, 50, 68, 49, 77, 76, 5, 67, 40, 29, 69, 13, 81, 23, 59, 19, 22, 51, 4, 26, 8, 47, 33, 86, 95]
  | 101 => [15, 41, 32, 68, 94, 87, 63, 86, 66, 60, 35, 10, 59, 73, 81, 69, 33, 37, 3, 61, 53, 16, 11, 34, 20, 67, 93, 4, 78, 31, 38, 49, 25, 88, 55, 80, 54, 36, 48, 90, 13, 14, 47, 79, 82, 64, 22, 62, 43, 58, 57, 92, 95, 7, 23, 6, 100, 96, 19, 51, 85, 99, 28, 5, 2, 98, 77, 46, 29, 17, 74, 65, 42, 30, 76, 1, 75, 12, 18, 97, 27, 56, 44, 21, 8, 24, 91, 45, 72, 26, 71, 83, 9, 84, 70, 50, 39, 40, 52, 89, 101]
  | 107 => [17, 64, 18, 96, 35, 74, 61, 69, 95, 78, 100, 60, 98, 88, 43, 54, 80, 20, 8, 1, 27, 87, 12, 5, 4, 51, 21, 45, 49, 105, 81, 29, 67, 101, 63, 33, 93, 3, 92, 106, 75, 68, 37, 102, 70, 62, 13, 25, 104, 91, 10, 2, 71, 53, 31, 7, 39, 76, 56, 89, 97, 55, 19, 84, 94, 41, 26, 44, 50, 72, 34, 32, 59, 65, 40, 77, 66, 28, 103, 22, 23, 9, 58, 42, 85, 24, 83, 57, 47, 82, 6, 86, 38, 48, 79, 30, 14, 11, 46, 15, 36, 16, 90, 99, 73, 52, 107]
  | 113 => [76, 27, 53, 51, 55, 75, 96, 110, 41, 79, 33, 30, 61, 98, 87, 91, 20, 26, 42, 94, 23, 72, 111, 3, 69, 105, 13, 108, 11, 86, 14, 17, 49, 102, 21, 5, 7, 95, 62, 50, 63, 8, 103, 92, 59, 32, 44, 47, 24, 37, 65, 1, 6, 52, 85, 56, 45, 60, 64, 100, 9, 16, 73, 89, 38, 58, 112, 12, 46, 35, 67, 57, 31, 34, 18, 84, 29, 93, 70, 54, 97, 107, 104, 71, 77, 39, 109, 90, 88, 28, 15, 19, 25, 78, 74, 82, 81, 2, 22, 106, 4, 10, 101, 68, 48, 43, 66, 99, 83, 40, 36, 80, 113]
  | 119 => [16, 113, 77, 40, 8, 50, 99, 53, 62, 4, 110, 29, 66, 114, 46, 85, 52, 5, 37, 81, 108, 82, 3, 88, 72, 56, 78, 83, 118, 14, 98, 76, 20, 65, 13, 60, 109, 74, 104, 100, 33, 28, 22, 1, 17, 69, 57, 2, 79, 116, 94, 24, 9, 105, 32, 97, 30, 80, 89, 84, 10, 58, 92, 11, 44, 47, 27, 91, 71, 35, 21, 26, 87, 59, 86, 36, 115, 90, 107, 103, 93, 45, 7, 42, 73, 12, 19, 64, 15, 67, 112, 31, 49, 34, 70, 61, 25, 75, 51, 48, 106, 39, 117, 68, 101, 38, 95, 111, 43, 54, 55, 63, 6, 96, 23, 18, 41, 102, 119]
  | 122 => [43, 40, 20, 97, 81, 100, 114, 60, 34, 17, 106, 45, 32, 95, 119, 42, 30, 102, 58, 23, 74, 64, 36, 116, 27, 21, 3, 14, 70, 82, 41, 1, 77, 90, 65, 92, 56, 33, 71, 54, 37, 35, 120, 16, 4, 104, 79, 101, 49, 57, 113, 103, 110, 50, 73, 48, 67, 80, 29, 9, 118, 19, 59, 107, 111, 61, 6, 28, 15, 78, 5, 68, 85, 24, 91, 25, 72, 22, 39, 94, 89, 26, 51, 88, 117, 10, 86, 75, 52, 18, 7, 76, 11, 69, 31, 93, 53, 55, 99, 38, 12, 115, 84, 62, 47, 105, 66, 8, 96, 87, 2, 46, 44, 108, 121, 98, 63, 13, 112, 83, 109, 122]
  | 125 => [34, 29, 26, 74, 117, 69, 90, 42, 10, 14, 97, 107, 76, 33, 91, 12, 47, 94, 16, 98, 82, 85, 111, 83, 48, 96, 70, 112, 60, 86, 80, 18, 23, 110, 59, 27, 1, 51, 31, 87, 20, 78, 61, 100, 75, 102, 77, 22, 44, 52, 99, 4, 43, 53, 32, 54, 71, 40, 3, 38, 64, 79, 109, 119, 46, 118, 67, 58, 36, 65, 84, 25, 120, 106, 116, 55, 49, 19, 66, 28, 13, 103, 41, 2, 11, 115, 24, 101, 114, 104, 56, 63, 123, 73, 30, 37, 8, 50, 105, 124, 9, 57, 7, 21, 92, 72, 122, 89, 93, 108, 17, 95, 45, 121, 62, 68, 81, 15, 39, 35, 6, 5, 113, 88, 125]
  | 128 => [8, 75, 60, 9, 55, 23, 28, 121, 66, 39, 27, 83, 123, 57, 117, 52, 74, 85, 111, 1, 116, 84, 95, 24, 104, 38, 72, 10, 30, 63, 43, 103, 100, 88, 110, 119, 15, 92, 79, 25, 69, 33, 31, 86, 41, 73, 125, 34, 59, 80, 61, 127, 29, 114, 64, 87, 109, 54, 22, 118, 45, 19, 71, 97, 13, 11, 14, 78, 32, 91, 65, 47, 113, 82, 94, 20, 115, 18, 7, 96, 35, 90, 17, 42, 81, 76, 44, 50, 124, 107, 77, 120, 98, 2, 49, 106, 102, 68, 3, 93, 48, 112, 36, 12, 26, 53, 62, 51, 56, 89, 46, 99, 21, 122, 126, 105, 70, 4, 37, 67, 16, 6, 58, 40, 5, 101, 108, 128]
  | 134 => [37, 23, 98, 20, 64, 123, 92, 85, 32, 132, 7, 56, 93, 95, 74, 59, 16, 83, 66, 81, 101, 91, 21, 70, 117, 131, 71, 57, 72, 63, 106, 89, 54, 55, 107, 111, 31, 46, 118, 97, 61, 19, 112, 40, 108, 109, 50, 84, 127, 34, 69, 105, 45, 18, 121, 1, 86, 22, 79, 129, 44, 126, 68, 100, 80, 62, 65, 25, 6, 9, 29, 47, 96, 125, 35, 58, 10, 103, 120, 38, 73, 67, 2, 110, 4, 60, 12, 90, 8, 78, 3, 115, 39, 36, 15, 52, 24, 28, 99, 42, 41, 133, 49, 48, 128, 122, 51, 114, 88, 11, 75, 119, 13, 124, 130, 102, 43, 53, 116, 82, 26, 5, 76, 17, 27, 87, 33, 77, 104, 113, 30, 14, 94, 134]
  | 146 => [97, 90, 53, 113, 32, 35, 2, 54, 7, 25, 101, 40, 50, 36, 96, 102, 6, 133, 66, 45, 51, 118, 9, 75, 141, 1, 125, 57, 70, 99, 31, 108, 103, 19, 144, 143, 136, 56, 100, 79, 34, 86, 130, 68, 8, 145, 63, 43, 73, 121, 80, 27, 81, 109, 58, 13, 44, 22, 129, 82, 98, 83, 49, 105, 3, 85, 114, 64, 127, 41, 132, 37, 67, 137, 42, 59, 15, 20, 139, 107, 94, 128, 29, 14, 84, 134, 26, 106, 116, 47, 28, 52, 55, 122, 38, 74, 93, 131, 142, 104, 120, 87, 21, 92, 12, 140, 126, 124, 60, 46, 88, 4, 10, 138, 72, 23, 11, 89, 77, 61, 135, 76, 5, 78, 71, 95, 18, 112, 62, 117, 69, 65, 48, 123, 16, 39, 115, 30, 17, 119, 111, 24, 33, 91, 110, 146]
  | 155 => [16, 3, 26, 98, 88, 152, 94, 35, 110, 104, 92, 120, 42, 9, 114, 77, 134, 113, 83, 93, 37, 28, 25, 85, 5, 46, 100, 61, 124, 133, 90, 29, 141, 23, 146, 47, 107, 71, 123, 122, 56, 106, 149, 67, 78, 55, 7, 40, 73, 128, 8, 60, 62, 32, 140, 109, 21, 14, 103, 111, 132, 75, 127, 4, 48, 115, 24, 20, 43, 17, 69, 31, 79, 10, 2, 12, 38, 148, 125, 11, 130, 144, 6, 59, 52, 147, 97, 86, 145, 101, 66, 116, 138, 53, 63, 13, 137, 136, 15, 153, 108, 64, 54, 45, 121, 151, 33, 1, 76, 96, 135, 80, 50, 118, 117, 68, 142, 91, 36, 70, 131, 139, 51, 126, 65, 129, 72, 18, 95, 49, 99, 82, 84, 74, 119, 39, 27, 58, 57, 44, 34, 105, 87, 89, 19, 102, 150, 112, 30, 22, 143, 41, 81, 154, 155]
  | 161 => [46, 51, 37, 152, 77, 127, 100, 104, 90, 147, 140, 145, 115, 133, 63, 128, 67, 6, 42, 134, 39, 110, 86, 146, 32, 18, 98, 21, 5, 8, 123, 10, 131, 16, 7, 126, 71, 74, 111, 38, 96, 118, 19, 72, 31, 91, 79, 143, 13, 124, 89, 135, 55, 40, 88, 159, 151, 36, 53, 68, 156, 75, 25, 141, 28, 82, 2, 149, 109, 103, 23, 47, 87, 17, 22, 56, 50, 106, 153, 14, 45, 121, 54, 9, 142, 24, 99, 95, 52, 97, 58, 59, 73, 69, 30, 70, 49, 66, 107, 158, 130, 64, 160, 34, 125, 29, 12, 60, 11, 93, 20, 81, 65, 112, 41, 114, 113, 33, 105, 44, 116, 78, 122, 26, 4, 117, 102, 85, 48, 119, 76, 108, 120, 83, 61, 132, 157, 92, 94, 35, 15, 139, 129, 62, 138, 3, 137, 148, 43, 101, 84, 150, 154, 136, 1, 27, 80, 155, 144, 57, 161]
  | _ => []

private def goodPlan (n : ℕ) (ls : List ℕ) : Prop :=
  ls.all (fun x => decide (0 < x)) = true ∧
    (ls.map (·+1)).sum + 2 ≤ n ∧
    (ls.map (fun x => x*x-1)).sum = ((n%3)*n^2+2*n)/3

private instance (n : ℕ) (ls : List ℕ) : Decidable (goodPlan n ls) := by
  unfold goodPlan
  infer_instance

private def goodPermutation (n : ℕ) (p : List ℕ) : Prop :=
  p.Perm (List.range' 1 n) ∧ p.getLast? = some n ∧
    p.head?.getD 0 < (p[n-2]?).getD 0 ∧ cyclicProductSum p % n^2 = 0

private instance (n : ℕ) (p : List ℕ) : Decidable (goodPermutation n p) := by
  unfold goodPermutation
  infer_instance

private def goodAt (n : ℕ) : Prop :=
  5 < n → goodPlan n (smallPlan n) ∨ goodPermutation n (smallPermutation n)

private instance (n : ℕ) : Decidable (goodAt n) := by
  unfold goodAt
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part0 : ∀ j : Fin 32, goodAt (0 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part1 : ∀ j : Fin 32, goodAt (32 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part2 : ∀ j : Fin 32, goodAt (64 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part3 : ∀ j : Fin 32, goodAt (96 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part4 : ∀ j : Fin 32, goodAt (128 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part5 : ∀ j : Fin 32, goodAt (160 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part6 : ∀ j : Fin 32, goodAt (192 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part7 : ∀ j : Fin 32, goodAt (224 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part8 : ∀ j : Fin 32, goodAt (256 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part9 : ∀ j : Fin 32, goodAt (288 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part10 : ∀ j : Fin 32, goodAt (320 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part11 : ∀ j : Fin 32, goodAt (352 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part12 : ∀ j : Fin 32, goodAt (384 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part13 : ∀ j : Fin 32, goodAt (416 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part14 : ∀ j : Fin 32, goodAt (448 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part15 : ∀ j : Fin 32, goodAt (480 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part16 : ∀ j : Fin 32, goodAt (512 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part17 : ∀ j : Fin 32, goodAt (544 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part18 : ∀ j : Fin 32, goodAt (576 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part19 : ∀ j : Fin 32, goodAt (608 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part20 : ∀ j : Fin 32, goodAt (640 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part21 : ∀ j : Fin 32, goodAt (672 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part22 : ∀ j : Fin 32, goodAt (704 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part23 : ∀ j : Fin 32, goodAt (736 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part24 : ∀ j : Fin 32, goodAt (768 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part25 : ∀ j : Fin 32, goodAt (800 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part26 : ∀ j : Fin 32, goodAt (832 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part27 : ∀ j : Fin 32, goodAt (864 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part28 : ∀ j : Fin 32, goodAt (896 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part29 : ∀ j : Fin 32, goodAt (928 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part30 : ∀ j : Fin 32, goodAt (960 + j.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem part31 : ∀ j : Fin 32, goodAt (992 + j.val) := by
  decide +kernel

private theorem inPart (i j : Fin 32) : goodAt (i.val*32+j.val) :=
  match i with
  | ⟨0, _⟩ => part0 j
  | ⟨1, _⟩ => part1 j
  | ⟨2, _⟩ => part2 j
  | ⟨3, _⟩ => part3 j
  | ⟨4, _⟩ => part4 j
  | ⟨5, _⟩ => part5 j
  | ⟨6, _⟩ => part6 j
  | ⟨7, _⟩ => part7 j
  | ⟨8, _⟩ => part8 j
  | ⟨9, _⟩ => part9 j
  | ⟨10, _⟩ => part10 j
  | ⟨11, _⟩ => part11 j
  | ⟨12, _⟩ => part12 j
  | ⟨13, _⟩ => part13 j
  | ⟨14, _⟩ => part14 j
  | ⟨15, _⟩ => part15 j
  | ⟨16, _⟩ => part16 j
  | ⟨17, _⟩ => part17 j
  | ⟨18, _⟩ => part18 j
  | ⟨19, _⟩ => part19 j
  | ⟨20, _⟩ => part20 j
  | ⟨21, _⟩ => part21 j
  | ⟨22, _⟩ => part22 j
  | ⟨23, _⟩ => part23 j
  | ⟨24, _⟩ => part24 j
  | ⟨25, _⟩ => part25 j
  | ⟨26, _⟩ => part26 j
  | ⟨27, _⟩ => part27 j
  | ⟨28, _⟩ => part28 j
  | ⟨29, _⟩ => part29 j
  | ⟨30, _⟩ => part30 j
  | ⟨31, _⟩ => part31 j
  | ⟨k+32, h⟩ => by omega

private theorem entries (k : Fin 1024) : goodAt k.val := by
  have h := inPart ⟨k.val/32, by omega⟩ ⟨k.val%32, by omega⟩
  change goodAt (k.val/32*32+k.val%32) at h
  simpa only [show k.val/32*32+k.val%32=k.val by omega] using h

theorem small_cases (n : ℕ) (low : 5 < n) (high : n < 1024)
    (plan : ∀ ls : List ℕ, (∀ x ∈ ls, 0 < x) → (ls.map (·+1)).sum + 2 ≤ n →
      (ls.map (fun x => x*x-1)).sum = ((n%3)*n^2+2*n)/3 → 0 < a n)
    (witness : ∀ p : List ℕ, p.Perm (List.range' 1 n) → p.getLast? = some n →
      p.head?.getD 0 < (p[n-2]?).getD 0 → cyclicProductSum p % n^2 = 0 → 0 < a n) : 0 < a n := by
  rcases entries ⟨n,high⟩ low with h | h
  · obtain ⟨hp,hw,hr⟩ := h
    exact plan _ (fun x hx => of_decide_eq_true (List.all_eq_true.mp hp x hx)) hw hr
  · obtain ⟨hp,hl,hb,hr⟩ := h
    exact witness _ hp hl hb hr

end CyclicBuild

theorem OMA.solution : type_of% @OMA.S_oeis_a346391.main := by
  intro n hn
  by_cases h : n < 1024
  · apply CyclicBuild.small_cases n hn h
    · exact CyclicBuild.plan_solution n hn
    · exact CyclicBuild.board_positive n
  · obtain ⟨ls,hp,hw,hr⟩ := CyclicBuild.large_plan n (by omega)
    exact CyclicBuild.plan_solution n hn ls hp hw hr
