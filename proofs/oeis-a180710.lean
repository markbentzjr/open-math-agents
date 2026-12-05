import OMAStatements.S_oeis_a180710

/-!
# The first counterexample to the divisibility conjecture for OEIS A180710

For Paul D. Hanna's sequence, sigma(64) is 127 and a(64) has remainder 43.
The kernel checks the factorization of every divisor-sum argument through
index 64 and proves divisibility at all earlier positive indices. Each row
contains distinct prime powers. Products link consecutive rows, and Lucas
certificates or trial division prove the primality of every base. Factors
from the Cunningham Project's tables aided discovery of some large rows.
The registered sequence translation is by @trador01.
-/

/- Evaluate the sum of divisors from a complete list of distinct prime powers. -/

namespace OMA.A180710

def factorValue (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map (fun pe => pe.1 ^ pe.2)).prod

def sigmaValue (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map (fun pe => (pe.1 ^ (pe.2 + 1) - 1) / (pe.1 - 1))).prod

theorem sigma_factorValue (xs : List (ℕ × ℕ)) (primes : ∀ pe ∈ xs, pe.1.Prime)
    (distinct : (xs.map Prod.fst).Nodup) :
    ArithmeticFunction.sigma 1 (factorValue xs) = sigmaValue xs := by
  induction xs with
  | nil => simp [factorValue,sigmaValue]
  | cons h xs ih =>
    have prime := primes h (List.mem_cons_self ..)
    have rest (p : ℕ × ℕ) (hp : p∈xs) := primes p (List.mem_cons_of_mem _ hp)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have cop : (h.1 ^ h.2).Coprime (factorValue xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hq
      exact Nat.coprime_pow_primes _ _ prime (rest p mem)
        (fun eq => fresh (eq ▸ List.mem_map_of_mem mem))
    change ArithmeticFunction.sigma 1 (h.1^h.2 * factorValue xs) =
      ((h.1^(h.2+1)-1)/(h.1-1))*sigmaValue xs
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      ih rest nd, ArithmeticFunction.sigma_one_apply_prime_pow prime,
      ←geom_sum_mul_of_one_le prime.one_lt.le (h.2+1), Nat.mul_div_cancel _ (Nat.sub_pos_of_lt prime.one_lt)]

end OMA.A180710

/- Lucas certificates for the primes appearing in the divisor-sum iteration.
Binary modular exponentiation keeps every intermediate integer bounded. -/
namespace OMA.A180710

private def squares (m g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e => if e = 0 then 1 else
    let x := squares m g t (e / 2)
    (x*x * (if e%2 = 0 then 1 else g)) % m

private lemma squares_cast (m g t e : ℕ) (h : e < 2^t) :
    (squares m g t e : ZMod m) = (g : ZMod m)^e := by
  induction t generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, squares]
  | succ t ih =>
    rw [pow_succ] at h
    by_cases he : e = 0
    · simp [he, squares]
    have hsmall : e / 2 < 2^t := by omega
    simp only [squares, if_neg he, ZMod.natCast_mod, Nat.cast_mul, ih _ hsmall]
    by_cases even : e % 2 = 0
    · rw [if_pos even, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · rw [if_neg even, ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma squares_lt {m : ℕ} (hm : 1 < m) (g t e : ℕ) : squares m g t e < m := by
  cases t with
  | zero => exact hm
  | succ t =>
    simp only [squares]
    split
    · exact hm
    · exact Nat.mod_lt _ (by omega)

private def residue (m g e : ℕ) := squares m g (Nat.log 2 e + 1) e

private lemma residue_iff {m : ℕ} (hm : 1 < m) (g e : ℕ) :
    residue m g e = 1 ↔ (g : ZMod m) ^ e = 1 := by
  have hc := squares_cast m g (Nat.log 2 e+1) e (Nat.lt_pow_succ_log_self (by decide) _)
  change (residue m g e : ZMod m) = _ at hc
  rw [← hc]
  constructor
  · intro h
    simp [h]
  · intro h
    have := congrArg ZMod.val h
    have hr : residue m g e < m := squares_lt hm ..
    rwa [ZMod.val_natCast_of_lt hr, ZMod.val_one'' (by omega)] at this

private abbrev Certified := {p : ℕ // Nat.Prime p}

private def lucasCheck (p g : ℕ) (fs : List (Certified × ℕ)) : Bool :=
  decide (1 < p) && ((fs.map (fun f => f.1.val ^ f.2)).prod == p-1) &&
  (residue p g (p-1) == 1) &&
  fs.all (fun f => !(residue p g ((p-1)/f.1.val) == 1))

private def certify (p g : ℕ) (fs : List (Certified × ℕ))
    (h : lucasCheck p g fs = true) : Certified := ⟨p, by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hpos,hprod⟩,hpow⟩,hall⟩ := h
  refine lucas_primality p (g : ZMod p) ((residue_iff hpos _ _).mp hpow) ?_
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨z,e⟩,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq z.prop).mp (hq.dvd_of_dvd_pow dv)
  subst q
  exact fun he => hall _ hf ((residue_iff hpos _ _).mpr he)⟩


private def c0 : Certified := ⟨2, by decide +kernel⟩
private def c1 : Certified := ⟨3, by decide +kernel⟩
private def c2 : Certified := ⟨5, by decide +kernel⟩
private def c3 : Certified := ⟨7, by decide +kernel⟩
private def c4 : Certified := ⟨11, by decide +kernel⟩
private def c5 : Certified := ⟨13, by decide +kernel⟩
private def c6 : Certified := ⟨17, by decide +kernel⟩
private def c7 : Certified := ⟨19, by decide +kernel⟩
private def c8 : Certified := ⟨23, by decide +kernel⟩
private def c9 : Certified := ⟨29, by decide +kernel⟩
private def c10 : Certified := ⟨31, by decide +kernel⟩
private def c11 : Certified := ⟨37, by decide +kernel⟩
private def c12 : Certified := ⟨41, by decide +kernel⟩
private def c13 : Certified := ⟨43, by decide +kernel⟩
private def c14 : Certified := ⟨47, by decide +kernel⟩
private def c15 : Certified := ⟨53, by decide +kernel⟩
private def c16 : Certified := ⟨59, by decide +kernel⟩
private def c17 : Certified := ⟨61, by decide +kernel⟩
private def c18 : Certified := ⟨67, by decide +kernel⟩
private def c19 : Certified := ⟨71, by decide +kernel⟩
private def c20 : Certified := ⟨73, by decide +kernel⟩
private def c21 : Certified := ⟨79, by decide +kernel⟩
private def c22 : Certified := ⟨83, by decide +kernel⟩
private def c23 : Certified := ⟨89, by decide +kernel⟩
private def c24 : Certified := ⟨97, by decide +kernel⟩
private def c25 : Certified := ⟨101, by decide +kernel⟩
private def c26 : Certified := ⟨103, by decide +kernel⟩
private def c27 : Certified := ⟨107, by decide +kernel⟩
private def c28 : Certified := ⟨109, by decide +kernel⟩
private def c29 : Certified := ⟨113, by decide +kernel⟩
private def c30 : Certified := ⟨127, by decide +kernel⟩
private def c31 : Certified := ⟨131, by decide +kernel⟩
private def c32 : Certified := ⟨137, by decide +kernel⟩
private def c33 : Certified := ⟨139, by decide +kernel⟩
private def c34 : Certified := ⟨149, by decide +kernel⟩
private def c35 : Certified := ⟨151, by decide +kernel⟩
private def c36 : Certified := ⟨157, by decide +kernel⟩
private def c37 : Certified := ⟨163, by decide +kernel⟩
private def c38 : Certified := ⟨167, by decide +kernel⟩
private def c39 : Certified := ⟨173, by decide +kernel⟩
private def c40 : Certified := ⟨179, by decide +kernel⟩
private def c41 : Certified := ⟨181, by decide +kernel⟩
private def c42 : Certified := ⟨191, by decide +kernel⟩
private def c43 : Certified := ⟨193, by decide +kernel⟩
private def c44 : Certified := ⟨197, by decide +kernel⟩
private def c45 : Certified := ⟨199, by decide +kernel⟩
private def c46 : Certified := ⟨211, by decide +kernel⟩
private def c47 : Certified := ⟨223, by decide +kernel⟩
private def c48 : Certified := ⟨227, by decide +kernel⟩
private def c49 : Certified := ⟨229, by decide +kernel⟩
private def c50 : Certified := ⟨233, by decide +kernel⟩
private def c51 : Certified := ⟨239, by decide +kernel⟩
private def c52 : Certified := ⟨241, by decide +kernel⟩
private def c53 : Certified := ⟨251, by decide +kernel⟩
private def c54 : Certified := ⟨257, by decide +kernel⟩
private def c55 : Certified := ⟨263, by decide +kernel⟩
private def c56 : Certified := ⟨269, by decide +kernel⟩
private def c57 : Certified := ⟨271, by decide +kernel⟩
private def c58 : Certified := ⟨277, by decide +kernel⟩
private def c59 : Certified := ⟨281, by decide +kernel⟩
private def c60 : Certified := ⟨283, by decide +kernel⟩
private def c61 : Certified := ⟨293, by decide +kernel⟩
private def c62 : Certified := ⟨307, by decide +kernel⟩
private def c63 : Certified := ⟨311, by decide +kernel⟩
private def c64 : Certified := ⟨313, by decide +kernel⟩
private def c65 : Certified := ⟨317, by decide +kernel⟩
private def c66 : Certified := ⟨331, by decide +kernel⟩
private def c67 : Certified := ⟨337, by decide +kernel⟩
private def c68 : Certified := ⟨347, by decide +kernel⟩
private def c69 : Certified := ⟨349, by decide +kernel⟩
private def c70 : Certified := ⟨353, by decide +kernel⟩
private def c71 : Certified := ⟨359, by decide +kernel⟩
private def c72 : Certified := ⟨367, by decide +kernel⟩
private def c73 : Certified := ⟨373, by decide +kernel⟩
private def c74 : Certified := ⟨379, by decide +kernel⟩
private def c75 : Certified := ⟨383, by decide +kernel⟩
private def c76 : Certified := ⟨389, by decide +kernel⟩
private def c77 : Certified := ⟨397, by decide +kernel⟩
private def c78 : Certified := ⟨401, by decide +kernel⟩
private def c79 : Certified := ⟨409, by decide +kernel⟩
private def c80 : Certified := ⟨419, by decide +kernel⟩
private def c81 : Certified := ⟨421, by decide +kernel⟩
private def c82 : Certified := ⟨431, by decide +kernel⟩
private def c83 : Certified := ⟨433, by decide +kernel⟩
private def c84 : Certified := ⟨439, by decide +kernel⟩
private def c85 : Certified := ⟨443, by decide +kernel⟩
private def c86 : Certified := ⟨449, by decide +kernel⟩
private def c87 : Certified := ⟨457, by decide +kernel⟩
private def c88 : Certified := ⟨461, by decide +kernel⟩
private def c89 : Certified := ⟨463, by decide +kernel⟩
private def c90 : Certified := ⟨467, by decide +kernel⟩
private def c91 : Certified := ⟨479, by decide +kernel⟩
private def c92 : Certified := ⟨487, by decide +kernel⟩
private def c93 : Certified := ⟨491, by decide +kernel⟩
private def c94 : Certified := ⟨499, by decide +kernel⟩
private def c95 : Certified := ⟨503, by decide +kernel⟩
private def c96 : Certified := ⟨509, by decide +kernel⟩
private def c97 : Certified := ⟨521, by decide +kernel⟩
private def c98 : Certified := ⟨523, by decide +kernel⟩
private def c99 : Certified := ⟨541, by decide +kernel⟩
private def c100 : Certified := ⟨547, by decide +kernel⟩
private def c101 : Certified := ⟨557, by decide +kernel⟩
private def c102 : Certified := ⟨563, by decide +kernel⟩
private def c103 : Certified := ⟨569, by decide +kernel⟩
private def c104 : Certified := ⟨571, by decide +kernel⟩
private def c105 : Certified := ⟨577, by decide +kernel⟩
private def c106 : Certified := ⟨587, by decide +kernel⟩
private def c107 : Certified := ⟨593, by decide +kernel⟩
private def c108 : Certified := ⟨599, by decide +kernel⟩
private def c109 : Certified := ⟨601, by decide +kernel⟩
private def c110 : Certified := ⟨607, by decide +kernel⟩
private def c111 : Certified := ⟨613, by decide +kernel⟩
private def c112 : Certified := ⟨617, by decide +kernel⟩
private def c113 : Certified := ⟨619, by decide +kernel⟩
private def c114 : Certified := ⟨631, by decide +kernel⟩
private def c115 : Certified := ⟨641, by decide +kernel⟩
private def c116 : Certified := ⟨643, by decide +kernel⟩
private def c117 : Certified := ⟨647, by decide +kernel⟩
private def c118 : Certified := ⟨653, by decide +kernel⟩
private def c119 : Certified := ⟨659, by decide +kernel⟩
private def c120 : Certified := ⟨661, by decide +kernel⟩
private def c121 : Certified := ⟨673, by decide +kernel⟩
private def c122 : Certified := ⟨677, by decide +kernel⟩
private def c123 : Certified := ⟨683, by decide +kernel⟩
private def c124 : Certified := ⟨691, by decide +kernel⟩
private def c125 : Certified := ⟨701, by decide +kernel⟩
private def c126 : Certified := ⟨709, by decide +kernel⟩
private def c127 : Certified := ⟨719, by decide +kernel⟩
private def c128 : Certified := ⟨727, by decide +kernel⟩
private def c129 : Certified := ⟨733, by decide +kernel⟩
private def c130 : Certified := ⟨739, by decide +kernel⟩
private def c131 : Certified := ⟨743, by decide +kernel⟩
private def c132 : Certified := ⟨751, by decide +kernel⟩
private def c133 : Certified := ⟨757, by decide +kernel⟩
private def c134 : Certified := ⟨761, by decide +kernel⟩
private def c135 : Certified := ⟨769, by decide +kernel⟩
private def c136 : Certified := ⟨773, by decide +kernel⟩
private def c137 : Certified := ⟨797, by decide +kernel⟩
private def c138 : Certified := ⟨809, by decide +kernel⟩
private def c139 : Certified := ⟨821, by decide +kernel⟩
private def c140 : Certified := ⟨823, by decide +kernel⟩
private def c141 : Certified := ⟨827, by decide +kernel⟩
private def c142 : Certified := ⟨829, by decide +kernel⟩
private def c143 : Certified := ⟨853, by decide +kernel⟩
private def c144 : Certified := ⟨857, by decide +kernel⟩
private def c145 : Certified := ⟨859, by decide +kernel⟩
private def c146 : Certified := ⟨877, by decide +kernel⟩
private def c147 : Certified := ⟨881, by decide +kernel⟩
private def c148 : Certified := ⟨883, by decide +kernel⟩
private def c149 : Certified := ⟨911, by decide +kernel⟩
private def c150 : Certified := ⟨937, by decide +kernel⟩
private def c151 : Certified := ⟨941, by decide +kernel⟩
private def c152 : Certified := ⟨947, by decide +kernel⟩
private def c153 : Certified := ⟨953, by decide +kernel⟩
private def c154 : Certified := ⟨967, by decide +kernel⟩
private def c155 : Certified := ⟨971, by decide +kernel⟩
private def c156 : Certified := ⟨983, by decide +kernel⟩
private def c157 : Certified := ⟨991, by decide +kernel⟩
private def c158 : Certified := ⟨997, by decide +kernel⟩
private def c159 : Certified := ⟨1013, by decide +kernel⟩
private def c160 : Certified := ⟨1031, by decide +kernel⟩
private def c161 : Certified := ⟨1033, by decide +kernel⟩
private def c162 : Certified := ⟨1039, by decide +kernel⟩
private def c163 : Certified := ⟨1049, by decide +kernel⟩
private def c164 : Certified := ⟨1061, by decide +kernel⟩
private def c165 : Certified := ⟨1063, by decide +kernel⟩
private def c166 : Certified := ⟨1069, by decide +kernel⟩
private def c167 : Certified := ⟨1087, by decide +kernel⟩
private def c168 : Certified := ⟨1091, by decide +kernel⟩
private def c169 : Certified := ⟨1093, by decide +kernel⟩
private def c170 : Certified := ⟨1097, by decide +kernel⟩
private def c171 : Certified := ⟨1103, by decide +kernel⟩
private def c172 : Certified := ⟨1109, by decide +kernel⟩
private def c173 : Certified := ⟨1117, by decide +kernel⟩
private def c174 : Certified := ⟨1123, by decide +kernel⟩
private def c175 : Certified := ⟨1151, by decide +kernel⟩
private def c176 : Certified := ⟨1153, by decide +kernel⟩
private def c177 : Certified := ⟨1163, by decide +kernel⟩
private def c178 : Certified := ⟨1171, by decide +kernel⟩
private def c179 : Certified := ⟨1187, by decide +kernel⟩
private def c180 : Certified := ⟨1193, by decide +kernel⟩
private def c181 : Certified := ⟨1201, by decide +kernel⟩
private def c182 : Certified := ⟨1213, by decide +kernel⟩
private def c183 : Certified := ⟨1223, by decide +kernel⟩
private def c184 : Certified := ⟨1229, by decide +kernel⟩
private def c185 : Certified := ⟨1231, by decide +kernel⟩
private def c186 : Certified := ⟨1237, by decide +kernel⟩
private def c187 : Certified := ⟨1249, by decide +kernel⟩
private def c188 : Certified := ⟨1259, by decide +kernel⟩
private def c189 : Certified := ⟨1277, by decide +kernel⟩
private def c190 : Certified := ⟨1279, by decide +kernel⟩
private def c191 : Certified := ⟨1283, by decide +kernel⟩
private def c192 : Certified := ⟨1289, by decide +kernel⟩
private def c193 : Certified := ⟨1297, by decide +kernel⟩
private def c194 : Certified := ⟨1301, by decide +kernel⟩
private def c195 : Certified := ⟨1307, by decide +kernel⟩
private def c196 : Certified := ⟨1319, by decide +kernel⟩
private def c197 : Certified := ⟨1321, by decide +kernel⟩
private def c198 : Certified := ⟨1361, by decide +kernel⟩
private def c199 : Certified := ⟨1367, by decide +kernel⟩
private def c200 : Certified := ⟨1381, by decide +kernel⟩
private def c201 : Certified := ⟨1399, by decide +kernel⟩
private def c202 : Certified := ⟨1409, by decide +kernel⟩
private def c203 : Certified := ⟨1423, by decide +kernel⟩
private def c204 : Certified := ⟨1427, by decide +kernel⟩
private def c205 : Certified := ⟨1429, by decide +kernel⟩
private def c206 : Certified := ⟨1433, by decide +kernel⟩
private def c207 : Certified := ⟨1439, by decide +kernel⟩
private def c208 : Certified := ⟨1451, by decide +kernel⟩
private def c209 : Certified := ⟨1459, by decide +kernel⟩
private def c210 : Certified := ⟨1471, by decide +kernel⟩
private def c211 : Certified := ⟨1481, by decide +kernel⟩
private def c212 : Certified := ⟨1483, by decide +kernel⟩
private def c213 : Certified := ⟨1489, by decide +kernel⟩
private def c214 : Certified := ⟨1493, by decide +kernel⟩
private def c215 : Certified := ⟨1499, by decide +kernel⟩
private def c216 : Certified := ⟨1511, by decide +kernel⟩
private def c217 : Certified := ⟨1523, by decide +kernel⟩
private def c218 : Certified := ⟨1559, by decide +kernel⟩
private def c219 : Certified := ⟨1567, by decide +kernel⟩
private def c220 : Certified := ⟨1583, by decide +kernel⟩
private def c221 : Certified := ⟨1597, by decide +kernel⟩
private def c222 : Certified := ⟨1601, by decide +kernel⟩
private def c223 : Certified := ⟨1609, by decide +kernel⟩
private def c224 : Certified := ⟨1613, by decide +kernel⟩
private def c225 : Certified := ⟨1619, by decide +kernel⟩
private def c226 : Certified := ⟨1627, by decide +kernel⟩
private def c227 : Certified := ⟨1637, by decide +kernel⟩
private def c228 : Certified := ⟨1693, by decide +kernel⟩
private def c229 : Certified := ⟨1699, by decide +kernel⟩
private def c230 : Certified := ⟨1723, by decide +kernel⟩
private def c231 : Certified := ⟨1741, by decide +kernel⟩
private def c232 : Certified := ⟨1777, by decide +kernel⟩
private def c233 : Certified := ⟨1783, by decide +kernel⟩
private def c234 : Certified := ⟨1789, by decide +kernel⟩
private def c235 : Certified := ⟨1801, by decide +kernel⟩
private def c236 : Certified := ⟨1811, by decide +kernel⟩
private def c237 : Certified := ⟨1861, by decide +kernel⟩
private def c238 : Certified := ⟨1871, by decide +kernel⟩
private def c239 : Certified := ⟨1901, by decide +kernel⟩
private def c240 : Certified := ⟨1913, by decide +kernel⟩
private def c241 : Certified := ⟨1949, by decide +kernel⟩
private def c242 : Certified := ⟨1951, by decide +kernel⟩
private def c243 : Certified := ⟨1973, by decide +kernel⟩
private def c244 : Certified := ⟨1987, by decide +kernel⟩
private def c245 := certify 2003 5 [(c0,1),(c3,1),(c4,1),(c5,1)] (by decide +kernel)
private def c246 := certify 2011 3 [(c0,1),(c1,1),(c2,1),(c18,1)] (by decide +kernel)
private def c247 := certify 2017 5 [(c0,5),(c1,2),(c3,1)] (by decide +kernel)
private def c248 := certify 2027 2 [(c0,1),(c159,1)] (by decide +kernel)
private def c249 := certify 2063 5 [(c0,1),(c160,1)] (by decide +kernel)
private def c250 := certify 2081 3 [(c0,5),(c2,1),(c5,1)] (by decide +kernel)
private def c251 := certify 2083 2 [(c0,1),(c1,1),(c68,1)] (by decide +kernel)
private def c252 := certify 2087 5 [(c0,1),(c3,1),(c34,1)] (by decide +kernel)
private def c253 := certify 2089 7 [(c0,3),(c1,2),(c9,1)] (by decide +kernel)
private def c254 := certify 2111 7 [(c0,1),(c2,1),(c46,1)] (by decide +kernel)
private def c255 := certify 2113 5 [(c0,6),(c1,1),(c4,1)] (by decide +kernel)
private def c256 := certify 2131 2 [(c0,1),(c1,1),(c2,1),(c19,1)] (by decide +kernel)
private def c257 := certify 2137 10 [(c0,3),(c1,1),(c23,1)] (by decide +kernel)
private def c258 := certify 2141 2 [(c0,2),(c2,1),(c27,1)] (by decide +kernel)
private def c259 := certify 2161 23 [(c0,4),(c1,3),(c2,1)] (by decide +kernel)
private def c260 := certify 2179 7 [(c0,1),(c1,2),(c4,2)] (by decide +kernel)
private def c261 := certify 2207 5 [(c0,1),(c171,1)] (by decide +kernel)
private def c262 := certify 2213 2 [(c0,2),(c3,1),(c21,1)] (by decide +kernel)
private def c263 := certify 2221 2 [(c0,2),(c1,1),(c2,1),(c11,1)] (by decide +kernel)
private def c264 := certify 2237 2 [(c0,2),(c5,1),(c13,1)] (by decide +kernel)
private def c265 := certify 2239 3 [(c0,1),(c1,1),(c73,1)] (by decide +kernel)
private def c266 := certify 2243 2 [(c0,1),(c7,1),(c16,1)] (by decide +kernel)
private def c267 := certify 2251 7 [(c0,1),(c1,2),(c2,3)] (by decide +kernel)
private def c268 := certify 2267 2 [(c0,1),(c4,1),(c26,1)] (by decide +kernel)
private def c269 := certify 2269 2 [(c0,2),(c1,4),(c3,1)] (by decide +kernel)
private def c270 := certify 2273 3 [(c0,5),(c19,1)] (by decide +kernel)
private def c271 := certify 2281 7 [(c0,3),(c1,1),(c2,1),(c7,1)] (by decide +kernel)
private def c272 := certify 2297 5 [(c0,3),(c3,1),(c12,1)] (by decide +kernel)
private def c273 := certify 2333 2 [(c0,2),(c4,1),(c15,1)] (by decide +kernel)
private def c274 := certify 2351 13 [(c0,1),(c2,2),(c14,1)] (by decide +kernel)
private def c275 := certify 2371 2 [(c0,1),(c1,1),(c2,1),(c21,1)] (by decide +kernel)
private def c276 := certify 2393 3 [(c0,3),(c5,1),(c8,1)] (by decide +kernel)
private def c277 := certify 2411 6 [(c0,1),(c2,1),(c52,1)] (by decide +kernel)
private def c278 := certify 2437 2 [(c0,2),(c1,1),(c3,1),(c9,1)] (by decide +kernel)
private def c279 := certify 2459 2 [(c0,1),(c184,1)] (by decide +kernel)
private def c280 := certify 2467 2 [(c0,1),(c1,2),(c32,1)] (by decide +kernel)
private def c281 := certify 2477 2 [(c0,2),(c113,1)] (by decide +kernel)
private def c282 := certify 2521 17 [(c0,3),(c1,2),(c2,1),(c3,1)] (by decide +kernel)
private def c283 := certify 2531 2 [(c0,1),(c2,1),(c4,1),(c8,1)] (by decide +kernel)
private def c284 := certify 2549 2 [(c0,2),(c3,2),(c5,1)] (by decide +kernel)
private def c285 := certify 2551 6 [(c0,1),(c1,1),(c2,2),(c6,1)] (by decide +kernel)
private def c286 := certify 2557 2 [(c0,2),(c1,2),(c19,1)] (by decide +kernel)
private def c287 := certify 2609 3 [(c0,4),(c37,1)] (by decide +kernel)
private def c288 := certify 2617 5 [(c0,3),(c1,1),(c28,1)] (by decide +kernel)
private def c289 := certify 2633 3 [(c0,3),(c3,1),(c14,1)] (by decide +kernel)
private def c290 := certify 2671 7 [(c0,1),(c1,1),(c2,1),(c23,1)] (by decide +kernel)
private def c291 := certify 2677 2 [(c0,2),(c1,1),(c47,1)] (by decide +kernel)
private def c292 := certify 2683 2 [(c0,1),(c1,2),(c34,1)] (by decide +kernel)
private def c293 := certify 2687 5 [(c0,1),(c6,1),(c21,1)] (by decide +kernel)
private def c294 := certify 2711 7 [(c0,1),(c2,1),(c57,1)] (by decide +kernel)
private def c295 := certify 2731 3 [(c0,1),(c1,1),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c296 := certify 2749 6 [(c0,2),(c1,1),(c49,1)] (by decide +kernel)
private def c297 := certify 2801 3 [(c0,4),(c2,2),(c3,1)] (by decide +kernel)
private def c298 := certify 2803 2 [(c0,1),(c1,1),(c90,1)] (by decide +kernel)
private def c299 := certify 2819 2 [(c0,1),(c202,1)] (by decide +kernel)
private def c300 := certify 2843 2 [(c0,1),(c3,2),(c9,1)] (by decide +kernel)
private def c301 := certify 2851 2 [(c0,1),(c1,1),(c2,2),(c7,1)] (by decide +kernel)
private def c302 := certify 2879 7 [(c0,1),(c207,1)] (by decide +kernel)
private def c303 := certify 2957 2 [(c0,2),(c130,1)] (by decide +kernel)
private def c304 := certify 2999 17 [(c0,1),(c215,1)] (by decide +kernel)
private def c305 := certify 3083 2 [(c0,1),(c8,1),(c18,1)] (by decide +kernel)
private def c306 := certify 3109 6 [(c0,2),(c1,1),(c3,1),(c11,1)] (by decide +kernel)
private def c307 := certify 3121 7 [(c0,4),(c1,1),(c2,1),(c5,1)] (by decide +kernel)
private def c308 := certify 3169 7 [(c0,5),(c1,2),(c4,1)] (by decide +kernel)
private def c309 := certify 3203 2 [(c0,1),(c222,1)] (by decide +kernel)
private def c310 := certify 3217 5 [(c0,4),(c1,1),(c18,1)] (by decide +kernel)
private def c311 := certify 3221 10 [(c0,2),(c2,1),(c3,1),(c8,1)] (by decide +kernel)
private def c312 := certify 3319 6 [(c0,1),(c1,1),(c3,1),(c21,1)] (by decide +kernel)
private def c313 := certify 3331 3 [(c0,1),(c1,2),(c2,1),(c11,1)] (by decide +kernel)
private def c314 := certify 3343 5 [(c0,1),(c1,1),(c101,1)] (by decide +kernel)
private def c315 := certify 3407 5 [(c0,1),(c5,1),(c31,1)] (by decide +kernel)
private def c316 := certify 3463 3 [(c0,1),(c1,1),(c105,1)] (by decide +kernel)
private def c317 := certify 3491 2 [(c0,1),(c2,1),(c69,1)] (by decide +kernel)
private def c318 := certify 3529 17 [(c0,3),(c1,2),(c3,2)] (by decide +kernel)
private def c319 := certify 3539 2 [(c0,1),(c9,1),(c17,1)] (by decide +kernel)
private def c320 := certify 3559 3 [(c0,1),(c1,1),(c107,1)] (by decide +kernel)
private def c321 := certify 3571 2 [(c0,1),(c1,1),(c2,1),(c3,1),(c6,1)] (by decide +kernel)
private def c322 := certify 3583 3 [(c0,1),(c1,2),(c45,1)] (by decide +kernel)
private def c323 := certify 3613 2 [(c0,2),(c1,1),(c3,1),(c13,1)] (by decide +kernel)
private def c324 := certify 3659 2 [(c0,1),(c10,1),(c16,1)] (by decide +kernel)
private def c325 := certify 3671 13 [(c0,1),(c2,1),(c72,1)] (by decide +kernel)
private def c326 := certify 3821 3 [(c0,2),(c2,1),(c42,1)] (by decide +kernel)
private def c327 := certify 3833 3 [(c0,3),(c91,1)] (by decide +kernel)
private def c328 := certify 3851 2 [(c0,1),(c2,2),(c3,1),(c4,1)] (by decide +kernel)
private def c329 := certify 3853 2 [(c0,2),(c1,2),(c27,1)] (by decide +kernel)
private def c330 := certify 3877 2 [(c0,2),(c1,1),(c6,1),(c7,1)] (by decide +kernel)
private def c331 := certify 3911 13 [(c0,1),(c2,1),(c6,1),(c8,1)] (by decide +kernel)
private def c332 := certify 3917 2 [(c0,2),(c4,1),(c23,1)] (by decide +kernel)
private def c333 := certify 3947 2 [(c0,1),(c243,1)] (by decide +kernel)
private def c334 := certify 4019 2 [(c0,1),(c3,2),(c12,1)] (by decide +kernel)
private def c335 := certify 4021 2 [(c0,2),(c1,1),(c2,1),(c18,1)] (by decide +kernel)
private def c336 := certify 4027 3 [(c0,1),(c1,1),(c4,1),(c17,1)] (by decide +kernel)
private def c337 := certify 4051 10 [(c0,1),(c1,4),(c2,2)] (by decide +kernel)
private def c338 := certify 4057 5 [(c0,3),(c1,1),(c5,2)] (by decide +kernel)
private def c339 := certify 4127 5 [(c0,1),(c249,1)] (by decide +kernel)
private def c340 := certify 4159 3 [(c0,1),(c1,3),(c3,1),(c4,1)] (by decide +kernel)
private def c341 := certify 4177 5 [(c0,4),(c1,2),(c9,1)] (by decide +kernel)
private def c342 := certify 4217 3 [(c0,3),(c6,1),(c10,1)] (by decide +kernel)
private def c343 := certify 4219 2 [(c0,1),(c1,1),(c7,1),(c11,1)] (by decide +kernel)
private def c344 := certify 4241 3 [(c0,4),(c2,1),(c15,1)] (by decide +kernel)
private def c345 := certify 4271 7 [(c0,1),(c2,1),(c3,1),(c17,1)] (by decide +kernel)
private def c346 := certify 4273 5 [(c0,4),(c1,1),(c23,1)] (by decide +kernel)
private def c347 := certify 4297 5 [(c0,3),(c1,1),(c40,1)] (by decide +kernel)
private def c348 := certify 4327 3 [(c0,1),(c1,1),(c3,1),(c26,1)] (by decide +kernel)
private def c349 := certify 4357 2 [(c0,2),(c1,2),(c4,2)] (by decide +kernel)
private def c350 := certify 4423 3 [(c0,1),(c1,1),(c4,1),(c18,1)] (by decide +kernel)
private def c351 := certify 4447 3 [(c0,1),(c1,2),(c5,1),(c7,1)] (by decide +kernel)
private def c352 := certify 4513 7 [(c0,5),(c1,1),(c14,1)] (by decide +kernel)
private def c353 := certify 4523 5 [(c0,1),(c3,1),(c6,1),(c7,1)] (by decide +kernel)
private def c354 := certify 4547 2 [(c0,1),(c270,1)] (by decide +kernel)
private def c355 := certify 4561 11 [(c0,4),(c1,1),(c2,1),(c7,1)] (by decide +kernel)
private def c356 := certify 4637 2 [(c0,2),(c7,1),(c17,1)] (by decide +kernel)
private def c357 := certify 4639 3 [(c0,1),(c1,1),(c136,1)] (by decide +kernel)
private def c358 := certify 4657 15 [(c0,4),(c1,1),(c24,1)] (by decide +kernel)
private def c359 := certify 4663 3 [(c0,1),(c1,2),(c3,1),(c11,1)] (by decide +kernel)
private def c360 := certify 4733 5 [(c0,2),(c3,1),(c5,2)] (by decide +kernel)
private def c361 := certify 4787 2 [(c0,1),(c276,1)] (by decide +kernel)
private def c362 := certify 4919 13 [(c0,1),(c279,1)] (by decide +kernel)
private def c363 := certify 4943 7 [(c0,1),(c3,1),(c70,1)] (by decide +kernel)
private def c364 := certify 4987 2 [(c0,1),(c1,2),(c58,1)] (by decide +kernel)
private def c365 := certify 5003 2 [(c0,1),(c12,1),(c17,1)] (by decide +kernel)
private def c366 := certify 5077 2 [(c0,2),(c1,3),(c14,1)] (by decide +kernel)
private def c367 := certify 5107 2 [(c0,1),(c1,1),(c8,1),(c11,1)] (by decide +kernel)
private def c368 := certify 5113 19 [(c0,3),(c1,2),(c19,1)] (by decide +kernel)
private def c369 := certify 5167 6 [(c0,1),(c1,2),(c3,1),(c12,1)] (by decide +kernel)
private def c370 := certify 5209 17 [(c0,3),(c1,1),(c3,1),(c10,1)] (by decide +kernel)
private def c371 := certify 5233 10 [(c0,4),(c1,1),(c28,1)] (by decide +kernel)
private def c372 := certify 5279 7 [(c0,1),(c3,1),(c5,1),(c9,1)] (by decide +kernel)
private def c373 := certify 5281 7 [(c0,5),(c1,1),(c2,1),(c4,1)] (by decide +kernel)
private def c374 := certify 5347 3 [(c0,1),(c1,5),(c4,1)] (by decide +kernel)
private def c375 := certify 5419 3 [(c0,1),(c1,2),(c3,1),(c13,1)] (by decide +kernel)
private def c376 := certify 5431 3 [(c0,1),(c1,1),(c2,1),(c41,1)] (by decide +kernel)
private def c377 := certify 5449 7 [(c0,3),(c1,1),(c48,1)] (by decide +kernel)
private def c378 := certify 5501 2 [(c0,2),(c2,3),(c4,1)] (by decide +kernel)
private def c379 := certify 5581 6 [(c0,2),(c1,2),(c2,1),(c10,1)] (by decide +kernel)
private def c380 := certify 5639 7 [(c0,1),(c299,1)] (by decide +kernel)
private def c381 := certify 5653 5 [(c0,2),(c1,2),(c36,1)] (by decide +kernel)
private def c382 := certify 5717 2 [(c0,2),(c205,1)] (by decide +kernel)
private def c383 := certify 5783 7 [(c0,1),(c3,2),(c16,1)] (by decide +kernel)
private def c384 := certify 5801 3 [(c0,3),(c2,2),(c9,1)] (by decide +kernel)
private def c385 := certify 5869 2 [(c0,2),(c1,2),(c37,1)] (by decide +kernel)
private def c386 := certify 5897 3 [(c0,3),(c4,1),(c18,1)] (by decide +kernel)
private def c387 := certify 5903 5 [(c0,1),(c5,1),(c48,1)] (by decide +kernel)
private def c388 := certify 5953 7 [(c0,6),(c1,1),(c10,1)] (by decide +kernel)
private def c389 := certify 5987 2 [(c0,1),(c12,1),(c20,1)] (by decide +kernel)
private def c390 := certify 6043 5 [(c0,1),(c1,1),(c7,1),(c15,1)] (by decide +kernel)
private def c391 := certify 6113 3 [(c0,5),(c42,1)] (by decide +kernel)
private def c392 := certify 6143 5 [(c0,1),(c11,1),(c22,1)] (by decide +kernel)
private def c393 := certify 6221 3 [(c0,2),(c2,1),(c63,1)] (by decide +kernel)
private def c394 := certify 6229 2 [(c0,2),(c1,2),(c39,1)] (by decide +kernel)
private def c395 := certify 6247 5 [(c0,1),(c1,2),(c68,1)] (by decide +kernel)
private def c396 := certify 6263 5 [(c0,1),(c10,1),(c25,1)] (by decide +kernel)
private def c397 := certify 6271 11 [(c0,1),(c1,1),(c2,1),(c4,1),(c7,1)] (by decide +kernel)
private def c398 := certify 6361 19 [(c0,3),(c1,1),(c2,1),(c15,1)] (by decide +kernel)
private def c399 := certify 6451 3 [(c0,1),(c1,1),(c2,2),(c13,1)] (by decide +kernel)
private def c400 := certify 6481 7 [(c0,4),(c1,4),(c2,1)] (by decide +kernel)
private def c401 := certify 6551 17 [(c0,1),(c2,2),(c31,1)] (by decide +kernel)
private def c402 := certify 6553 10 [(c0,3),(c1,2),(c3,1),(c5,1)] (by decide +kernel)
private def c403 := certify 6691 2 [(c0,1),(c1,1),(c2,1),(c47,1)] (by decide +kernel)
private def c404 := certify 6829 2 [(c0,2),(c1,1),(c103,1)] (by decide +kernel)
private def c405 := certify 6869 2 [(c0,2),(c6,1),(c25,1)] (by decide +kernel)
private def c406 := certify 6907 2 [(c0,1),(c1,1),(c175,1)] (by decide +kernel)
private def c407 := certify 6911 7 [(c0,1),(c2,1),(c124,1)] (by decide +kernel)
private def c408 := certify 6947 2 [(c0,1),(c8,1),(c35,1)] (by decide +kernel)
private def c409 := certify 6959 7 [(c0,1),(c3,2),(c19,1)] (by decide +kernel)
private def c410 := certify 6967 5 [(c0,1),(c1,4),(c13,1)] (by decide +kernel)
private def c411 := certify 7019 2 [(c0,1),(c4,2),(c9,1)] (by decide +kernel)
private def c412 := certify 7109 2 [(c0,2),(c232,1)] (by decide +kernel)
private def c413 := certify 7127 5 [(c0,1),(c3,1),(c96,1)] (by decide +kernel)
private def c414 := certify 7151 7 [(c0,1),(c2,2),(c4,1),(c5,1)] (by decide +kernel)
private def c415 := certify 7193 3 [(c0,3),(c9,1),(c10,1)] (by decide +kernel)
private def c416 := certify 7219 2 [(c0,1),(c1,2),(c78,1)] (by decide +kernel)
private def c417 := certify 7321 7 [(c0,3),(c1,1),(c2,1),(c17,1)] (by decide +kernel)
private def c418 := certify 7331 2 [(c0,1),(c2,1),(c129,1)] (by decide +kernel)
private def c419 := certify 7333 6 [(c0,2),(c1,1),(c5,1),(c14,1)] (by decide +kernel)
private def c420 := certify 7349 2 [(c0,2),(c4,1),(c38,1)] (by decide +kernel)
private def c421 := certify 7393 5 [(c0,5),(c1,1),(c3,1),(c4,1)] (by decide +kernel)
private def c422 := certify 7451 2 [(c0,1),(c2,2),(c34,1)] (by decide +kernel)
private def c423 := certify 7487 5 [(c0,1),(c7,1),(c44,1)] (by decide +kernel)
private def c424 := certify 7589 2 [(c0,2),(c3,1),(c57,1)] (by decide +kernel)
private def c425 := certify 7621 2 [(c0,2),(c1,1),(c2,1),(c30,1)] (by decide +kernel)
private def c426 := certify 7643 2 [(c0,1),(c326,1)] (by decide +kernel)
private def c427 := certify 7649 3 [(c0,5),(c51,1)] (by decide +kernel)
private def c428 := certify 7687 6 [(c0,1),(c1,2),(c3,1),(c17,1)] (by decide +kernel)
private def c429 := certify 7691 2 [(c0,1),(c2,1),(c135,1)] (by decide +kernel)
private def c430 := certify 7699 3 [(c0,1),(c1,1),(c191,1)] (by decide +kernel)
private def c431 := certify 7703 5 [(c0,1),(c328,1)] (by decide +kernel)
private def c432 := certify 7793 3 [(c0,4),(c92,1)] (by decide +kernel)
private def c433 := certify 7823 5 [(c0,1),(c331,1)] (by decide +kernel)
private def c434 := certify 8011 14 [(c0,1),(c1,2),(c2,1),(c23,1)] (by decide +kernel)
private def c435 := certify 8069 2 [(c0,2),(c247,1)] (by decide +kernel)
private def c436 := certify 8191 17 [(c0,1),(c1,2),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c437 := certify 8209 7 [(c0,4),(c1,3),(c7,1)] (by decide +kernel)
private def c438 := certify 8221 2 [(c0,2),(c1,1),(c2,1),(c32,1)] (by decide +kernel)
private def c439 := certify 8233 10 [(c0,3),(c1,1),(c3,3)] (by decide +kernel)
private def c440 := certify 8269 2 [(c0,2),(c1,1),(c5,1),(c15,1)] (by decide +kernel)
private def c441 := certify 8501 7 [(c0,2),(c2,3),(c6,1)] (by decide +kernel)
private def c442 := certify 8539 2 [(c0,1),(c1,1),(c203,1)] (by decide +kernel)
private def c443 := certify 8581 6 [(c0,2),(c1,1),(c2,1),(c4,1),(c5,1)] (by decide +kernel)
private def c444 := certify 8597 2 [(c0,2),(c3,1),(c62,1)] (by decide +kernel)
private def c445 := certify 8641 17 [(c0,6),(c1,3),(c2,1)] (by decide +kernel)
private def c446 := certify 8647 3 [(c0,1),(c1,1),(c4,1),(c31,1)] (by decide +kernel)
private def c447 := certify 8663 5 [(c0,1),(c17,1),(c19,1)] (by decide +kernel)
private def c448 := certify 8681 15 [(c0,3),(c2,1),(c3,1),(c10,1)] (by decide +kernel)
private def c449 := certify 8713 5 [(c0,3),(c1,2),(c4,2)] (by decide +kernel)
private def c450 := certify 8737 5 [(c0,5),(c1,1),(c3,1),(c5,1)] (by decide +kernel)
private def c451 := certify 8951 13 [(c0,1),(c2,2),(c40,1)] (by decide +kernel)
private def c452 := certify 8971 2 [(c0,1),(c1,1),(c2,1),(c5,1),(c8,1)] (by decide +kernel)
private def c453 := certify 9011 2 [(c0,1),(c2,1),(c6,1),(c15,1)] (by decide +kernel)
private def c454 := certify 9029 2 [(c0,2),(c11,1),(c17,1)] (by decide +kernel)
private def c455 := certify 9041 3 [(c0,4),(c2,1),(c29,1)] (by decide +kernel)
private def c456 := certify 9137 3 [(c0,4),(c104,1)] (by decide +kernel)
private def c457 := certify 9277 5 [(c0,2),(c1,1),(c136,1)] (by decide +kernel)
private def c458 := certify 9403 3 [(c0,1),(c1,1),(c219,1)] (by decide +kernel)
private def c459 := certify 9473 3 [(c0,8),(c11,1)] (by decide +kernel)
private def c460 := certify 9601 13 [(c0,7),(c1,1),(c2,2)] (by decide +kernel)
private def c461 := certify 9613 2 [(c0,2),(c1,3),(c23,1)] (by decide +kernel)
private def c462 := certify 9781 6 [(c0,2),(c1,1),(c2,1),(c37,1)] (by decide +kernel)
private def c463 := certify 9839 7 [(c0,1),(c362,1)] (by decide +kernel)
private def c464 := certify 9887 5 [(c0,1),(c363,1)] (by decide +kernel)
private def c465 := certify 9931 10 [(c0,1),(c1,1),(c2,1),(c66,1)] (by decide +kernel)
private def c466 := certify 9967 3 [(c0,1),(c1,1),(c4,1),(c35,1)] (by decide +kernel)
private def c467 := certify 10007 5 [(c0,1),(c365,1)] (by decide +kernel)
private def c468 := certify 10037 2 [(c0,2),(c5,1),(c43,1)] (by decide +kernel)
private def c469 := certify 10039 3 [(c0,1),(c1,1),(c3,1),(c51,1)] (by decide +kernel)
private def c470 := certify 10099 2 [(c0,1),(c1,3),(c4,1),(c6,1)] (by decide +kernel)
private def c471 := certify 10159 3 [(c0,1),(c1,1),(c228,1)] (by decide +kernel)
private def c472 := certify 10303 3 [(c0,1),(c1,1),(c6,1),(c25,1)] (by decide +kernel)
private def c473 := certify 10321 7 [(c0,4),(c1,1),(c2,1),(c13,1)] (by decide +kernel)
private def c474 := certify 10333 5 [(c0,2),(c1,2),(c3,1),(c12,1)] (by decide +kernel)
private def c475 := certify 10429 7 [(c0,2),(c1,1),(c4,1),(c21,1)] (by decide +kernel)
private def c476 := certify 10433 3 [(c0,6),(c37,1)] (by decide +kernel)
private def c477 := certify 10513 7 [(c0,4),(c1,2),(c20,1)] (by decide +kernel)
private def c478 := certify 10559 23 [(c0,1),(c372,1)] (by decide +kernel)
private def c479 := certify 10597 5 [(c0,2),(c1,1),(c148,1)] (by decide +kernel)
private def c480 := certify 10631 11 [(c0,1),(c2,1),(c165,1)] (by decide +kernel)
private def c481 := certify 10639 6 [(c0,1),(c1,3),(c44,1)] (by decide +kernel)
private def c482 := certify 10733 2 [(c0,2),(c292,1)] (by decide +kernel)
private def c483 := certify 10847 5 [(c0,1),(c4,1),(c6,1),(c9,1)] (by decide +kernel)
private def c484 := certify 10937 3 [(c0,3),(c199,1)] (by decide +kernel)
private def c485 := certify 11003 2 [(c0,1),(c378,1)] (by decide +kernel)
private def c486 := certify 11093 2 [(c0,2),(c14,1),(c16,1)] (by decide +kernel)
private def c487 := certify 11177 3 [(c0,3),(c4,1),(c30,1)] (by decide +kernel)
private def c488 := certify 11311 3 [(c0,1),(c1,1),(c2,1),(c5,1),(c9,1)] (by decide +kernel)
private def c489 := certify 11321 3 [(c0,3),(c2,1),(c60,1)] (by decide +kernel)
private def c490 := certify 11447 5 [(c0,1),(c16,1),(c24,1)] (by decide +kernel)
private def c491 := certify 11471 11 [(c0,1),(c2,1),(c10,1),(c11,1)] (by decide +kernel)
private def c492 := certify 11489 3 [(c0,5),(c71,1)] (by decide +kernel)
private def c493 := certify 11593 5 [(c0,3),(c1,2),(c3,1),(c8,1)] (by decide +kernel)
private def c494 := certify 11719 6 [(c0,1),(c1,3),(c3,1),(c10,1)] (by decide +kernel)
private def c495 := certify 11807 5 [(c0,1),(c387,1)] (by decide +kernel)
private def c496 := certify 11863 3 [(c0,1),(c1,2),(c119,1)] (by decide +kernel)
private def c497 := certify 11939 2 [(c0,1),(c14,1),(c30,1)] (by decide +kernel)
private def c498 := certify 11953 5 [(c0,4),(c1,2),(c22,1)] (by decide +kernel)
private def c499 := certify 12119 7 [(c0,1),(c20,1),(c22,1)] (by decide +kernel)
private def c500 := certify 12289 11 [(c0,12),(c1,1)] (by decide +kernel)
private def c501 := certify 12329 3 [(c0,3),(c8,1),(c18,1)] (by decide +kernel)
private def c502 := certify 12457 10 [(c0,3),(c1,2),(c39,1)] (by decide +kernel)
private def c503 := certify 12583 5 [(c0,1),(c1,3),(c50,1)] (by decide +kernel)
private def c504 := certify 12823 3 [(c0,1),(c1,1),(c257,1)] (by decide +kernel)
private def c505 := certify 12923 2 [(c0,1),(c3,1),(c5,1),(c19,1)] (by decide +kernel)
private def c506 := certify 13003 5 [(c0,1),(c1,1),(c4,1),(c44,1)] (by decide +kernel)
private def c507 := certify 13267 3 [(c0,1),(c1,2),(c4,1),(c18,1)] (by decide +kernel)
private def c508 := certify 13339 2 [(c0,1),(c1,3),(c5,1),(c7,1)] (by decide +kernel)
private def c509 := certify 13367 5 [(c0,1),(c12,1),(c37,1)] (by decide +kernel)
private def c510 := certify 13417 5 [(c0,3),(c1,1),(c5,1),(c13,1)] (by decide +kernel)
private def c511 := certify 13421 10 [(c0,2),(c2,1),(c4,1),(c17,1)] (by decide +kernel)
private def c512 := certify 13627 2 [(c0,1),(c1,2),(c133,1)] (by decide +kernel)
private def c513 := certify 13963 3 [(c0,1),(c1,1),(c5,1),(c40,1)] (by decide +kernel)
private def c514 := certify 13999 3 [(c0,1),(c1,1),(c273,1)] (by decide +kernel)
private def c515 := certify 14009 3 [(c0,3),(c6,1),(c26,1)] (by decide +kernel)
private def c516 := certify 14029 6 [(c0,2),(c1,1),(c3,1),(c38,1)] (by decide +kernel)
private def c517 := certify 14081 3 [(c0,8),(c2,1),(c4,1)] (by decide +kernel)
private def c518 := certify 14177 3 [(c0,5),(c85,1)] (by decide +kernel)
private def c519 := certify 14197 11 [(c0,2),(c1,1),(c3,1),(c5,2)] (by decide +kernel)
private def c520 := certify 14281 19 [(c0,3),(c1,1),(c2,1),(c3,1),(c6,1)] (by decide +kernel)
private def c521 := certify 14303 5 [(c0,1),(c414,1)] (by decide +kernel)
private def c522 := certify 14341 2 [(c0,2),(c1,1),(c2,1),(c51,1)] (by decide +kernel)
private def c523 := certify 14401 11 [(c0,6),(c1,2),(c2,2)] (by decide +kernel)
private def c524 := certify 14561 6 [(c0,5),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c525 := certify 14621 2 [(c0,2),(c2,1),(c6,1),(c13,1)] (by decide +kernel)
private def c526 := certify 14713 5 [(c0,3),(c1,1),(c111,1)] (by decide +kernel)
private def c527 := certify 14891 2 [(c0,1),(c2,1),(c213,1)] (by decide +kernel)
private def c528 := certify 14951 19 [(c0,1),(c2,2),(c5,1),(c8,1)] (by decide +kernel)
private def c529 := certify 15053 2 [(c0,2),(c15,1),(c19,1)] (by decide +kernel)
private def c530 := certify 15161 3 [(c0,3),(c2,1),(c74,1)] (by decide +kernel)
private def c531 := certify 15217 10 [(c0,4),(c1,1),(c65,1)] (by decide +kernel)
private def c532 := certify 15241 11 [(c0,3),(c1,1),(c2,1),(c30,1)] (by decide +kernel)
private def c533 := certify 15287 5 [(c0,1),(c426,1)] (by decide +kernel)
private def c534 := certify 15391 12 [(c0,1),(c1,4),(c2,1),(c7,1)] (by decide +kernel)
private def c535 := certify 15607 3 [(c0,1),(c1,3),(c6,2)] (by decide +kernel)
private def c536 := certify 15797 2 [(c0,2),(c4,1),(c71,1)] (by decide +kernel)
private def c537 := certify 15823 3 [(c0,1),(c1,3),(c61,1)] (by decide +kernel)
private def c538 := certify 15913 5 [(c0,3),(c1,2),(c5,1),(c6,1)] (by decide +kernel)
private def c539 := certify 15923 2 [(c0,1),(c7,1),(c80,1)] (by decide +kernel)
private def c540 := certify 16189 2 [(c0,2),(c1,1),(c7,1),(c19,1)] (by decide +kernel)
private def c541 := certify 16381 2 [(c0,2),(c1,2),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c542 := certify 16493 2 [(c0,2),(c3,1),(c7,1),(c10,1)] (by decide +kernel)
private def c543 := certify 16573 2 [(c0,2),(c1,1),(c200,1)] (by decide +kernel)
private def c544 := certify 16619 2 [(c0,1),(c3,1),(c179,1)] (by decide +kernel)
private def c545 := certify 16651 2 [(c0,1),(c1,2),(c2,2),(c11,1)] (by decide +kernel)
private def c546 := certify 16693 2 [(c0,2),(c1,1),(c5,1),(c27,1)] (by decide +kernel)
private def c547 := certify 17093 2 [(c0,2),(c346,1)] (by decide +kernel)
private def c548 := certify 17293 7 [(c0,2),(c1,1),(c4,1),(c31,1)] (by decide +kernel)
private def c549 := certify 17327 5 [(c0,1),(c447,1)] (by decide +kernel)
private def c550 := certify 17351 11 [(c0,1),(c2,2),(c68,1)] (by decide +kernel)
private def c551 := certify 17449 14 [(c0,3),(c1,1),(c128,1)] (by decide +kernel)
private def c552 := certify 17509 2 [(c0,2),(c1,1),(c209,1)] (by decide +kernel)
private def c553 := certify 17551 3 [(c0,1),(c1,3),(c2,2),(c5,1)] (by decide +kernel)
private def c554 := certify 17573 2 [(c0,2),(c8,1),(c42,1)] (by decide +kernel)
private def c555 := certify 17683 5 [(c0,1),(c1,1),(c3,1),(c81,1)] (by decide +kernel)
private def c556 := certify 17707 3 [(c0,1),(c1,1),(c5,1),(c48,1)] (by decide +kernel)
private def c557 := certify 18041 3 [(c0,3),(c2,1),(c4,1),(c12,1)] (by decide +kernel)
private def c558 := certify 18199 11 [(c0,1),(c1,3),(c67,1)] (by decide +kernel)
private def c559 := certify 18401 3 [(c0,5),(c2,2),(c8,1)] (by decide +kernel)
private def c560 := certify 18427 2 [(c0,1),(c1,1),(c11,1),(c22,1)] (by decide +kernel)
private def c561 := certify 19141 2 [(c0,2),(c1,1),(c2,1),(c4,1),(c9,1)] (by decide +kernel)
private def c562 := certify 19219 2 [(c0,1),(c1,1),(c309,1)] (by decide +kernel)
private def c563 := certify 19469 2 [(c0,2),(c10,1),(c36,1)] (by decide +kernel)
private def c564 := certify 19501 2 [(c0,2),(c1,1),(c2,3),(c5,1)] (by decide +kernel)
private def c565 := certify 19531 13 [(c0,1),(c1,2),(c2,1),(c3,1),(c10,1)] (by decide +kernel)
private def c566 := certify 20441 3 [(c0,3),(c2,1),(c3,1),(c20,1)] (by decide +kernel)
private def c567 := certify 20857 10 [(c0,3),(c1,1),(c4,1),(c21,1)] (by decide +kernel)
private def c568 := certify 20887 3 [(c0,1),(c1,1),(c16,2)] (by decide +kernel)
private def c569 := certify 20897 3 [(c0,5),(c118,1)] (by decide +kernel)
private def c570 := certify 20899 2 [(c0,1),(c1,5),(c13,1)] (by decide +kernel)
private def c571 := certify 21149 3 [(c0,2),(c6,1),(c63,1)] (by decide +kernel)
private def c572 := certify 21221 2 [(c0,2),(c2,1),(c164,1)] (by decide +kernel)
private def c573 := certify 21391 6 [(c0,1),(c1,1),(c2,1),(c8,1),(c10,1)] (by decide +kernel)
private def c574 := certify 21467 2 [(c0,1),(c482,1)] (by decide +kernel)
private def c575 := certify 21491 2 [(c0,1),(c2,1),(c3,1),(c62,1)] (by decide +kernel)
private def c576 := certify 21803 2 [(c0,1),(c4,1),(c157,1)] (by decide +kernel)
private def c577 := certify 21841 11 [(c0,4),(c1,1),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c578 := certify 21997 7 [(c0,2),(c1,2),(c5,1),(c14,1)] (by decide +kernel)
private def c579 := certify 22111 6 [(c0,1),(c1,1),(c2,1),(c4,1),(c18,1)] (by decide +kernel)
private def c580 := certify 22123 2 [(c0,1),(c1,2),(c184,1)] (by decide +kernel)
private def c581 := certify 22129 19 [(c0,4),(c1,1),(c88,1)] (by decide +kernel)
private def c582 := certify 22247 5 [(c0,1),(c3,2),(c48,1)] (by decide +kernel)
private def c583 := certify 22901 2 [(c0,2),(c2,2),(c49,1)] (by decide +kernel)
private def c584 := certify 23017 5 [(c0,3),(c1,1),(c3,1),(c32,1)] (by decide +kernel)
private def c585 := certify 23059 3 [(c0,1),(c1,3),(c3,1),(c17,1)] (by decide +kernel)
private def c586 := certify 23311 3 [(c0,1),(c1,2),(c2,1),(c3,1),(c11,1)] (by decide +kernel)
private def c587 := certify 23599 3 [(c0,1),(c1,3),(c7,1),(c8,1)] (by decide +kernel)
private def c588 := certify 23761 7 [(c0,4),(c1,3),(c2,1),(c4,1)] (by decide +kernel)
private def c589 := certify 24001 14 [(c0,6),(c1,1),(c2,3)] (by decide +kernel)
private def c590 := certify 24071 11 [(c0,1),(c2,1),(c9,1),(c22,1)] (by decide +kernel)
private def c591 := certify 24239 13 [(c0,1),(c499,1)] (by decide +kernel)
private def c592 := certify 24571 7 [(c0,1),(c1,3),(c2,1),(c3,1),(c5,1)] (by decide +kernel)
private def c593 := certify 25579 2 [(c0,1),(c1,2),(c3,2),(c9,1)] (by decide +kernel)
private def c594 := certify 25747 2 [(c0,1),(c1,1),(c3,1),(c111,1)] (by decide +kernel)
private def c595 := certify 26417 3 [(c0,4),(c5,1),(c30,1)] (by decide +kernel)
private def c596 := certify 26839 3 [(c0,1),(c1,3),(c3,1),(c19,1)] (by decide +kernel)
private def c597 := certify 27067 2 [(c0,1),(c1,1),(c5,1),(c68,1)] (by decide +kernel)
private def c598 := certify 28057 5 [(c0,3),(c1,1),(c3,1),(c38,1)] (by decide +kernel)
private def c599 := certify 28393 15 [(c0,3),(c1,1),(c3,1),(c5,2)] (by decide +kernel)
private def c600 := certify 28477 2 [(c0,2),(c1,2),(c3,1),(c29,1)] (by decide +kernel)
private def c601 := certify 28729 22 [(c0,3),(c1,3),(c3,1),(c7,1)] (by decide +kernel)
private def c602 := certify 29191 7 [(c0,1),(c1,1),(c2,1),(c3,1),(c33,1)] (by decide +kernel)
private def c603 := certify 29527 3 [(c0,1),(c1,1),(c3,1),(c7,1),(c11,1)] (by decide +kernel)
private def c604 := certify 29573 2 [(c0,2),(c421,1)] (by decide +kernel)
private def c605 := certify 29581 10 [(c0,2),(c1,1),(c2,1),(c6,1),(c9,1)] (by decide +kernel)
private def c606 := certify 29789 2 [(c0,2),(c4,1),(c122,1)] (by decide +kernel)
private def c607 := certify 29989 2 [(c0,2),(c1,2),(c3,2),(c6,1)] (by decide +kernel)
private def c608 := certify 30211 2 [(c0,1),(c1,1),(c2,1),(c7,1),(c15,1)] (by decide +kernel)
private def c609 := certify 30781 2 [(c0,2),(c1,4),(c2,1),(c7,1)] (by decide +kernel)
private def c610 := certify 30941 2 [(c0,2),(c2,1),(c3,1),(c5,1),(c6,1)] (by decide +kernel)
private def c611 := certify 31051 11 [(c0,1),(c1,3),(c2,2),(c8,1)] (by decide +kernel)
private def c612 := certify 31489 7 [(c0,8),(c1,1),(c12,1)] (by decide +kernel)
private def c613 := certify 31723 3 [(c0,1),(c1,1),(c6,1),(c63,1)] (by decide +kernel)
private def c614 := certify 31847 5 [(c0,1),(c539,1)] (by decide +kernel)
private def c615 := certify 32377 5 [(c0,3),(c1,1),(c7,1),(c19,1)] (by decide +kernel)
private def c616 := certify 33617 3 [(c0,4),(c4,1),(c42,1)] (by decide +kernel)
private def c617 := certify 34261 2 [(c0,2),(c1,1),(c2,1),(c104,1)] (by decide +kernel)
private def c618 := certify 34511 7 [(c0,1),(c2,1),(c3,1),(c6,1),(c9,1)] (by decide +kernel)
private def c619 := certify 34949 2 [(c0,2),(c450,1)] (by decide +kernel)
private def c620 := certify 35081 3 [(c0,3),(c2,1),(c146,1)] (by decide +kernel)
private def c621 := certify 35317 5 [(c0,2),(c1,4),(c28,1)] (by decide +kernel)
private def c622 := certify 35591 17 [(c0,1),(c2,1),(c320,1)] (by decide +kernel)
private def c623 := certify 36389 3 [(c0,2),(c4,1),(c141,1)] (by decide +kernel)
private def c624 := certify 36457 5 [(c0,3),(c1,1),(c3,2),(c10,1)] (by decide +kernel)
private def c625 := certify 36809 3 [(c0,3),(c13,1),(c27,1)] (by decide +kernel)
private def c626 := certify 36821 2 [(c0,2),(c2,1),(c3,1),(c55,1)] (by decide +kernel)
private def c627 := certify 36871 15 [(c0,1),(c1,1),(c2,1),(c184,1)] (by decide +kernel)
private def c628 := certify 37537 13 [(c0,5),(c1,1),(c6,1),(c8,1)] (by decide +kernel)
private def c629 := certify 37967 5 [(c0,1),(c12,1),(c89,1)] (by decide +kernel)
private def c630 := certify 39233 3 [(c0,6),(c111,1)] (by decide +kernel)
private def c631 := certify 40519 6 [(c0,1),(c1,2),(c267,1)] (by decide +kernel)
private def c632 := certify 41051 2 [(c0,1),(c2,2),(c139,1)] (by decide +kernel)
private def c633 := certify 41333 2 [(c0,2),(c474,1)] (by decide +kernel)
private def c634 := certify 41399 7 [(c0,1),(c3,1),(c303,1)] (by decide +kernel)
private def c635 := certify 41669 2 [(c0,2),(c4,1),(c152,1)] (by decide +kernel)
private def c636 := certify 41761 19 [(c0,5),(c1,2),(c2,1),(c9,1)] (by decide +kernel)
private def c637 := certify 43499 2 [(c0,1),(c3,1),(c5,1),(c51,1)] (by decide +kernel)
private def c638 := certify 43607 5 [(c0,1),(c576,1)] (by decide +kernel)
private def c639 := certify 43691 6 [(c0,1),(c2,1),(c6,1),(c54,1)] (by decide +kernel)
private def c640 := certify 43987 2 [(c0,1),(c1,1),(c418,1)] (by decide +kernel)
private def c641 := certify 44171 2 [(c0,1),(c2,1),(c3,1),(c114,1)] (by decide +kernel)
private def c642 := certify 44257 5 [(c0,5),(c1,1),(c88,1)] (by decide +kernel)
private def c643 := certify 44371 2 [(c0,1),(c1,2),(c2,1),(c6,1),(c9,1)] (by decide +kernel)
private def c644 := certify 45319 3 [(c0,1),(c1,1),(c3,1),(c5,1),(c22,1)] (by decide +kernel)
private def c645 := certify 47543 5 [(c0,1),(c4,1),(c259,1)] (by decide +kernel)
private def c646 := certify 48479 7 [(c0,1),(c591,1)] (by decide +kernel)
private def c647 := certify 48541 2 [(c0,2),(c1,1),(c2,1),(c138,1)] (by decide +kernel)
private def c648 := certify 48847 3 [(c0,1),(c1,1),(c3,1),(c177,1)] (by decide +kernel)
private def c649 := certify 49477 11 [(c0,2),(c1,1),(c3,1),(c7,1),(c10,1)] (by decide +kernel)
private def c650 := certify 49481 3 [(c0,3),(c2,1),(c186,1)] (by decide +kernel)
private def c651 := certify 49547 2 [(c0,1),(c3,1),(c319,1)] (by decide +kernel)
private def c652 := certify 49613 2 [(c0,2),(c21,1),(c36,1)] (by decide +kernel)
private def c653 := certify 49939 7 [(c0,1),(c1,1),(c3,1),(c9,1),(c12,1)] (by decide +kernel)
private def c654 := certify 51157 5 [(c0,2),(c1,2),(c3,2),(c9,1)] (by decide +kernel)
private def c655 := certify 51853 11 [(c0,2),(c1,1),(c9,1),(c34,1)] (by decide +kernel)
private def c656 := certify 51871 7 [(c0,1),(c1,1),(c2,1),(c3,1),(c5,1),(c7,1)] (by decide +kernel)
private def c657 := certify 54133 5 [(c0,2),(c1,1),(c5,1),(c68,1)] (by decide +kernel)
private def c658 := certify 55897 5 [(c0,3),(c1,1),(c6,1),(c32,1)] (by decide +kernel)
private def c659 := certify 56377 5 [(c0,3),(c1,5),(c9,1)] (by decide +kernel)
private def c660 := certify 57679 3 [(c0,1),(c1,1),(c461,1)] (by decide +kernel)
private def c661 := certify 57829 10 [(c0,2),(c1,1),(c17,1),(c21,1)] (by decide +kernel)
private def c662 := certify 59957 2 [(c0,2),(c5,1),(c176,1)] (by decide +kernel)
private def c663 := certify 60041 3 [(c0,3),(c2,1),(c7,1),(c21,1)] (by decide +kernel)
private def c664 := certify 60661 2 [(c0,2),(c1,2),(c2,1),(c67,1)] (by decide +kernel)
private def c665 := certify 60889 21 [(c0,3),(c1,1),(c13,1),(c16,1)] (by decide +kernel)
private def c666 := certify 61561 7 [(c0,3),(c1,4),(c2,1),(c7,1)] (by decide +kernel)
private def c667 := certify 62869 2 [(c0,2),(c1,1),(c5,2),(c10,1)] (by decide +kernel)
private def c668 := certify 63313 5 [(c0,4),(c1,1),(c196,1)] (by decide +kernel)
private def c669 := certify 65537 3 [(c0,16)] (by decide +kernel)
private def c670 := certify 66463 10 [(c0,1),(c1,1),(c4,1),(c7,1),(c15,1)] (by decide +kernel)
private def c671 := certify 66739 2 [(c0,1),(c1,1),(c3,2),(c48,1)] (by decide +kernel)
private def c672 := certify 67057 5 [(c0,4),(c1,1),(c4,1),(c30,1)] (by decide +kernel)
private def c673 := certify 67927 3 [(c0,1),(c1,1),(c489,1)] (by decide +kernel)
private def c674 := certify 68041 22 [(c0,3),(c1,5),(c2,1),(c3,1)] (by decide +kernel)
private def c675 := certify 68473 10 [(c0,3),(c1,3),(c65,1)] (by decide +kernel)
private def c676 := certify 69191 11 [(c0,1),(c2,1),(c4,1),(c6,1),(c11,1)] (by decide +kernel)
private def c677 := certify 69431 13 [(c0,1),(c2,1),(c15,1),(c31,1)] (by decide +kernel)
private def c678 := certify 70841 3 [(c0,3),(c2,1),(c3,1),(c4,1),(c8,1)] (by decide +kernel)
private def c679 := certify 70849 17 [(c0,6),(c1,3),(c12,1)] (by decide +kernel)
private def c680 := certify 71429 2 [(c0,2),(c3,1),(c285,1)] (by decide +kernel)
private def c681 := certify 72089 3 [(c0,3),(c453,1)] (by decide +kernel)
private def c682 := certify 73471 3 [(c0,1),(c1,1),(c2,1),(c10,1),(c21,1)] (by decide +kernel)
private def c683 := certify 75979 2 [(c0,1),(c1,4),(c3,1),(c18,1)] (by decide +kernel)
private def c684 := certify 77563 2 [(c0,1),(c1,2),(c10,1),(c33,1)] (by decide +kernel)
private def c685 := certify 78233 3 [(c0,3),(c3,1),(c4,1),(c30,1)] (by decide +kernel)
private def c686 := certify 81197 2 [(c0,2),(c15,1),(c75,1)] (by decide +kernel)
private def c687 := certify 82567 3 [(c0,1),(c1,3),(c4,1),(c33,1)] (by decide +kernel)
private def c688 := certify 82657 10 [(c0,5),(c1,2),(c3,1),(c12,1)] (by decide +kernel)
private def c689 := certify 82799 13 [(c0,1),(c634,1)] (by decide +kernel)
private def c690 := certify 82903 3 [(c0,1),(c1,1),(c12,1),(c67,1)] (by decide +kernel)
private def c691 := certify 82939 2 [(c0,1),(c1,1),(c8,1),(c109,1)] (by decide +kernel)
private def c692 := certify 83597 2 [(c0,2),(c570,1)] (by decide +kernel)
private def c693 := certify 84701 2 [(c0,2),(c2,2),(c3,1),(c4,2)] (by decide +kernel)
private def c694 := certify 85817 3 [(c0,3),(c6,1),(c114,1)] (by decide +kernel)
private def c695 := certify 86371 3 [(c0,1),(c1,1),(c2,1),(c302,1)] (by decide +kernel)
private def c696 := certify 86573 2 [(c0,2),(c8,1),(c151,1)] (by decide +kernel)
private def c697 := certify 87211 13 [(c0,1),(c1,3),(c2,1),(c6,1),(c7,1)] (by decide +kernel)
private def c698 := certify 88079 31 [(c0,1),(c14,1),(c150,1)] (by decide +kernel)
private def c699 := certify 88493 2 [(c0,2),(c580,1)] (by decide +kernel)
private def c700 := certify 88741 2 [(c0,2),(c1,2),(c2,1),(c6,1),(c9,1)] (by decide +kernel)
private def c701 := certify 89113 7 [(c0,3),(c1,1),(c14,1),(c21,1)] (by decide +kernel)
private def c702 := certify 92737 5 [(c0,6),(c1,2),(c3,1),(c8,1)] (by decide +kernel)
private def c703 := certify 92761 26 [(c0,3),(c1,1),(c2,1),(c136,1)] (by decide +kernel)
private def c704 := certify 94397 2 [(c0,2),(c587,1)] (by decide +kernel)
private def c705 := certify 99257 3 [(c0,3),(c7,1),(c118,1)] (by decide +kernel)
private def c706 := certify 99439 3 [(c0,1),(c1,1),(c543,1)] (by decide +kernel)
private def c707 := certify 99877 2 [(c0,2),(c1,1),(c3,1),(c9,1),(c12,1)] (by decide +kernel)
private def c708 := certify 100801 11 [(c0,6),(c1,2),(c2,2),(c3,1)] (by decide +kernel)
private def c709 := certify 101917 5 [(c0,2),(c1,2),(c7,1),(c34,1)] (by decide +kernel)
private def c710 := certify 102673 5 [(c0,4),(c1,2),(c8,1),(c10,1)] (by decide +kernel)
private def c711 := certify 104281 26 [(c0,3),(c1,1),(c2,1),(c4,1),(c21,1)] (by decide +kernel)
private def c712 := certify 105751 7 [(c0,1),(c1,2),(c2,3),(c14,1)] (by decide +kernel)
private def c713 := certify 106681 23 [(c0,3),(c1,1),(c2,1),(c3,1),(c30,1)] (by decide +kernel)
private def c714 := certify 107671 6 [(c0,1),(c1,1),(c2,1),(c11,1),(c24,1)] (by decide +kernel)
private def c715 := certify 110563 2 [(c0,1),(c1,1),(c560,1)] (by decide +kernel)
private def c716 := certify 112303 3 [(c0,1),(c1,2),(c6,1),(c72,1)] (by decide +kernel)
private def c717 := certify 113983 3 [(c0,1),(c1,1),(c4,2),(c36,1)] (by decide +kernel)
private def c718 := certify 115903 3 [(c0,1),(c1,2),(c14,1),(c32,1)] (by decide +kernel)
private def c719 := certify 116131 2 [(c0,1),(c1,1),(c2,1),(c3,2),(c21,1)] (by decide +kernel)
private def c720 := certify 117763 2 [(c0,1),(c1,1),(c7,1),(c161,1)] (by decide +kernel)
private def c721 := certify 121369 7 [(c0,3),(c1,1),(c5,1),(c76,1)] (by decide +kernel)
private def c722 := certify 122891 10 [(c0,1),(c2,1),(c500,1)] (by decide +kernel)
private def c723 := certify 122921 3 [(c0,3),(c2,1),(c3,1),(c84,1)] (by decide +kernel)
private def c724 := certify 123121 17 [(c0,4),(c1,4),(c2,1),(c7,1)] (by decide +kernel)
private def c725 := certify 123401 3 [(c0,3),(c2,2),(c112,1)] (by decide +kernel)
private def c726 := certify 125197 2 [(c0,2),(c1,1),(c476,1)] (by decide +kernel)
private def c727 := certify 129733 2 [(c0,2),(c1,1),(c7,1),(c103,1)] (by decide +kernel)
private def c728 := certify 131713 5 [(c0,7),(c1,1),(c3,3)] (by decide +kernel)
private def c729 := certify 131759 11 [(c0,1),(c4,1),(c15,1),(c29,1)] (by decide +kernel)
private def c730 := certify 132611 2 [(c0,1),(c2,1),(c23,1),(c34,1)] (by decide +kernel)
private def c731 := certify 138241 7 [(c0,10),(c1,3),(c2,1)] (by decide +kernel)
private def c732 := certify 138793 5 [(c0,3),(c1,1),(c383,1)] (by decide +kernel)
private def c733 := certify 139201 21 [(c0,6),(c1,1),(c2,2),(c9,1)] (by decide +kernel)
private def c734 := certify 139537 5 [(c0,4),(c1,3),(c6,1),(c7,1)] (by decide +kernel)
private def c735 := certify 139921 7 [(c0,4),(c1,1),(c2,1),(c4,1),(c15,1)] (by decide +kernel)
private def c736 := certify 141311 7 [(c0,1),(c2,1),(c5,1),(c167,1)] (by decide +kernel)
private def c737 := certify 145949 2 [(c0,2),(c4,1),(c10,1),(c27,1)] (by decide +kernel)
private def c738 := certify 147073 5 [(c0,7),(c1,1),(c75,1)] (by decide +kernel)
private def c739 := certify 148471 3 [(c0,1),(c1,1),(c2,1),(c3,2),(c25,1)] (by decide +kernel)
private def c740 := certify 152041 11 [(c0,3),(c1,1),(c2,1),(c3,1),(c41,1)] (by decide +kernel)
private def c741 := certify 153649 7 [(c0,4),(c1,2),(c4,1),(c24,1)] (by decide +kernel)
private def c742 := certify 153733 2 [(c0,2),(c1,1),(c8,1),(c101,1)] (by decide +kernel)
private def c743 := certify 154543 3 [(c0,1),(c1,1),(c13,1),(c108,1)] (by decide +kernel)
private def c744 := certify 154823 5 [(c0,1),(c45,1),(c76,1)] (by decide +kernel)
private def c745 := certify 155539 2 [(c0,1),(c1,2),(c445,1)] (by decide +kernel)
private def c746 := certify 157877 3 [(c0,2),(c9,1),(c198,1)] (by decide +kernel)
private def c747 := certify 160967 5 [(c0,1),(c5,1),(c12,1),(c35,1)] (by decide +kernel)
private def c748 := certify 165313 5 [(c0,6),(c1,2),(c3,1),(c12,1)] (by decide +kernel)
private def c749 := certify 169553 3 [(c0,4),(c479,1)] (by decide +kernel)
private def c750 := certify 170327 5 [(c0,1),(c5,1),(c401,1)] (by decide +kernel)
private def c751 := certify 174763 17 [(c0,1),(c1,2),(c3,1),(c7,1),(c20,1)] (by decide +kernel)
private def c752 := certify 175949 2 [(c0,2),(c640,1)] (by decide +kernel)
private def c753 := certify 176207 5 [(c0,1),(c7,1),(c356,1)] (by decide +kernel)
private def c754 := certify 178481 3 [(c0,4),(c2,1),(c8,1),(c24,1)] (by decide +kernel)
private def c755 := certify 178693 2 [(c0,2),(c1,1),(c527,1)] (by decide +kernel)
private def c756 := certify 185599 3 [(c0,1),(c1,3),(c3,1),(c93,1)] (by decide +kernel)
private def c757 := certify 185821 10 [(c0,2),(c1,1),(c2,1),(c7,1),(c37,1)] (by decide +kernel)
private def c758 := certify 190763 11 [(c0,1),(c4,1),(c5,1),(c8,1),(c9,1)] (by decide +kernel)
private def c759 := certify 191227 2 [(c0,1),(c1,1),(c3,1),(c9,1),(c36,1)] (by decide +kernel)
private def c760 := certify 195077 2 [(c0,2),(c3,1),(c410,1)] (by decide +kernel)
private def c761 := certify 197759 7 [(c0,1),(c4,1),(c23,1),(c25,1)] (by decide +kernel)
private def c762 := certify 197807 5 [(c0,1),(c3,1),(c19,1),(c45,1)] (by decide +kernel)
private def c763 := certify 203659 2 [(c0,1),(c1,1),(c3,1),(c5,1),(c73,1)] (by decide +kernel)
private def c764 := certify 208393 5 [(c0,3),(c1,1),(c7,1),(c87,1)] (by decide +kernel)
private def c765 := certify 211501 2 [(c0,2),(c1,2),(c2,3),(c14,1)] (by decide +kernel)
private def c766 := certify 218083 2 [(c0,1),(c1,1),(c7,1),(c240,1)] (by decide +kernel)
private def c767 := certify 219847 3 [(c0,1),(c1,1),(c4,1),(c313,1)] (by decide +kernel)
private def c768 := certify 220553 3 [(c0,3),(c7,1),(c208,1)] (by decide +kernel)
private def c769 := certify 226357 2 [(c0,2),(c1,1),(c5,1),(c208,1)] (by decide +kernel)
private def c770 := certify 227489 3 [(c0,5),(c412,1)] (by decide +kernel)
private def c771 := certify 228479 11 [(c0,1),(c19,1),(c223,1)] (by decide +kernel)
private def c772 := certify 229693 2 [(c0,2),(c1,1),(c561,1)] (by decide +kernel)
private def c773 := certify 235751 17 [(c0,1),(c2,3),(c8,1),(c12,1)] (by decide +kernel)
private def c774 := certify 240011 2 [(c0,1),(c2,1),(c589,1)] (by decide +kernel)
private def c775 := certify 242483 2 [(c0,1),(c10,1),(c331,1)] (by decide +kernel)
private def c776 := certify 243473 3 [(c0,4),(c531,1)] (by decide +kernel)
private def c777 := certify 246241 11 [(c0,5),(c1,4),(c2,1),(c7,1)] (by decide +kernel)
private def c778 := certify 246497 3 [(c0,5),(c431,1)] (by decide +kernel)
private def c779 := certify 246803 2 [(c0,1),(c725,1)] (by decide +kernel)
private def c780 := certify 248749 2 [(c0,2),(c1,1),(c7,1),(c168,1)] (by decide +kernel)
private def c781 := certify 248753 3 [(c0,4),(c3,1),(c263,1)] (by decide +kernel)
private def c782 := certify 252283 3 [(c0,1),(c1,1),(c7,1),(c262,1)] (by decide +kernel)
private def c783 := certify 252313 5 [(c0,3),(c1,1),(c477,1)] (by decide +kernel)
private def c784 := certify 261643 2 [(c0,1),(c1,1),(c638,1)] (by decide +kernel)
private def c785 := certify 262657 5 [(c0,9),(c1,3),(c7,1)] (by decide +kernel)
private def c786 := certify 263519 7 [(c0,1),(c729,1)] (by decide +kernel)
private def c787 := certify 265381 14 [(c0,2),(c1,1),(c2,1),(c350,1)] (by decide +kernel)
private def c788 := certify 267647 5 [(c0,1),(c37,1),(c139,1)] (by decide +kernel)
private def c789 := certify 268937 3 [(c0,3),(c616,1)] (by decide +kernel)
private def c790 := certify 278639 7 [(c0,1),(c30,1),(c170,1)] (by decide +kernel)
private def c791 := certify 279073 10 [(c0,5),(c1,3),(c6,1),(c7,1)] (by decide +kernel)
private def c792 := certify 279593 3 [(c0,3),(c619,1)] (by decide +kernel)
private def c793 := certify 281651 6 [(c0,1),(c2,2),(c13,1),(c31,1)] (by decide +kernel)
private def c794 := certify 282091 3 [(c0,1),(c1,1),(c2,1),(c458,1)] (by decide +kernel)
private def c795 := certify 289897 10 [(c0,3),(c1,1),(c14,1),(c54,1)] (by decide +kernel)
private def c796 := certify 290657 3 [(c0,5),(c10,1),(c61,1)] (by decide +kernel)
private def c797 := certify 291817 5 [(c0,3),(c1,3),(c3,1),(c43,1)] (by decide +kernel)
private def c798 := certify 292561 7 [(c0,4),(c1,1),(c2,1),(c8,1),(c15,1)] (by decide +kernel)
private def c799 := certify 293459 2 [(c0,1),(c4,1),(c508,1)] (by decide +kernel)
private def c800 := certify 297931 17 [(c0,1),(c1,1),(c2,1),(c465,1)] (by decide +kernel)
private def c801 := certify 297989 2 [(c0,2),(c8,1),(c12,1),(c21,1)] (by decide +kernel)
private def c802 := certify 302123 2 [(c0,1),(c9,1),(c370,1)] (by decide +kernel)
private def c803 := certify 319541 2 [(c0,2),(c2,1),(c5,1),(c184,1)] (by decide +kernel)
private def c804 := certify 335021 2 [(c0,2),(c2,1),(c3,1),(c276,1)] (by decide +kernel)
private def c805 := certify 346939 3 [(c0,1),(c1,1),(c15,1),(c168,1)] (by decide +kernel)
private def c806 := certify 356453 2 [(c0,2),(c701,1)] (by decide +kernel)
private def c807 := certify 362161 11 [(c0,4),(c1,2),(c2,1),(c95,1)] (by decide +kernel)
private def c808 := certify 363889 13 [(c0,4),(c1,2),(c3,1),(c7,2)] (by decide +kernel)
private def c809 := certify 368089 11 [(c0,3),(c1,1),(c3,2),(c64,1)] (by decide +kernel)
private def c810 := certify 375787 2 [(c0,1),(c1,3),(c409,1)] (by decide +kernel)
private def c811 := certify 379319 13 [(c0,1),(c23,1),(c256,1)] (by decide +kernel)
private def c812 := certify 384773 3 [(c0,2),(c9,1),(c10,1),(c27,1)] (by decide +kernel)
private def c813 := certify 389381 2 [(c0,2),(c2,1),(c563,1)] (by decide +kernel)
private def c814 := certify 390001 7 [(c0,4),(c1,1),(c2,4),(c5,1)] (by decide +kernel)
private def c815 := certify 390347 2 [(c0,1),(c4,2),(c224,1)] (by decide +kernel)
private def c816 := certify 391151 13 [(c0,1),(c2,2),(c433,1)] (by decide +kernel)
private def c817 := certify 391337 3 [(c0,3),(c4,1),(c351,1)] (by decide +kernel)
private def c818 := certify 398581 2 [(c0,2),(c1,1),(c2,1),(c3,1),(c5,1),(c20,1)] (by decide +kernel)
private def c819 := certify 400607 5 [(c0,1),(c9,1),(c406,1)] (by decide +kernel)
private def c820 := certify 405269 2 [(c0,2),(c19,1),(c204,1)] (by decide +kernel)
private def c821 := certify 414991 6 [(c0,1),(c1,3),(c2,1),(c9,1),(c15,1)] (by decide +kernel)
private def c822 := certify 423001 13 [(c0,3),(c1,2),(c2,3),(c14,1)] (by decide +kernel)
private def c823 := certify 429851 2 [(c0,1),(c2,2),(c444,1)] (by decide +kernel)
private def c824 := certify 430697 5 [(c0,3),(c3,1),(c429,1)] (by decide +kernel)
private def c825 := certify 441169 38 [(c0,4),(c1,1),(c3,1),(c5,1),(c25,1)] (by decide +kernel)
private def c826 := certify 442151 13 [(c0,1),(c2,2),(c11,1),(c51,1)] (by decide +kernel)
private def c827 := certify 447001 17 [(c0,3),(c1,1),(c2,3),(c34,1)] (by decide +kernel)
private def c828 := certify 456149 2 [(c0,2),(c3,1),(c4,1),(c211,1)] (by decide +kernel)
private def c829 := certify 484727 5 [(c0,1),(c4,2),(c245,1)] (by decide +kernel)
private def c830 := certify 486181 6 [(c0,2),(c1,2),(c2,1),(c11,1),(c20,1)] (by decide +kernel)
private def c831 := certify 492103 23 [(c0,1),(c1,3),(c5,1),(c125,1)] (by decide +kernel)
private def c832 := certify 497507 2 [(c0,1),(c781,1)] (by decide +kernel)
private def c833 := certify 519499 2 [(c0,1),(c1,2),(c3,2),(c7,1),(c10,1)] (by decide +kernel)
private def c834 := certify 524287 3 [(c0,1),(c1,3),(c3,1),(c7,1),(c20,1)] (by decide +kernel)
private def c835 := certify 545747 2 [(c0,1),(c31,1),(c251,1)] (by decide +kernel)
private def c836 := certify 547889 3 [(c0,4),(c4,2),(c60,1)] (by decide +kernel)
private def c837 := certify 576791 13 [(c0,1),(c2,1),(c660,1)] (by decide +kernel)
private def c838 := certify 579281 11 [(c0,4),(c2,1),(c5,1),(c101,1)] (by decide +kernel)
private def c839 := certify 581173 2 [(c0,2),(c1,1),(c7,1),(c284,1)] (by decide +kernel)
private def c840 := certify 583367 5 [(c0,1),(c3,1),(c635,1)] (by decide +kernel)
private def c841 := certify 599479 6 [(c0,1),(c1,1),(c4,1),(c10,1),(c61,1)] (by decide +kernel)
private def c842 := certify 613279 3 [(c0,1),(c1,3),(c12,1),(c58,1)] (by decide +kernel)
private def c843 := certify 616387 2 [(c0,1),(c1,1),(c6,1),(c390,1)] (by decide +kernel)
private def c844 := certify 624311 7 [(c0,1),(c2,1),(c34,1),(c80,1)] (by decide +kernel)
private def c845 := certify 638147 5 [(c0,1),(c6,1),(c32,2)] (by decide +kernel)
private def c846 := certify 639083 2 [(c0,1),(c803,1)] (by decide +kernel)
private def c847 := certify 640333 6 [(c0,2),(c1,3),(c3,2),(c4,2)] (by decide +kernel)
private def c848 := certify 642013 5 [(c0,2),(c1,1),(c3,1),(c426,1)] (by decide +kernel)
private def c849 := certify 642517 2 [(c0,2),(c1,1),(c3,1),(c427,1)] (by decide +kernel)
private def c850 := certify 647753 5 [(c0,3),(c3,1),(c13,1),(c56,1)] (by decide +kernel)
private def c851 := certify 649657 5 [(c0,3),(c1,2),(c3,1),(c192,1)] (by decide +kernel)
private def c852 := certify 672127 5 [(c0,1),(c1,1),(c3,1),(c5,1),(c185,1)] (by decide +kernel)
private def c853 := certify 672827 2 [(c0,1),(c3,1),(c4,1),(c6,1),(c54,1)] (by decide +kernel)
private def c854 := certify 683899 2 [(c0,1),(c1,1),(c717,1)] (by decide +kernel)
private def c855 := certify 693877 13 [(c0,2),(c1,1),(c15,1),(c168,1)] (by decide +kernel)
private def c856 := certify 699053 2 [(c0,2),(c751,1)] (by decide +kernel)
private def c857 := certify 726157 5 [(c0,2),(c1,2),(c8,1),(c146,1)] (by decide +kernel)
private def c858 := certify 732541 10 [(c0,2),(c1,1),(c2,1),(c9,1),(c81,1)] (by decide +kernel)
private def c859 := certify 747619 17 [(c0,1),(c1,1),(c15,1),(c274,1)] (by decide +kernel)
private def c860 := certify 751183 5 [(c0,1),(c1,1),(c726,1)] (by decide +kernel)
private def c861 := certify 778397 2 [(c0,2),(c6,1),(c490,1)] (by decide +kernel)
private def c862 := certify 782983 6 [(c0,1),(c1,2),(c637,1)] (by decide +kernel)
private def c863 := certify 797161 17 [(c0,3),(c1,1),(c2,1),(c3,1),(c5,1),(c20,1)] (by decide +kernel)
private def c864 := certify 816547 3 [(c0,1),(c1,1),(c8,1),(c17,1),(c24,1)] (by decide +kernel)
private def c865 := certify 830279 7 [(c0,1),(c31,1),(c308,1)] (by decide +kernel)
private def c866 := certify 858001 17 [(c0,4),(c1,1),(c2,3),(c4,1),(c5,1)] (by decide +kernel)
private def c867 := certify 887191 3 [(c0,1),(c1,1),(c2,1),(c604,1)] (by decide +kernel)
private def c868 := certify 889453 2 [(c0,2),(c1,2),(c10,1),(c137,1)] (by decide +kernel)
private def c869 := certify 898423 3 [(c0,1),(c1,1),(c3,1),(c573,1)] (by decide +kernel)
private def c870 := certify 917407 5 [(c0,1),(c1,4),(c3,1),(c138,1)] (by decide +kernel)
private def c871 := certify 920753 3 [(c0,4),(c3,1),(c438,1)] (by decide +kernel)
private def c872 := certify 930481 11 [(c0,4),(c1,1),(c2,1),(c330,1)] (by decide +kernel)
private def c873 := certify 987143 5 [(c0,1),(c5,1),(c629,1)] (by decide +kernel)
private def c874 := certify 1020797 2 [(c0,2),(c3,1),(c624,1)] (by decide +kernel)
private def c875 := certify 1028263 3 [(c0,1),(c1,1),(c6,2),(c107,1)] (by decide +kernel)
private def c876 := certify 1141033 5 [(c0,3),(c1,1),(c645,1)] (by decide +kernel)
private def c877 := certify 1207027 2 [(c0,1),(c1,2),(c672,1)] (by decide +kernel)
private def c878 := certify 1212847 5 [(c0,1),(c1,1),(c7,1),(c481,1)] (by decide +kernel)
private def c879 := certify 1238789 2 [(c0,2),(c17,1),(c366,1)] (by decide +kernel)
private def c880 := certify 1270657 5 [(c0,7),(c1,2),(c171,1)] (by decide +kernel)
private def c881 := certify 1307261 2 [(c0,2),(c2,1),(c37,1),(c78,1)] (by decide +kernel)
private def c882 := certify 1310329 7 [(c0,3),(c1,2),(c558,1)] (by decide +kernel)
private def c883 := certify 1320901 6 [(c0,2),(c1,1),(c2,2),(c3,1),(c6,1),(c11,1)] (by decide +kernel)
private def c884 := certify 1358143 3 [(c0,1),(c1,1),(c769,1)] (by decide +kernel)
private def c885 := certify 1401943 5 [(c0,1),(c1,1),(c8,1),(c471,1)] (by decide +kernel)
private def c886 := certify 1416223 3 [(c0,1),(c1,2),(c7,1),(c12,1),(c25,1)] (by decide +kernel)
private def c887 := certify 1436263 3 [(c0,1),(c1,1),(c6,1),(c517,1)] (by decide +kernel)
private def c888 := certify 1522201 11 [(c0,3),(c1,1),(c2,2),(c13,1),(c16,1)] (by decide +kernel)
private def c889 := certify 1609669 6 [(c0,2),(c1,2),(c17,1),(c129,1)] (by decide +kernel)
private def c890 := certify 1681973 2 [(c0,2),(c16,1),(c413,1)] (by decide +kernel)
private def c891 := certify 1772893 17 [(c0,2),(c1,2),(c4,3),(c11,1)] (by decide +kernel)
private def c892 := certify 1806113 3 [(c0,5),(c3,1),(c4,1),(c129,1)] (by decide +kernel)
private def c893 := certify 1823659 2 [(c0,1),(c1,1),(c6,1),(c7,1),(c151,1)] (by decide +kernel)
private def c894 := certify 2024111 11 [(c0,1),(c2,1),(c4,1),(c559,1)] (by decide +kernel)
private def c895 := certify 2179643 2 [(c0,1),(c7,1),(c12,1),(c201,1)] (by decide +kernel)
private def c896 := certify 2188993 5 [(c0,6),(c1,1),(c5,1),(c146,1)] (by decide +kernel)
private def c897 := certify 2212471 6 [(c0,1),(c1,2),(c2,1),(c5,1),(c10,1),(c17,1)] (by decide +kernel)
private def c898 := certify 2216897 3 [(c0,6),(c4,1),(c14,1),(c18,1)] (by decide +kernel)
private def c899 := certify 2277823 3 [(c0,1),(c1,1),(c19,1),(c374,1)] (by decide +kernel)
private def c900 := certify 2281057 5 [(c0,5),(c1,1),(c588,1)] (by decide +kernel)
private def c901 := certify 2384579 2 [(c0,1),(c3,1),(c750,1)] (by decide +kernel)
private def c902 := certify 2413679 7 [(c0,1),(c96,1),(c275,1)] (by decide +kernel)
private def c903 := certify 2473813 2 [(c0,2),(c1,2),(c4,1),(c395,1)] (by decide +kernel)
private def c904 := certify 2489947 3 [(c0,1),(c1,1),(c821,1)] (by decide +kernel)
private def c905 := certify 2526913 10 [(c0,6),(c1,2),(c12,1),(c27,1)] (by decide +kernel)
private def c906 := certify 2556331 2 [(c0,1),(c1,1),(c2,1),(c3,2),(c11,1),(c14,1)] (by decide +kernel)
private def c907 := certify 2563199 7 [(c0,1),(c4,1),(c55,1),(c85,1)] (by decide +kernel)
private def c908 := certify 2641801 11 [(c0,3),(c1,1),(c2,2),(c3,1),(c6,1),(c11,1)] (by decide +kernel)
private def c909 := certify 2703251 10 [(c0,1),(c2,3),(c4,1),(c156,1)] (by decide +kernel)
private def c910 := certify 2796203 5 [(c0,1),(c8,1),(c23,1),(c123,1)] (by decide +kernel)
private def c911 := certify 2825759 31 [(c0,1),(c5,1),(c53,1),(c83,1)] (by decide +kernel)
private def c912 := certify 2829011 2 [(c0,1),(c2,1),(c25,1),(c297,1)] (by decide +kernel)
private def c913 := certify 2878961 3 [(c0,4),(c2,1),(c3,1),(c15,1),(c24,1)] (by decide +kernel)
private def c914 := certify 2908363 2 [(c0,1),(c1,1),(c829,1)] (by decide +kernel)
private def c915 := certify 2991673 7 [(c0,3),(c1,2),(c11,1),(c174,1)] (by decide +kernel)
private def c916 := certify 3144457 5 [(c0,3),(c1,2),(c3,1),(c6,1),(c72,1)] (by decide +kernel)
private def c917 := certify 3350209 13 [(c0,6),(c1,1),(c551,1)] (by decide +kernel)
private def c918 := certify 3499999 3 [(c0,1),(c1,1),(c16,1),(c464,1)] (by decide +kernel)
private def c919 := certify 3500201 3 [(c0,3),(c2,2),(c4,1),(c11,1),(c13,1)] (by decide +kernel)
private def c920 := certify 3560527 5 [(c0,1),(c1,2),(c762,1)] (by decide +kernel)
private def c921 := certify 3670687 3 [(c0,1),(c1,2),(c7,1),(c482,1)] (by decide +kernel)
private def c922 := certify 3778681 23 [(c0,3),(c1,1),(c2,1),(c612,1)] (by decide +kernel)
private def c923 := certify 3855937 10 [(c0,6),(c1,1),(c3,1),(c7,1),(c35,1)] (by decide +kernel)
private def c924 := certify 3887047 17 [(c0,1),(c1,2),(c8,1),(c12,1),(c49,1)] (by decide +kernel)
private def c925 := certify 3931247 5 [(c0,1),(c4,1),(c755,1)] (by decide +kernel)
private def c926 := certify 3981071 17 [(c0,1),(c2,1),(c7,1),(c8,1),(c149,1)] (by decide +kernel)
private def c927 := certify 4036961 3 [(c0,5),(c2,1),(c8,1),(c170,1)] (by decide +kernel)
private def c928 := certify 4235129 3 [(c0,3),(c8,1),(c584,1)] (by decide +kernel)
private def c929 := certify 4277437 5 [(c0,2),(c1,1),(c806,1)] (by decide +kernel)
private def c930 := certify 4404047 5 [(c0,1),(c10,1),(c53,1),(c60,1)] (by decide +kernel)
private def c931 := certify 4611991 3 [(c0,1),(c1,1),(c2,1),(c742,1)] (by decide +kernel)
private def c932 := certify 5004553 15 [(c0,3),(c1,1),(c3,1),(c606,1)] (by decide +kernel)
private def c933 := certify 5112661 10 [(c0,2),(c1,1),(c2,1),(c3,2),(c11,1),(c14,1)] (by decide +kernel)
private def c934 := certify 5229043 26 [(c0,1),(c1,1),(c3,1),(c5,1),(c17,1),(c36,1)] (by decide +kernel)
private def c935 := certify 5283601 41 [(c0,4),(c1,1),(c2,2),(c3,1),(c6,1),(c11,1)] (by decide +kernel)
private def c936 := certify 5310467 2 [(c0,1),(c3,1),(c811,1)] (by decide +kernel)
private def c937 := certify 5323147 2 [(c0,1),(c1,1),(c867,1)] (by decide +kernel)
private def c938 := certify 5336717 3 [(c0,2),(c3,1),(c4,1),(c549,1)] (by decide +kernel)
private def c939 := certify 5367751 3 [(c0,1),(c1,1),(c2,3),(c6,1),(c81,1)] (by decide +kernel)
private def c940 := certify 5409427 3 [(c0,1),(c1,1),(c4,2),(c422,1)] (by decide +kernel)
private def c941 := certify 5623567 3 [(c0,1),(c1,1),(c5,1),(c6,1),(c344,1)] (by decide +kernel)
private def c942 := certify 5651519 11 [(c0,1),(c911,1)] (by decide +kernel)
private def c943 := certify 5688127 3 [(c0,1),(c1,2),(c13,1),(c420,1)] (by decide +kernel)
private def c944 := certify 5722891 2 [(c0,1),(c1,1),(c2,1),(c758,1)] (by decide +kernel)
private def c945 := certify 6111643 2 [(c0,1),(c1,1),(c15,1),(c562,1)] (by decide +kernel)
private def c946 := certify 6218099 2 [(c0,1),(c147,1),(c318,1)] (by decide +kernel)
private def c947 := certify 6359203 2 [(c0,1),(c1,3),(c720,1)] (by decide +kernel)
private def c948 := certify 6491257 7 [(c0,3),(c1,1),(c40,1),(c216,1)] (by decide +kernel)
private def c949 := certify 6662063 5 [(c0,1),(c4,1),(c6,1),(c14,1),(c74,1)] (by decide +kernel)
private def c950 := certify 6700417 5 [(c0,7),(c1,1),(c551,1)] (by decide +kernel)
private def c951 := certify 6956471 11 [(c0,1),(c2,1),(c7,2),(c12,1),(c14,1)] (by decide +kernel)
private def c952 := certify 6965099 2 [(c0,1),(c3,1),(c832,1)] (by decide +kernel)
private def c953 := certify 6999997 6 [(c0,2),(c1,1),(c16,1),(c464,1)] (by decide +kernel)
private def c954 := certify 7370903 7 [(c0,1),(c3,1),(c4,1),(c8,1),(c250,1)] (by decide +kernel)
private def c955 := certify 7450297 35 [(c0,3),(c1,1),(c3,1),(c17,1),(c128,1)] (by decide +kernel)
private def c956 := certify 7474799 13 [(c0,1),(c6,1),(c767,1)] (by decide +kernel)
private def c957 := certify 8076787 3 [(c0,1),(c1,1),(c7,1),(c679,1)] (by decide +kernel)
private def c958 := certify 8583937 7 [(c0,8),(c1,1),(c487,1)] (by decide +kernel)
private def c959 := certify 8620289 3 [(c0,8),(c35,1),(c47,1)] (by decide +kernel)
private def c960 := certify 9368299 2 [(c0,1),(c1,4),(c661,1)] (by decide +kernel)
private def c961 := certify 9384251 2 [(c0,1),(c2,3),(c628,1)] (by decide +kernel)
private def c962 := certify 9843599 23 [(c0,1),(c244,1),(c281,1)] (by decide +kernel)
private def c963 := certify 10107277 2 [(c0,2),(c1,1),(c19,1),(c496,1)] (by decide +kernel)
private def c964 := certify 10567201 11 [(c0,5),(c1,1),(c2,2),(c3,1),(c6,1),(c11,1)] (by decide +kernel)
private def c965 := certify 10699921 26 [(c0,4),(c1,2),(c2,1),(c3,1),(c4,1),(c43,1)] (by decide +kernel)
private def c966 := certify 10746341 3 [(c0,2),(c2,1),(c4,1),(c648,1)] (by decide +kernel)
private def c967 := certify 11687129 3 [(c0,3),(c7,1),(c8,1),(c314,1)] (by decide +kernel)
private def c968 := certify 12207031 6 [(c0,1),(c1,1),(c2,1),(c4,1),(c19,1),(c97,1)] (by decide +kernel)
private def c969 := certify 12626857 10 [(c0,3),(c1,2),(c4,1),(c27,1),(c34,1)] (by decide +kernel)
private def c970 := certify 13097927 5 [(c0,1),(c11,1),(c55,1),(c121,1)] (by decide +kernel)
private def c971 := certify 13264529 3 [(c0,4),(c10,1),(c14,1),(c103,1)] (by decide +kernel)
private def c972 := certify 14015431 6 [(c0,1),(c1,4),(c2,1),(c4,3),(c5,1)] (by decide +kernel)
private def c973 := certify 14102411 2 [(c0,1),(c2,1),(c3,1),(c9,1),(c408,1)] (by decide +kernel)
private def c974 := certify 14972003 2 [(c0,1),(c6,1),(c56,1),(c227,1)] (by decide +kernel)
private def c975 := certify 15790321 19 [(c0,4),(c1,2),(c2,1),(c3,1),(c5,1),(c52,1)] (by decide +kernel)
private def c976 := certify 16591823 5 [(c0,1),(c5,1),(c845,1)] (by decide +kernel)
private def c977 := certify 17235157 2 [(c0,2),(c1,1),(c887,1)] (by decide +kernel)
private def c978 := certify 17735177 3 [(c0,3),(c898,1)] (by decide +kernel)
private def c979 := certify 18973369 11 [(c0,3),(c1,2),(c786,1)] (by decide +kernel)
private def c980 := certify 20394401 3 [(c0,5),(c2,2),(c5,1),(c11,1),(c15,1)] (by decide +kernel)
private def c981 := certify 21292589 2 [(c0,2),(c937,1)] (by decide +kernel)
private def c982 := certify 21492551 11 [(c0,1),(c2,2),(c823,1)] (by decide +kernel)
private def c983 := certify 21523361 6 [(c0,5),(c2,1),(c6,1),(c12,1),(c43,1)] (by decide +kernel)
private def c984 := certify 21750059 2 [(c0,1),(c4,1),(c9,1),(c20,1),(c90,1)] (by decide +kernel)
private def c985 := certify 22071677 2 [(c0,2),(c4,1),(c18,1),(c423,1)] (by decide +kernel)
private def c986 := certify 22253377 5 [(c0,6),(c1,1),(c718,1)] (by decide +kernel)
private def c987 := certify 22366891 3 [(c0,1),(c1,2),(c2,1),(c3,1),(c5,1),(c295,1)] (by decide +kernel)
private def c988 := certify 22996651 2 [(c0,1),(c1,1),(c2,2),(c7,1),(c435,1)] (by decide +kernel)
private def c989 := certify 23336689 7 [(c0,4),(c1,1),(c830,1)] (by decide +kernel)
private def c990 := certify 24446573 2 [(c0,2),(c945,1)] (by decide +kernel)
private def c991 := certify 25253713 5 [(c0,4),(c1,2),(c4,1),(c27,1),(c34,1)] (by decide +kernel)
private def c992 := certify 25646167 3 [(c0,1),(c1,3),(c3,1),(c5,1),(c6,1),(c62,1)] (by decide +kernel)
private def c993 := certify 25654001 6 [(c0,4),(c2,3),(c25,1),(c30,1)] (by decide +kernel)
private def c994 := certify 25781083 5 [(c0,1),(c1,1),(c11,1),(c719,1)] (by decide +kernel)
private def c995 := certify 26961287 5 [(c0,1),(c4,1),(c6,1),(c681,1)] (by decide +kernel)
private def c996 := certify 32456563 3 [(c0,1),(c1,1),(c940,1)] (by decide +kernel)
private def c997 := certify 35178371 2 [(c0,1),(c2,1),(c19,1),(c651,1)] (by decide +kernel)
private def c998 := certify 36821797 2 [(c0,2),(c1,1),(c4,1),(c6,1),(c17,1),(c56,1)] (by decide +kernel)
private def c999 := certify 38381927 5 [(c0,1),(c4,2),(c45,1),(c137,1)] (by decide +kernel)
private def c1000 := certify 40022509 2 [(c0,2),(c1,1),(c13,1),(c684,1)] (by decide +kernel)
private def c1001 := certify 43892911 21 [(c0,1),(c1,2),(c2,1),(c19,1),(c405,1)] (by decide +kernel)
private def c1002 := certify 44225399 7 [(c0,1),(c3,1),(c6,1),(c757,1)] (by decide +kernel)
private def c1003 := certify 44517607 6 [(c0,1),(c1,1),(c3,1),(c21,1),(c510,1)] (by decide +kernel)
private def c1004 := certify 48037081 17 [(c0,3),(c1,1),(c2,1),(c3,1),(c5,1),(c15,1),(c22,1)] (by decide +kernel)
private def c1005 := certify 48460723 2 [(c0,1),(c1,1),(c957,1)] (by decide +kernel)
private def c1006 := certify 48544121 3 [(c0,3),(c2,1),(c19,1),(c547,1)] (by decide +kernel)
private def c1007 := certify 50442079 6 [(c0,1),(c1,1),(c9,1),(c795,1)] (by decide +kernel)
private def c1008 := certify 50954213 2 [(c0,2),(c167,1),(c494,1)] (by decide +kernel)
private def c1009 := certify 56409643 3 [(c0,1),(c1,3),(c19,1),(c526,1)] (by decide +kernel)
private def c1010 := certify 56737873 5 [(c0,4),(c1,2),(c8,1),(c11,1),(c89,1)] (by decide +kernel)
private def c1011 := certify 57391363 5 [(c0,1),(c1,3),(c3,1),(c7,1),(c17,1),(c31,1)] (by decide +kernel)
private def c1012 := certify 59535601 19 [(c0,4),(c1,1),(c2,2),(c652,1)] (by decide +kernel)
private def c1013 := certify 59798393 3 [(c0,3),(c956,1)] (by decide +kernel)
private def c1014 := certify 62060021 2 [(c0,2),(c2,1),(c4,1),(c794,1)] (by decide +kernel)
private def c1015 := certify 64875199 3 [(c0,1),(c1,1),(c146,1),(c501,1)] (by decide +kernel)
private def c1016 := certify 67254877 2 [(c0,2),(c1,2),(c5,1),(c31,1),(c170,1)] (by decide +kernel)
private def c1017 := certify 77555939 2 [(c0,1),(c6,1),(c900,1)] (by decide +kernel)
private def c1018 := certify 85880051 2 [(c0,1),(c2,2),(c140,1),(c252,1)] (by decide +kernel)
private def c1019 := certify 88009573 17 [(c0,2),(c1,1),(c3,1),(c67,1),(c306,1)] (by decide +kernel)
private def c1020 := certify 93853931 2 [(c0,1),(c2,1),(c41,1),(c655,1)] (by decide +kernel)
private def c1021 := certify 96656723 2 [(c0,1),(c14,1),(c875,1)] (by decide +kernel)
private def c1022 := certify 97509721 47 [(c0,3),(c1,1),(c2,1),(c3,1),(c4,1),(c17,1),(c39,1)] (by decide +kernel)
private def c1023 := certify 111155699 2 [(c0,1),(c114,1),(c698,1)] (by decide +kernel)
private def c1024 := certify 137050343 5 [(c0,1),(c4,1),(c5,1),(c48,1),(c254,1)] (by decide +kernel)
private def c1025 := certify 138103711 3 [(c0,1),(c1,1),(c2,1),(c71,1),(c504,1)] (by decide +kernel)
private def c1026 := certify 148665541 7 [(c0,2),(c1,1),(c2,1),(c17,1),(c35,1),(c56,1)] (by decide +kernel)
private def c1027 := certify 158138191 6 [(c0,1),(c1,3),(c2,1),(c3,2),(c498,1)] (by decide +kernel)
private def c1028 := certify 160465489 17 [(c0,4),(c1,1),(c7,1),(c752,1)] (by decide +kernel)
private def c1029 := certify 164511353 3 [(c0,3),(c12,1),(c16,1),(c441,1)] (by decide +kernel)
private def c1030 := certify 178070429 2 [(c0,2),(c1003,1)] (by decide +kernel)
private def c1031 := certify 181963907 2 [(c0,1),(c16,1),(c60,1),(c377,1)] (by decide +kernel)
private def c1032 := certify 193396319 7 [(c0,1),(c6,1),(c943,1)] (by decide +kernel)
private def c1033 := certify 193707721 59 [(c0,3),(c1,3),(c2,1),(c18,1),(c291,1)] (by decide +kernel)
private def c1034 := certify 195019441 13 [(c0,4),(c1,1),(c2,1),(c3,1),(c4,1),(c17,1),(c39,1)] (by decide +kernel)
private def c1035 := certify 202029703 3 [(c0,1),(c1,1),(c3,1),(c21,1),(c665,1)] (by decide +kernel)
private def c1036 := certify 212015663 5 [(c0,1),(c174,1),(c704,1)] (by decide +kernel)
private def c1037 := certify 212885833 11 [(c0,3),(c1,1),(c6,1),(c19,1),(c420,1)] (by decide +kernel)
private def c1038 := certify 218834597 2 [(c0,2),(c18,1),(c864,1)] (by decide +kernel)
private def c1039 := certify 221982763 5 [(c0,1),(c1,1),(c9,1),(c15,1),(c590,1)] (by decide +kernel)
private def c1040 := certify 225445543 3 [(c0,1),(c1,1),(c3,1),(c939,1)] (by decide +kernel)
private def c1041 := certify 228511817 5 [(c0,3),(c5,1),(c72,1),(c389,1)] (by decide +kernel)
private def c1042 := certify 232285523 2 [(c0,1),(c3,1),(c976,1)] (by decide +kernel)
private def c1043 := certify 235989769 13 [(c0,3),(c1,1),(c3,1),(c12,1),(c617,1)] (by decide +kernel)
private def c1044 := certify 259462303 3 [(c0,1),(c1,1),(c4,1),(c925,1)] (by decide +kernel)
private def c1045 := certify 275658839 7 [(c0,1),(c3,1),(c5,1),(c72,1),(c339,1)] (by decide +kernel)
private def c1046 := certify 276763169 6 [(c0,5),(c4,1),(c22,1),(c459,1)] (by decide +kernel)
private def c1047 := certify 307055417 3 [(c0,3),(c999,1)] (by decide +kernel)
private def c1048 := certify 308761441 17 [(c0,5),(c1,1),(c2,1),(c5,1),(c650,1)] (by decide +kernel)
private def c1049 := certify 353803193 3 [(c0,3),(c1002,1)] (by decide +kernel)
private def c1050 := certify 356140859 2 [(c0,1),(c1030,1)] (by decide +kernel)
private def c1051 := certify 388178491 10 [(c0,1),(c1,1),(c2,1),(c3,2),(c68,1),(c134,1)] (by decide +kernel)
private def c1052 := certify 391501063 3 [(c0,1),(c1,2),(c984,1)] (by decide +kernel)
private def c1053 := certify 407865361 11 [(c0,4),(c1,1),(c2,1),(c3,1),(c6,1),(c520,1)] (by decide +kernel)
private def c1054 := certify 420778751 7 [(c0,1),(c2,4),(c3,1),(c7,1),(c283,1)] (by decide +kernel)
private def c1055 := certify 466344409 7 [(c0,3),(c1,1),(c6,1),(c10,1),(c627,1)] (by decide +kernel)
private def c1056 := certify 489245819 2 [(c0,1),(c16,1),(c25,1),(c632,1)] (by decide +kernel)
private def c1057 := certify 532235131 2 [(c0,1),(c1,1),(c2,1),(c3,1),(c23,1),(c600,1)] (by decide +kernel)
private def c1058 := certify 612928711 13 [(c0,1),(c1,2),(c2,1),(c6,1),(c819,1)] (by decide +kernel)
private def c1059 := certify 616318177 5 [(c0,5),(c1,1),(c11,1),(c38,1),(c162,1)] (by decide +kernel)
private def c1060 := certify 631568963 2 [(c0,1),(c193,1),(c776,1)] (by decide +kernel)
private def c1061 := certify 715827883 5 [(c0,1),(c1,1),(c3,1),(c4,1),(c10,1),(c35,1),(c66,1)] (by decide +kernel)
private def c1062 := certify 736435939 2 [(c0,1),(c1,1),(c3,1),(c10,1),(c11,1),(c533,1)] (by decide +kernel)
private def c1063 := certify 774986567 5 [(c0,1),(c211,1),(c784,1)] (by decide +kernel)
private def c1064 := certify 826632619 3 [(c0,1),(c1,1),(c3,1),(c217,1),(c505,1)] (by decide +kernel)
private def c1065 := certify 852133201 17 [(c0,4),(c1,1),(c2,2),(c36,1),(c353,1)] (by decide +kernel)
private def c1066 := certify 917087137 5 [(c0,5),(c1,1),(c3,2),(c7,1),(c10,1),(c66,1)] (by decide +kernel)
private def c1067 := certify 947723521 7 [(c0,8),(c1,1),(c2,1),(c779,1)] (by decide +kernel)
private def c1068 := certify 1001523179 2 [(c0,1),(c8,1),(c9,1),(c11,1),(c26,1),(c44,1)] (by decide +kernel)
private def c1069 := certify 1052249503 3 [(c0,1),(c1,1),(c12,1),(c929,1)] (by decide +kernel)
private def c1070 := certify 1098372973 5 [(c0,2),(c1,1),(c11,1),(c903,1)] (by decide +kernel)
private def c1071 := certify 1120161073 7 [(c0,4),(c1,1),(c989,1)] (by decide +kernel)
private def c1072 := certify 1315914679 3 [(c0,1),(c1,2),(c5,1),(c941,1)] (by decide +kernel)
private def c1073 := certify 1402711151 7 [(c0,1),(c2,2),(c9,1),(c27,1),(c455,1)] (by decide +kernel)
private def c1074 := certify 1579264051 2 [(c0,1),(c1,1),(c2,2),(c3,1),(c5,1),(c30,1),(c149,1)] (by decide +kernel)
private def c1075 := certify 1591755239 7 [(c0,1),(c304,1),(c787,1)] (by decide +kernel)
private def c1076 := certify 1659529691 2 [(c0,1),(c2,1),(c3,1),(c5,1),(c893,1)] (by decide +kernel)
private def c1077 := certify 1824179209 7 [(c0,3),(c1,1),(c7,2),(c63,1),(c122,1)] (by decide +kernel)
private def c1078 := certify 1884103651 15 [(c0,1),(c1,2),(c2,2),(c4,1),(c5,1),(c7,1),(c8,1),(c18,1)] (by decide +kernel)
private def c1079 := certify 2015036747 2 [(c0,1),(c215,1),(c852,1)] (by decide +kernel)
private def c1080 := certify 2147483647 7 [(c0,1),(c1,2),(c3,1),(c4,1),(c10,1),(c35,1),(c66,1)] (by decide +kernel)
private def c1081 := certify 2241985373 3 [(c0,2),(c4,1),(c1008,1)] (by decide +kernel)
private def c1082 := certify 2413941289 34 [(c0,3),(c1,1),(c4,2),(c17,1),(c512,1)] (by decide +kernel)
private def c1083 := certify 2423036149 10 [(c0,2),(c1,1),(c5,3),(c20,1),(c188,1)] (by decide +kernel)
private def c1084 := certify 2529282293 2 [(c0,2),(c12,1),(c108,1),(c594,1)] (by decide +kernel)
private def c1085 := certify 2534364967 3 [(c0,1),(c1,1),(c3,2),(c959,1)] (by decide +kernel)
private def c1086 := certify 2550183799 11 [(c0,1),(c1,1),(c22,2),(c26,1),(c108,1)] (by decide +kernel)
private def c1087 := certify 2664097031 7 [(c0,1),(c2,1),(c3,1),(c6,1),(c97,1),(c347,1)] (by decide +kernel)
private def c1088 := certify 2767631689 29 [(c0,3),(c1,2),(c6,1),(c19,1),(c614,1)] (by decide +kernel)
private def c1089 := certify 2805422303 5 [(c0,1),(c1073,1)] (by decide +kernel)
private def c1090 := certify 3158528101 2 [(c0,2),(c1,1),(c2,2),(c3,1),(c5,1),(c30,1),(c149,1)] (by decide +kernel)
private def c1091 := certify 3319059383 5 [(c0,1),(c1076,1)] (by decide +kernel)
private def c1092 := certify 3770202641 11 [(c0,4),(c2,1),(c10,1),(c33,1),(c484,1)] (by decide +kernel)
private def c1093 := certify 3892029553 5 [(c0,4),(c1,2),(c24,1),(c790,1)] (by decide +kernel)
private def c1094 := certify 4649919401 3 [(c0,3),(c2,2),(c3,1),(c7,1),(c10,1),(c380,1)] (by decide +kernel)
private def c1095 := certify 4791528307 2 [(c0,1),(c1,2),(c9,1),(c98,1),(c553,1)] (by decide +kernel)
private def c1096 := certify 5518906747 2 [(c0,1),(c1,1),(c485,1),(c692,1)] (by decide +kernel)
private def c1097 := certify 6296415907 3 [(c0,1),(c1,1),(c4,1),(c30,1),(c860,1)] (by decide +kernel)
private def c1098 := certify 6360469891 14 [(c0,1),(c1,1),(c2,1),(c1036,1)] (by decide +kernel)
private def c1099 := certify 6960427883 2 [(c0,1),(c506,1),(c788,1)] (by decide +kernel)
private def c1100 := certify 8831418697 15 [(c0,3),(c1,2),(c12,1),(c915,1)] (by decide +kernel)
private def c1101 := certify 9097007813 2 [(c0,2),(c11,1),(c18,1),(c870,1)] (by decide +kernel)
private def c1102 := certify 13189469017 5 [(c0,3),(c1,1),(c21,1),(c951,1)] (by decide +kernel)
private def c1103 := certify 16148168401 22 [(c0,4),(c1,1),(c2,2),(c3,1),(c5,1),(c7,1),(c13,1),(c41,1)] (by decide +kernel)
private def c1104 := certify 17138182843 2 [(c0,1),(c1,2),(c4,1),(c51,1),(c807,1)] (by decide +kernel)
private def c1105 := certify 17189128703 5 [(c0,1),(c11,1),(c1042,1)] (by decide +kernel)
private def c1106 := certify 17628825439 6 [(c0,1),(c1,2),(c3,1),(c64,1),(c827,1)] (by decide +kernel)
private def c1107 := certify 19707683773 5 [(c0,2),(c1,1),(c3,3),(c6,1),(c793,1)] (by decide +kernel)
private def c1108 := certify 19914356299 2 [(c0,1),(c1,1),(c1091,1)] (by decide +kernel)
private def c1109 := certify 20073052121 3 [(c0,3),(c2,1),(c4,1),(c35,1),(c802,1)] (by decide +kernel)
private def c1110 := certify 21526816037 2 [(c0,2),(c4,1),(c1056,1)] (by decide +kernel)
private def c1111 := certify 23897227559 7 [(c0,1),(c15,1),(c1040,1)] (by decide +kernel)
private def c1112 := certify 24721057583 5 [(c0,1),(c5,1),(c391,1),(c745,1)] (by decide +kernel)
private def c1113 := certify 24887321029 2 [(c0,2),(c1,2),(c8,1),(c26,1),(c797,1)] (by decide +kernel)
private def c1114 := certify 25733411527 3 [(c0,1),(c1,1),(c144,1),(c932,1)] (by decide +kernel)
private def c1115 := certify 30327152671 3 [(c0,1),(c1,2),(c2,1),(c7,1),(c978,1)] (by decide +kernel)
private def c1116 := certify 33057806959 3 [(c0,1),(c1,2),(c4,1),(c133,1),(c768,1)] (by decide +kernel)
private def c1117 := certify 35532364099 10 [(c0,1),(c1,1),(c3,1),(c4,1),(c49,1),(c55,1),(c189,1)] (by decide +kernel)
private def c1118 := certify 38316421229 2 [(c0,2),(c10,1),(c18,1),(c931,1)] (by decide +kernel)
private def c1119 := certify 46616380229 2 [(c0,2),(c4,1),(c376,1),(c760,1)] (by decide +kernel)
private def c1120 := certify 60726444167 5 [(c0,1),(c36,1),(c1032,1)] (by decide +kernel)
private def c1121 := certify 67259561191 3 [(c0,1),(c1,1),(c2,1),(c1081,1)] (by decide +kernel)
private def c1122 := certify 69083079889 7 [(c0,4),(c1,1),(c10,1),(c12,1),(c37,1),(c408,1)] (by decide +kernel)
private def c1123 := certify 71925114571 2 [(c0,1),(c1,1),(c2,1),(c603,1),(c686,1)] (by decide +kernel)
private def c1124 := certify 76470595013 3 [(c0,2),(c3,2),(c40,1),(c895,1)] (by decide +kernel)
private def c1125 := certify 77158673929 11 [(c0,3),(c1,3),(c3,1),(c20,1),(c856,1)] (by decide +kernel)
private def c1126 := certify 86950696619 2 [(c0,1),(c12,2),(c38,1),(c53,1),(c112,1)] (by decide +kernel)
private def c1127 := certify 88114244437 2 [(c0,2),(c1,2),(c156,1),(c904,1)] (by decide +kernel)
private def c1128 := certify 100742654513 3 [(c0,4),(c1097,1)] (by decide +kernel)
private def c1129 := certify 101767518257 3 [(c0,4),(c1098,1)] (by decide +kernel)
private def c1130 := certify 105970609757 2 [(c0,2),(c4,1),(c92,1),(c100,1),(c455,1)] (by decide +kernel)
private def c1131 := certify 122078169439 3 [(c0,1),(c1,1),(c26,1),(c161,1),(c759,1)] (by decide +kernel)
private def c1132 := certify 138166159777 5 [(c0,5),(c1,1),(c10,1),(c12,1),(c37,1),(c408,1)] (by decide +kernel)
private def c1133 := certify 151871210317 2 [(c0,2),(c1,2),(c3,1),(c13,1),(c972,1)] (by decide +kernel)
private def c1134 := certify 155907370639 3 [(c0,1),(c1,2),(c20,1),(c206,1),(c689,1)] (by decide +kernel)
private def c1135 := certify 201485309027 2 [(c0,1),(c1128,1)] (by decide +kernel)
private def c1136 := certify 231017337191 7 [(c0,1),(c2,1),(c56,1),(c1018,1)] (by decide +kernel)
private def c1137 := certify 238972275589 2 [(c0,2),(c1,1),(c1108,1)] (by decide +kernel)
private def c1138 := certify 239457200369 3 [(c0,4),(c530,1),(c873,1)] (by decide +kernel)
private def c1139 := certify 252997352221 2 [(c0,2),(c1,1),(c2,1),(c69,1),(c128,1),(c544,1)] (by decide +kernel)
private def c1140 := certify 287031976739 2 [(c0,1),(c5,1),(c555,1),(c844,1)] (by decide +kernel)
private def c1141 := certify 332207361361 13 [(c0,4),(c1,2),(c2,1),(c3,1),(c8,1),(c61,1),(c462,1)] (by decide +kernel)
private def c1142 := certify 336650676361 17 [(c0,3),(c1,1),(c2,1),(c1089,1)] (by decide +kernel)
private def c1143 := certify 363006768169 13 [(c0,3),(c1,2),(c4,1),(c6,1),(c995,1)] (by decide +kernel)
private def c1144 := certify 383165786209 7 [(c0,5),(c1,1),(c15,1),(c99,1),(c733,1)] (by decide +kernel)
private def c1145 := certify 416762460607 3 [(c0,1),(c1,1),(c30,1),(c34,1),(c921,1)] (by decide +kernel)
private def c1146 := certify 493649414941 6 [(c0,2),(c1,1),(c2,1),(c4,1),(c507,1),(c659,1)] (by decide +kernel)
private def c1147 := certify 559969309579 2 [(c0,1),(c1,1),(c3,1),(c74,1),(c997,1)] (by decide +kernel)
private def c1148 := certify 761838257287 3 [(c0,1),(c1,2),(c9,1),(c18,1),(c285,1),(c442,1)] (by decide +kernel)
private def c1149 := certify 1113491139767 5 [(c0,1),(c21,1),(c139,1),(c958,1)] (by decide +kernel)
private def c1150 := certify 1218999046943 5 [(c0,1),(c18,1),(c1101,1)] (by decide +kernel)
private def c1151 := certify 1450284288181 2 [(c0,2),(c1,1),(c2,1),(c3,1),(c5,1),(c245,1),(c730,1)] (by decide +kernel)
private def c1152 := certify 1654058017289 3 [(c0,3),(c36,1),(c376,1),(c775,1)] (by decide +kernel)
private def c1153 := certify 1915657602953 3 [(c0,3),(c1138,1)] (by decide +kernel)
private def c1154 := certify 2141993519227 2 [(c0,1),(c1,2),(c4,1),(c6,1),(c19,1),(c25,1),(c700,1)] (by decide +kernel)
private def c1155 := certify 2350465384051 2 [(c0,1),(c1,2),(c2,2),(c3,1),(c6,1),(c1001,1)] (by decide +kernel)
private def c1156 := certify 4291501886467 2 [(c0,1),(c1,1),(c8,1),(c343,1),(c954,1)] (by decide +kernel)
private def c1157 := certify 4363953127297 5 [(c0,7),(c1,1),(c3,2),(c30,1),(c67,1),(c375,1)] (by decide +kernel)
private def c1158 := certify 4432676798593 5 [(c0,7),(c1,2),(c3,2),(c13,1),(c67,1),(c375,1)] (by decide +kernel)
private def c1159 := certify 4534166740403 2 [(c0,1),(c5,1),(c7,1),(c538,1),(c837,1)] (by decide +kernel)
private def c1160 := certify 4981857697937 5 [(c0,4),(c3,2),(c30,1),(c67,1),(c739,1)] (by decide +kernel)
private def c1161 := certify 5091715167131 2 [(c0,1),(c2,1),(c6,1),(c8,1),(c16,1),(c985,1)] (by decide +kernel)
private def c1162 := certify 5191723315841 3 [(c0,7),(c2,1),(c621,1),(c772,1)] (by decide +kernel)
private def c1163 := certify 5951078157293 2 [(c0,2),(c220,1),(c388,1),(c746,1)] (by decide +kernel)
private def c1164 := certify 8646426273071 11 [(c0,1),(c2,1),(c8,1),(c703,1),(c820,1)] (by decide +kernel)
private def c1165 := certify 9857737155463 5 [(c0,1),(c1,1),(c3,1),(c9,1),(c11,1),(c342,1),(c656,1)] (by decide +kernel)
private def c1166 := certify 13528921548413 2 [(c0,2),(c7,1),(c20,1),(c237,1),(c882,1)] (by decide +kernel)
private def c1167 := certify 13952598148481 3 [(c0,7),(c2,1),(c19,1),(c1047,1)] (by decide +kernel)
private def c1168 := certify 18158209813151 11 [(c0,1),(c2,2),(c4,1),(c10,1),(c27,1),(c31,1),(c683,1)] (by decide +kernel)
private def c1169 := certify 22053551361011 2 [(c0,1),(c2,1),(c5,1),(c12,1),(c76,1),(c96,1),(c569,1)] (by decide +kernel)
private def c1170 := certify 22937536978351 6 [(c0,1),(c1,1),(c2,2),(c8,1),(c39,1),(c110,1),(c668,1)] (by decide +kernel)
private def c1171 := certify 27199283894527 3 [(c0,1),(c1,1),(c20,1),(c764,1),(c801,1)] (by decide +kernel)
private def c1172 := certify 28059810762433 5 [(c0,6),(c1,1),(c12,1),(c15,1),(c1016,1)] (by decide +kernel)
private def c1173 := certify 30095327148937 15 [(c0,3),(c1,1),(c3,1),(c95,1),(c1050,1)] (by decide +kernel)
private def c1174 := certify 31280679788951 13 [(c0,1),(c2,2),(c54,1),(c306,1),(c862,1)] (by decide +kernel)
private def c1175 := certify 31479823396757 2 [(c0,2),(c3,2),(c8,1),(c236,1),(c923,1)] (by decide +kernel)
private def c1176 := certify 44744924731301 2 [(c0,2),(c2,2),(c279,1),(c1031,1)] (by decide +kernel)
private def c1177 := certify 46409097221791 6 [(c0,1),(c1,1),(c2,1),(c8,1),(c1121,1)] (by decide +kernel)
private def c1178 := certify 46674055698701 2 [(c0,2),(c2,2),(c7,1),(c92,1),(c1007,1)] (by decide +kernel)
private def c1179 := certify 67454844338671 11 [(c0,1),(c1,1),(c2,1),(c774,1),(c960,1)] (by decide +kernel)
private def c1180 := certify 79932484779751 6 [(c0,1),(c1,4),(c2,3),(c78,1),(c962,1)] (by decide +kernel)
private def c1181 := certify 86441846292623 5 [(c0,1),(c16,1),(c848,1),(c876,1)] (by decide +kernel)
private def c1182 := certify 92818194443581 7 [(c0,2),(c1,1),(c2,1),(c8,1),(c1121,1)] (by decide +kernel)
private def c1183 := certify 94803416684681 3 [(c0,3),(c2,1),(c4,1),(c7,1),(c17,1),(c303,1),(c667,1)] (by decide +kernel)
private def c1184 := certify 114282372716711 11 [(c0,1),(c2,1),(c4,1),(c8,1),(c9,1),(c12,1),(c38,1),(c770,1)] (by decide +kernel)
private def c1185 := certify 145295143558111 7 [(c0,1),(c1,2),(c2,1),(c3,2),(c5,1),(c1085,1)] (by decide +kernel)
private def c1186 := certify 192499963465541 11 [(c0,2),(c2,1),(c909,1),(c920,1)] (by decide +kernel)
private def c1187 := certify 242099935645987 3 [(c0,1),(c1,2),(c4,1),(c6,1),(c1123,1)] (by decide +kernel)
private def c1188 := certify 345767385170491 7 [(c0,1),(c1,1),(c2,1),(c8,1),(c46,1),(c329,1),(c843,1)] (by decide +kernel)
private def c1189 := certify 560088668384411 2 [(c0,1),(c2,1),(c4,1),(c1161,1)] (by decide +kernel)
private def c1190 := certify 620311069270591 15 [(c0,1),(c1,1),(c2,1),(c393,1),(c647,1),(c675,1)] (by decide +kernel)
private def c1191 := certify 875578383354743 5 [(c0,1),(c13,1),(c17,1),(c34,1),(c1071,1)] (by decide +kernel)
private def c1192 := certify 1085119406996831 13 [(c0,1),(c2,1),(c454,1),(c554,1),(c854,1)] (by decide +kernel)
private def c1193 := certify 1512348937147247 5 [(c0,1),(c4,1),(c7,1),(c270,1),(c1075,1)] (by decide +kernel)
private def c1194 := certify 1587855697992791 13 [(c0,1),(c2,1),(c11,1),(c1156,1)] (by decide +kernel)
private def c1195 := certify 2134387368610417 11 [(c0,4),(c1,3),(c36,1),(c45,1),(c1027,1)] (by decide +kernel)
private def c1196 := certify 2646507710984041 13 [(c0,3),(c1,3),(c2,1),(c8,1),(c24,1),(c1070,1)] (by decide +kernel)
private def c1197 := certify 6971617904258551 6 [(c0,1),(c1,1),(c2,2),(c22,1),(c1147,1)] (by decide +kernel)
private def c1198 := certify 7361031152998637 2 [(c0,2),(c472,1),(c546,1),(c965,1)] (by decide +kernel)
private def c1199 := certify 13194317913029593 10 [(c0,3),(c1,1),(c12,1),(c15,1),(c1139,1)] (by decide +kernel)
private def c1200 := certify 19532149325942959 3 [(c0,1),(c1,2),(c1192,1)] (by decide +kernel)
private def c1201 := certify 23505087377168227 2 [(c0,1),(c1,2),(c664,1),(c1110,1)] (by decide +kernel)
private def c1202 := certify 30158036421369821 3 [(c0,2),(c2,1),(c186,1),(c1150,1)] (by decide +kernel)
private def c1203 := certify 39064298651885917 2 [(c0,2),(c1,2),(c1192,1)] (by decide +kernel)
private def c1204 := certify 83104368225242671 12 [(c0,1),(c1,2),(c2,1),(c310,1),(c1140,1)] (by decide +kernel)
private def c1205 := certify 177722253954175633 5 [(c0,4),(c1,1),(c5,1),(c12,1),(c59,1),(c1112,1)] (by decide +kernel)
private def c1206 := certify 194855669820391429 2 [(c0,2),(c1,2),(c45,1),(c1171,1)] (by decide +kernel)
private def c1207 := certify 581283643249112959 6 [(c0,1),(c1,2),(c3,1),(c4,1),(c10,1),(c1166,1)] (by decide +kernel)
private def c1208 := certify 625552508473588471 3 [(c0,1),(c1,1),(c2,1),(c10,1),(c18,1),(c817,1),(c993,1)] (by decide +kernel)
private def c1209 := certify 1661126041959455923 2 [(c0,1),(c1,1),(c29,1),(c338,1),(c470,1),(c1013,1)] (by decide +kernel)
private def c1210 := certify 3011347479614249131 11 [(c0,1),(c1,1),(c2,1),(c7,1),(c662,1),(c1127,1)] (by decide +kernel)
private def c1211 := certify 4279136131753239833 3 [(c0,3),(c982,1),(c1113,1)] (by decide +kernel)
private def c1212 := certify 5326451570781763883 2 [(c0,1),(c699,1),(c1173,1)] (by decide +kernel)
private def c1213 := certify 9686777657729549057 3 [(c0,8),(c17,1),(c1190,1)] (by decide +kernel)
private def c1214 := certify 11714054676297299701 2 [(c0,2),(c1,1),(c2,2),(c4,1),(c6,1),(c28,1),(c1153,1)] (by decide +kernel)
private def c1215 := certify 15493068035006290427 2 [(c0,1),(c47,1),(c403,1),(c1162,1)] (by decide +kernel)
private def c1216 := certify 18446744069414584321 7 [(c0,32),(c1,1),(c2,1),(c6,1),(c54,1),(c669,1)] (by decide +kernel)
private def c1217 := certify 22032264439663657187 2 [(c0,1),(c3,1),(c67,1),(c75,1),(c913,1),(c928,1)] (by decide +kernel)
private def c1218 := certify 59876638471663997639 13 [(c0,1),(c1052,1),(c1124,1)] (by decide +kernel)
private def c1219 := certify 85674139013047290421 2 [(c0,2),(c1,1),(c2,1),(c4,1),(c5,2),(c58,1),(c214,1),(c467,1),(c756,1)] (by decide +kernel)
private def c1220 := certify 1141629180401976895873 5 [(c0,7),(c1,2),(c10,1),(c107,1),(c815,1),(c1025,1)] (by decide +kernel)
private def c1221 := certify 1437039323319935943337 5 [(c0,3),(c1,1),(c1218,1)] (by decide +kernel)
private def c1222 := certify 1953272766780718501831 3 [(c0,1),(c1,1),(c2,1),(c26,1),(c789,1),(c1155,1)] (by decide +kernel)
private def c1223 := certify 3976656429941438590393 5 [(c0,3),(c1,1),(c26,1),(c34,1),(c358,1),(c680,1),(c996,1)] (by decide +kernel)
private def c1224 := certify 5140569435814200438091 2 [(c0,1),(c1,2),(c2,1),(c1024,1),(c1145,1)] (by decide +kernel)
private def c1225 := certify 10873695808746458856101 2 [(c0,2),(c2,2),(c537,1),(c518,1),(c693,1),(c944,1)] (by decide +kernel)
private def c1226 := certify 11759268103871837946499 2 [(c0,1),(c1,4),(c690,1),(c1191,1)] (by decide +kernel)
private def c1227 := certify 14780386905396001067359 6 [(c0,1),(c1,2),(c15,1),(c1215,1)] (by decide +kernel)
private def c1228 := certify 201487636602438195784363 3 [(c0,1),(c1,1),(c3,1),(c21,1),(c295,1),(c436,1),(c721,1),(c987,1)] (by decide +kernel)
private def c1229 := certify 298155615151735514647163 2 [(c0,1),(c5,1),(c7,1),(c696,1),(c1197,1)] (by decide +kernel)
private def c1230 := certify 3930642404161115957412877 5 [(c0,2),(c1,2),(c19,1),(c859,1),(c874,1),(c1079,1)] (by decide +kernel)
private def c1231 := certify 4114641232003272535381657 10 [(c0,3),(c1,1),(c3,1),(c39,1),(c879,1),(c1184,1)] (by decide +kernel)
private def c1232 := certify 5346950541323960232319657 5 [(c0,3),(c1,1),(c3,1),(c4,1),(c5,1),(c7,1),(c1214,1)] (by decide +kernel)
private def c1233 := certify 40122362455616221971122353 13 [(c0,4),(c1,1),(c3,1),(c30,1),(c61,1),(c180,1),(c377,1),(c1146,1)] (by decide +kernel)
private def c1234 := certify 7248808599285760001152755641 6 [(c0,3),(c2,1),(c6,1),(c11,1),(c65,1),(c126,1),(c163,1),(c981,1),(c1011,1)] (by decide +kernel)
private def c1235 := certify 10251340779834444700957776169 7 [(c0,3),(c1,1),(c26,1),(c138,1),(c766,1),(c1201,1)] (by decide +kernel)
private def c1236 := certify 21465522331181621122125609701 2 [(c0,2),(c2,2),(c24,1),(c395,1),(c1069,1),(c1142,1)] (by decide +kernel)
private def c1237 := certify 84115747449047881488635567801 3 [(c0,3),(c2,2),(c27,1),(c1230,1)] (by decide +kernel)
private def c1238 := certify 134304196845099262572814573351 29 [(c0,1),(c1,2),(c2,2),(c3,1),(c4,1),(c5,1),(c1229,1)] (by decide +kernel)
private def c1239 := certify 180442244586967378942555625699 2 [(c0,1),(c5,2),(c7,1),(c239,1),(c1227,1)] (by decide +kernel)
private def c1240 := certify 255526907582383435705366133939 2 [(c0,1),(c1102,1),(c1213,1)] (by decide +kernel)
private def c1241 := certify 87449423397425857942678833145441 29 [(c0,5),(c1,1),(c2,1),(c5,1),(c18,1),(c218,1),(c336,1),(c529,1),(c890,1),(c1072,1)] (by decide +kernel)
private def c1242 := certify 162259276829213363391578010288127 3 [(c0,1),(c1,1),(c27,1),(c398,1),(c677,1),(c980,1),(c1172,1)] (by decide +kernel)
private def c1243 := certify 163537220852725398851434325720959 3 [(c0,1),(c1,4),(c3,1),(c7,1),(c8,1),(c20,1),(c783,1),(c1017,1),(c1136,1)] (by decide +kernel)
private def c1244 := certify 4982397651178256151338302204762057 5 [(c0,3),(c1,1),(c3,1),(c4,1),(c55,1),(c1235,1)] (by decide +kernel)
private def c1245 := certify 10350794431055162386718619237468234569 3 [(c0,3),(c11,1),(c31,1),(c1015,1),(c1231,1)] (by decide +kernel)
private def c1246 := certify 170141183460469231731687303715884105727 43 [(c0,1),(c1,3),(c3,2),(c7,1),(c13,1),(c20,1),(c30,1),(c67,1),(c375,1),(c851,1),(c702,1),(c1125,1)] (by decide +kernel)
private def c1247 := certify 7521737478732572053581227840017636545169 19 [(c0,4),(c1,1),(c6,1),(c26,1),(c731,1),(c1012,1),(c1225,1)] (by decide +kernel)
private def c1248 := certify 29829837832181490442678604305812844945041649 29 [(c0,4),(c1,1),(c902,1),(c828,1),(c1130,1),(c1212,1)] (by decide +kernel)
private def c1249 := certify 192885174091227010763880464843388499197750316600779431 13 [(c0,1),(c2,1),(c460,1),(c1060,1),(c1106,1),(c1239,1)] (by decide +kernel)
private def c1250 := certify 396645227028138890415611220710757921643910743103031701971222447 3 [(c0,1),(c1,2),(c5,1),(c23,1),(c61,1),(c67,1),(c1249,1)] (by decide +kernel)

private def certifiedTargets : List Certified := [
  [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39],
  [c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80],
  [c81,c82,c83,c84,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c97,c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c120,c121,c123,c124],
  [c125,c126,c127,c128,c130,c131,c132,c133,c134,c135,c137,c138,c139,c141,c142,c143,c145,c148,c149,c151,c153,c154,c155,c156,c157,c158,c159,c162,c165,c166,c167,c168,c169,c171,c172,c173,c174,c176,c178,c181],
  [c182,c183,c187,c189,c190,c193,c194,c195,c197,c198,c204,c208,c210,c212,c213,c214,c217,c221,c223,c224,c225,c226,c227,c229,c230,c231,c232,c233,c234,c235,c237,c238,c241,c242,c245,c246,c248,c253,c255,c258],
  [c260,c261,c262,c264,c265,c266,c267,c268,c269,c271,c272,c274,c276,c277,c278,c280,c282,c284,c285,c286,c287,c288,c289,c290,c293,c294,c295,c296,c297,c298,c300,c301,c304,c305,c306,c307,c308,c311,c312,c313],
  [c315,c316,c317,c321,c322,c323,c324,c325,c327,c328,c330,c332,c333,c334,c335,c337,c340,c341,c345,c348,c349,c350,c352,c354,c355,c357,c359,c360,c361,c364,c367,c368,c369,c371,c373,c374,c375,c376,c379,c381],
  [c382,c384,c385,c386,c389,c392,c394,c396,c397,c399,c400,c402,c404,c407,c411,c415,c416,c417,c419,c424,c425,c428,c430,c432,c434,c436,c437,c439,c440,c443,c446,c448,c449,c451,c452,c456,c457,c463,c466,c467],
  [c468,c469,c472,c473,c475,c478,c480,c483,c486,c488,c491,c492,c493,c495,c497,c502,c503,c507,c509,c511,c513,c514,c515,c516,c519,c520,c521,c522,c523,c524,c525,c528,c532,c534,c535,c536,c540,c541,c542,c545],
  [c548,c550,c552,c556,c557,c560,c564,c565,c566,c567,c568,c571,c572,c574,c575,c576,c577,c578,c579,c581,c582,c583,c585,c586,c592,c593,c595,c596,c597,c598,c599,c601,c602,c605,c607,c608,c609,c610,c611,c613],
  [c615,c618,c620,c622,c623,c625,c626,c630,c631,c633,c636,c639,c641,c642,c643,c644,c646,c649,c653,c654,c657,c658,c663,c666,c669,c670,c671,c673,c674,c676,c678,c682,c685,c687,c688,c691,c694,c695,c697,c700],
  [c702,c705,c706,c707,c708,c709,c710,c711,c712,c713,c714,c715,c716,c721,c722,c723,c724,c727,c728,c732,c734,c735,c736,c737,c738,c740,c741,c743,c744,c747,c748,c749,c751,c753,c754,c761,c763,c765,c771,c773],
  [c777,c778,c780,c782,c785,c791,c792,c796,c798,c799,c800,c804,c805,c808,c809,c810,c812,c813,c814,c816,c818,c822,c824,c825,c826,c831,c833,c834,c835,c836,c838,c839,c840,c841,c842,c846,c847,c849,c850,c851],
  [c853,c855,c857,c858,c861,c863,c865,c866,c868,c869,c871,c872,c877,c878,c880,c881,c883,c884,c885,c886,c888,c889,c891,c892,c894,c896,c897,c899,c901,c905,c906,c907,c908,c910,c912,c914,c916,c917,c918,c919],
  [c922,c924,c926,c927,c930,c933,c934,c935,c936,c938,c942,c946,c947,c948,c949,c950,c952,c953,c955,c961,c963,c964,c966,c967,c968,c969,c970,c971,c973,c974,c975,c977,c979,c983,c986,c987,c988,c990,c991,c992],
  [c994,c998,c1000,c1004,c1005,c1006,c1009,c1010,c1014,c1019,c1020,c1021,c1022,c1023,c1026,c1028,c1029,c1033,c1034,c1035,c1037,c1038,c1039,c1041,c1043,c1044,c1045,c1046,c1048,c1049,c1051,c1053,c1054,c1055,c1057,c1058,c1059,c1061,c1062,c1063],
  [c1064,c1065,c1066,c1067,c1068,c1074,c1077,c1078,c1080,c1082,c1083,c1084,c1086,c1087,c1088,c1090,c1092,c1093,c1094,c1095,c1096,c1099,c1100,c1103,c1104,c1105,c1107,c1109,c1111,c1114,c1115,c1116,c1117,c1118,c1119,c1120,c1122,c1126,c1129,c1131],
  [c1132,c1133,c1134,c1135,c1137,c1141,c1143,c1144,c1148,c1149,c1151,c1152,c1154,c1157,c1158,c1159,c1160,c1163,c1164,c1165,c1167,c1168,c1169,c1170,c1174,c1175,c1176,c1177,c1178,c1179,c1180,c1181,c1182,c1183,c1185,c1186,c1187,c1188,c1189,c1193],
  [c1194,c1195,c1196,c1198,c1199,c1200,c1202,c1203,c1204,c1205,c1206,c1207,c1208,c1209,c1210,c1211,c1216,c1217,c1219,c1220,c1221,c1222,c1223,c1224,c1226,c1228,c1232,c1233,c1234,c1236,c1237,c1238,c1240,c1241,c1242,c1243,c1244,c1245,c1246,c1247],
  [c1248,c1250]].flatten


/-- Prime factors in the 63 divisor-sum transitions to the counterexample. -/
def primeTable : List ℕ := certifiedTargets.map Subtype.val

theorem primeTable_prime {p : ℕ} (hp : p ∈ primeTable) : p.Prime := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact q.prop

end OMA.A180710

namespace OMA.A180710
open OMA.S_oeis_a180710

/-- Blocks of 32 keep row lookups small during kernel reduction. -/
private def blocks : List (List ℕ) := [
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131],
  [137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311],
  [313,317,331,337,347,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,449,457,461,463,467,479,487,491,499,503,521,523],
  [541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,661,673,683,691,701,709,719,727,739,743,751,757],
  [761,769,797,809,821,827,829,853,859,883,911,941,953,967,971,983,991,997,1013,1039,1063,1069,1087,1091,1093,1103,1109,1117,1123,1153,1171,1201],
  [1213,1223,1249,1277,1279,1297,1301,1307,1321,1361,1427,1451,1471,1483,1489,1493,1523,1597,1609,1613,1619,1627,1637,1699,1723,1741,1777,1783,1789,1801,1861,1871],
  [1949,1951,2003,2011,2027,2089,2113,2141,2179,2207,2213,2237,2239,2243,2251,2267,2269,2281,2297,2351,2393,2411,2437,2467,2521,2549,2551,2557,2609,2617,2633,2671],
  [2687,2711,2731,2749,2801,2803,2843,2851,2999,3083,3109,3121,3169,3221,3319,3331,3407,3463,3491,3571,3583,3613,3659,3671,3833,3851,3877,3917,3947,4019,4021,4051],
  [4159,4177,4271,4327,4357,4423,4513,4547,4561,4639,4663,4733,4787,4987,5107,5113,5167,5233,5281,5347,5419,5431,5581,5653,5717,5801,5869,5897,5987,6143,6229,6263],
  [6271,6451,6481,6553,6829,6911,7019,7193,7219,7321,7333,7589,7621,7687,7699,7793,8011,8191,8209,8233,8269,8581,8647,8681,8713,8951,8971,9137,9277,9839,9967,10007],
  [10037,10039,10303,10321,10429,10559,10631,10847,11093,11311,11471,11489,11593,11807,11939,12457,12583,13267,13367,13421,13963,13999,14009,14029,14197,14281,14303,14341,14401,14561,14621,14951],
  [15241,15391,15607,15797,16189,16381,16493,16651,17293,17351,17509,17707,18041,18427,19501,19531,20441,20857,20887,21149,21221,21467,21491,21803,21841,21997,22111,22129,22247,22901,23059,23311],
  [24571,25579,26417,26839,27067,28057,28393,28729,29191,29581,29989,30211,30781,30941,31051,31723,32377,34511,35081,35591,36389,36809,36821,39233,40519,41333,41761,43691,44171,44257,44371,45319],
  [48479,49477,49939,51157,54133,55897,60041,61561,65537,66463,66739,67927,68041,69191,70841,73471,78233,82567,82657,82939,85817,86371,87211,88741,92737,99257,99439,99877,100801,101917,102673,104281],
  [105751,106681,107671,110563,112303,121369,122891,122921,123121,129733,131713,138793,139537,139921,141311,145949,147073,152041,153649,154543,154823,160967,165313,169553,174763,176207,178481,197759,203659,211501,228479,235751],
  [246241,246497,248749,252283,262657,279073,279593,290657,292561,293459,297931,335021,346939,363889,368089,375787,384773,389381,390001,391151,398581,423001,430697,441169,442151,492103,519499,524287,545747,547889,579281,581173],
  [583367,599479,613279,639083,640333,642517,647753,649657,672827,693877,726157,732541,778397,797161,830279,858001,889453,898423,920753,930481,1207027,1212847,1270657,1307261,1320901,1358143,1401943,1416223,1522201,1609669,1772893,1806113],
  [2024111,2188993,2212471,2277823,2384579,2526913,2556331,2563199,2641801,2796203,2829011,2908363,3144457,3350209,3499999,3500201,3778681,3887047,3981071,4036961,4404047,5112661,5229043,5283601,5310467,5336717,5651519,6218099,6359203,6491257,6662063,6700417],
  [6965099,6999997,7450297,9384251,10107277,10567201,10746341,11687129,12207031,12626857,13097927,13264529,14102411,14972003,15790321,17235157,18973369,21523361,22253377,22366891,22996651,24446573,25253713,25646167,25781083,36821797,40022509,48037081,48460723,48544121,56409643,56737873],
  [62060021,88009573,93853931,96656723,97509721,111155699,148665541,160465489,164511353,193707721,195019441,202029703,212885833,218834597,221982763,228511817,235989769,259462303,275658839,276763169,308761441,353803193,388178491,407865361,420778751,466344409,532235131,612928711,616318177,715827883,736435939,774986567],
  [826632619,852133201,917087137,947723521,1001523179,1579264051,1824179209,1884103651,2147483647,2413941289,2423036149,2529282293,2550183799,2664097031,2767631689,3158528101,3770202641,3892029553,4649919401,4791528307,5518906747,6960427883,8831418697,16148168401,17138182843,17189128703,19707683773,20073052121,23897227559,25733411527,30327152671,33057806959],
  [35532364099,38316421229,46616380229,60726444167,69083079889,86950696619,101767518257,122078169439,138166159777,151871210317,155907370639,201485309027,238972275589,332207361361,363006768169,383165786209,761838257287,1113491139767,1450284288181,1654058017289,2141993519227,4363953127297,4432676798593,4534166740403,4981857697937,5951078157293,8646426273071,9857737155463,13952598148481,18158209813151,22053551361011,22937536978351],
  [31280679788951,31479823396757,44744924731301,46409097221791,46674055698701,67454844338671,79932484779751,86441846292623,92818194443581,94803416684681,145295143558111,192499963465541,242099935645987,345767385170491,560088668384411,1512348937147247,1587855697992791,2134387368610417,2646507710984041,7361031152998637,13194317913029593,19532149325942959,30158036421369821,39064298651885917,83104368225242671,177722253954175633,194855669820391429,581283643249112959,625552508473588471,1661126041959455923,3011347479614249131,4279136131753239833],
  [18446744069414584321,22032264439663657187,85674139013047290421,1141629180401976895873,1437039323319935943337,1953272766780718501831,3976656429941438590393,5140569435814200438091,11759268103871837946499,201487636602438195784363,5346950541323960232319657,40122362455616221971122353,7248808599285760001152755641,21465522331181621122125609701,84115747449047881488635567801,134304196845099262572814573351,255526907582383435705366133939,87449423397425857942678833145441,162259276829213363391578010288127,163537220852725398851434325720959,4982397651178256151338302204762057,10350794431055162386718619237468234569,170141183460469231731687303715884105727,7521737478732572053581227840017636545169,29829837832181490442678604305812844945041649,396645227028138890415611220710757921643910743103031701971222447]]

set_option maxRecDepth 8192 in
private theorem flattened_blocks : blocks.flatten = primeTable := by decide +kernel

private def primeAt (i : ℕ) : ℕ :=
  (((blocks[i/32]?).bind fun bs => bs[i%32]?).getD 2)

private theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := by
  unfold primeAt
  cases hb : blocks[i/32]? with
  | none => exact Nat.prime_two
  | some bs =>
    change ((bs[i%32]?).getD 2).Prime
    cases hp : bs[i%32]? with
    | none => exact Nat.prime_two
    | some p =>
      apply primeTable_prime
      rw [← flattened_blocks]
      exact List.mem_flatten.mpr ⟨bs, List.mem_of_getElem? hb, List.mem_of_getElem? hp⟩

/-- A row encodes the prime powers of the argument to the divisor-sum
function using zero-based indices in the certified table of primes. -/
private def decode (r : List (ℕ×ℕ)) : List (ℕ×ℕ) :=
  r.map fun pe => (primeAt pe.1, pe.2)

private theorem decoded_prime (r : List (ℕ×ℕ)) {u : ℕ×ℕ} (h : u ∈ decode r) : u.1.Prime := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
  exact primeAt_prime v.1

private theorem next_term {k x : ℕ} {r : List (ℕ×ℕ)}
    (prev : a (k+1) = x) (fact : 2^(k+1)*x = factorValue (decode r))
    (increasing : ((decode r).map Prod.fst).IsChain (· < ·)) : a (k+2) = sigmaValue (decode r) := by
  rw [a, prev, fact]
  exact sigma_factorValue _ (fun _ h => decoded_prime r h)
    ((List.isChain_iff_pairwise.mp increasing).imp (fun h => ne_of_lt h))

private def row2 : List (ℕ×ℕ) := [
   (0,1)]

set_option maxRecDepth 8192 in
private theorem term2 : a 2 = sigmaValue (decode row2) :=
  next_term (k:=0) (r:=row2) (rfl : a 1 = 1) (by decide +kernel) (by decide +kernel)

private def row3 : List (ℕ×ℕ) := [
   (0,2),(1,1)]

set_option maxRecDepth 8192 in
private theorem term3 : a 3 = sigmaValue (decode row3) :=
  next_term (k:=1) (r:=row3) term2 (by decide +kernel) (by decide +kernel)

private def row4 : List (ℕ×ℕ) := [
   (0,5),(3,1)]

set_option maxRecDepth 8192 in
private theorem term4 : a 4 = sigmaValue (decode row4) :=
  next_term (k:=2) (r:=row4) term3 (by decide +kernel) (by decide +kernel)

private def row5 : List (ℕ×ℕ) := [
   (0,7),(1,2),(3,1)]

set_option maxRecDepth 8192 in
private theorem term5 : a 5 = sigmaValue (decode row5) :=
  next_term (k:=3) (r:=row5) term4 (by decide +kernel) (by decide +kernel)

private def row6 : List (ℕ×ℕ) := [
   (0,8),(1,1),(2,1),(5,1),(6,1)]

set_option maxRecDepth 8192 in
private theorem term6 : a 6 = sigmaValue (decode row6) :=
  next_term (k:=4) (r:=row6) term5 (by decide +kernel) (by decide +kernel)

private def row7 : List (ℕ×ℕ) := [
   (0,11),(1,3),(3,2),(20,1)]

set_option maxRecDepth 8192 in
private theorem term7 : a 7 = sigmaValue (decode row7) :=
  next_term (k:=5) (r:=row7) term6 (by decide +kernel) (by decide +kernel)

private def row8 : List (ℕ×ℕ) := [
   (0,11),(1,3),(2,2),(3,1),(5,1),(7,1),(11,1)]

set_option maxRecDepth 8192 in
private theorem term8 : a 8 = sigmaValue (decode row8) :=
  next_term (k:=6) (r:=row8) term7 (by decide +kernel) (by decide +kernel)

private def row9 : List (ℕ×ℕ) := [
   (0,18),(1,2),(2,3),(3,2),(5,1),(7,1),(10,1)]

set_option maxRecDepth 8192 in
private theorem term9 : a 9 = sigmaValue (decode row9) :=
  next_term (k:=7) (r:=row9) term8 (by decide +kernel) (by decide +kernel)

private def row10 : List (ℕ×ℕ) := [
   (0,19),(1,2),(2,1),(3,1),(5,2),(7,1),(507,1)]

set_option maxRecDepth 8192 in
private theorem term10 : a 10 = sigmaValue (decode row10) :=
  next_term (k:=8) (r:=row10) term9 (by decide +kernel) (by decide +kernel)

private def row11 : List (ℕ×ℕ) := [
   (0,35),(1,3),(2,3),(4,1),(5,1),(10,1),(12,1),(17,1)]

set_option maxRecDepth 8192 in
private theorem term11 : a 11 = sigmaValue (decode row11) :=
  next_term (k:=9) (r:=row11) term10 (by decide +kernel) (by decide +kernel)

private def row12 : List (ℕ×ℕ) := [
   (0,26),(1,6),(2,2),(3,3),(5,2),(7,1),(10,1),(11,1),(20,1),(28,1)]

set_option maxRecDepth 8192 in
private theorem term12 : a 12 = sigmaValue (decode row12) :=
  next_term (k:=10) (r:=row12) term11 (by decide +kernel) (by decide +kernel)

private def row13 : List (ℕ×ℕ) := [
   (0,26),(1,1),(2,4),(3,1),(4,1),(7,1),(10,1),(11,1),(17,1),(20,1),(152,1),(484,1)]

set_option maxRecDepth 8192 in
private theorem term13 : a 13 = sigmaValue (decode row13) :=
  next_term (k:=11) (r:=row13) term12 (by decide +kernel) (by decide +kernel)

private def row14 : List (ℕ×ℕ) := [
   (0,32),(1,1),(2,1),(3,1),(4,2),(7,1),(10,1),(11,1),(19,1),(20,1),(97,1),(334,1),
   (484,1)]

set_option maxRecDepth 8192 in
private theorem term14 : a 14 = sigmaValue (decode row14) :=
  next_term (k:=12) (r:=row14) term13 (by decide +kernel) (by decide +kernel)

private def row15 : List (ℕ×ℕ) := [
   (0,37),(1,4),(2,2),(3,2),(4,1),(7,2),(8,1),(11,1),(23,1),(32,1),(45,1),(334,1),
   (513,1)]

set_option maxRecDepth 8192 in
private theorem term15 : a 15 = sigmaValue (decode row15) :=
  next_term (k:=13) (r:=row15) term14 (by decide +kernel) (by decide +kernel)

private def row16 : List (ℕ×ℕ) := [
   (0,31),(1,9),(2,5),(3,1),(4,2),(7,2),(8,1),(10,1),(30,1),(45,1),(199,1),(472,1),
   (507,1)]

set_option maxRecDepth 8192 in
private theorem term16 : a 16 = sigmaValue (decode row16) :=
  next_term (k:=14) (r:=row16) term15 (by decide +kernel) (by decide +kernel)

private def row17 : List (ℕ×ℕ) := [
   (0,62),(1,7),(2,3),(3,3),(4,2),(6,2),(7,1),(10,1),(17,1),(30,1),(54,1),(411,1),
   (424,1)]

set_option maxRecDepth 8192 in
private theorem term17 : a 17 = sigmaValue (decode row17) :=
  next_term (k:=15) (r:=row17) term16 (by decide +kernel) (by decide +kernel)

private def row18 : List (ℕ×ℕ) := [
   (0,46),(1,5),(2,4),(3,3),(4,2),(5,1),(7,1),(10,1),(12,1),(13,1),(20,1),(30,1),
   (62,1),(66,2),(67,1),(440,1),(519,1)]

set_option maxRecDepth 8192 in
private theorem term18 : a 18 = sigmaValue (decode row18) :=
  next_term (k:=16) (r:=row18) term17 (by decide +kernel) (by decide +kernel)

private def row19 : List (ℕ×ℕ) := [
   (0,48),(1,2),(2,3),(3,6),(4,3),(5,3),(7,1),(8,1),(9,1),(11,1),(19,1),(23,1),
   (90,1),(94,1),(211,1),(262,1),(273,1),(587,1)]

set_option maxRecDepth 8192 in
private theorem term19 : a 19 = sigmaValue (decode row19) :=
  next_term (k:=17) (r:=row19) term18 (by decide +kernel) (by decide +kernel)

private def row20 : List (ℕ×ℕ) := [
   (0,48),(1,12),(2,5),(3,3),(5,2),(6,1),(7,1),(9,2),(11,1),(17,3),(30,1),(221,1),
   (267,1),(504,1),(694,1)]

set_option maxRecDepth 8192 in
private theorem term20 : a 20 = sigmaValue (decode row20) :=
  next_term (k:=18) (r:=row20) term19 (by decide +kernel) (by decide +kernel)

private def row21 : List (ℕ×ℕ) := [
   (0,44),(1,10),(2,3),(3,2),(4,2),(5,1),(6,1),(7,1),(8,1),(10,2),(17,1),(18,1),
   (23,1),(30,1),(55,1),(190,1),(525,1),(683,1),(694,1)]

set_option maxRecDepth 8192 in
private theorem term21 : a 21 = sigmaValue (decode row21) :=
  next_term (k:=19) (r:=row21) term20 (by decide +kernel) (by decide +kernel)

private def row22 : List (ℕ×ℕ) := [
   (0,49),(1,10),(2,2),(3,5),(4,2),(5,1),(6,1),(7,3),(8,1),(10,2),(20,1),(35,1),
   (66,1),(111,1),(249,1),(299,1),(383,1),(500,1),(546,1),(683,1)]

set_option maxRecDepth 8192 in
private theorem term22 : a 22 = sigmaValue (decode row22) :=
  next_term (k:=20) (r:=row22) term21 (by decide +kernel) (by decide +kernel)

private def row23 : List (ℕ×ℕ) := [
   (0,55),(1,10),(2,2),(3,2),(4,2),(6,1),(7,4),(8,2),(10,3),(11,1),(13,1),(14,1),
   (21,1),(22,1),(27,1),(41,1),(53,1),(66,1),(68,1),(106,1),(109,1),(130,1),(189,1),(249,1),
   (255,1),(299,1),(546,1)]

set_option maxRecDepth 8192 in
private theorem term23 : a 23 = sigmaValue (decode row23) :=
  next_term (k:=21) (r:=row23) term22 (by decide +kernel) (by decide +kernel)

private def row24 : List (ℕ×ℕ) := [
   (0,64),(1,17),(2,3),(3,7),(4,2),(5,2),(6,2),(7,4),(8,2),(9,2),(10,1),(11,1),
   (13,2),(15,1),(21,1),(22,1),(26,1),(27,1),(29,1),(30,1),(35,1),(68,1),(130,1),(138,1),
   (146,1),(249,1),(590,1)]

set_option maxRecDepth 8192 in
private theorem term24 : a 24 = sigmaValue (decode row24) :=
  next_term (k:=22) (r:=row24) term23 (by decide +kernel) (by decide +kernel)

private def row25 : List (ℕ×ℕ) := [
   (0,73),(1,17),(2,3),(3,5),(5,6),(7,7),(9,1),(10,1),(11,1),(17,1),(18,1),(21,1),
   (27,1),(35,1),(62,1),(111,1),(127,1),(138,1),(159,1),(169,1),(281,1),(305,1),(714,1)]

set_option maxRecDepth 8192 in
private theorem term25 : a 25 = sigmaValue (decode row25) :=
  next_term (k:=23) (r:=row25) term24 (by decide +kernel) (by decide +kernel)

private def row26 : List (ℕ×ℕ) := [
   (0,86),(1,10),(2,3),(3,2),(4,1),(5,2),(6,2),(7,6),(10,1),(11,1),(13,1),(21,1),
   (41,1),(47,1),(48,1),(73,1),(106,1),(127,1),(141,1),(186,1),(248,1),(566,1),(600,1),(636,1),
   (684,1)]

set_option maxRecDepth 8192 in
private theorem term26 : a 26 = sigmaValue (decode row26) :=
  next_term (k:=24) (r:=row26) term25 (by decide +kernel) (by decide +kernel)

private def row27 : List (ℕ×ℕ) := [
   (0,65),(1,8),(2,3),(3,9),(4,3),(5,2),(7,4),(8,1),(13,1),(17,1),(19,1),(30,1),
   (50,1),(62,1),(73,1),(120,1),(153,1),(197,1),(249,1),(257,1),(430,1),(529,1),(530,1),(535,1),
   (668,1),(699,1)]

set_option maxRecDepth 8192 in
private theorem term27 : a 27 = sigmaValue (decode row27) :=
  next_term (k:=25) (r:=row27) term26 (by decide +kernel) (by decide +kernel)

private def row28 : List (ℕ×ℕ) := [
   (0,77),(1,22),(2,3),(3,2),(4,6),(5,4),(6,2),(7,2),(8,2),(9,1),(10,2),(16,1),
   (17,2),(18,1),(23,1),(27,1),(35,1),(42,1),(59,1),(63,1),(118,2),(127,1),(138,1),(167,1),
   (197,1),(228,1),(317,1),(333,1),(369,1),(452,1),(513,1),(516,1)]

set_option maxRecDepth 8192 in
private theorem term28 : a 28 = sigmaValue (decode row28) :=
  next_term (k:=26) (r:=row28) term27 (by decide +kernel) (by decide +kernel)

private def row29 : List (ℕ×ℕ) := [
   (0,78),(1,23),(2,6),(3,4),(4,1),(5,3),(6,1),(7,4),(12,2),(13,1),(14,2),(21,2),
   (24,1),(28,1),(30,2),(62,1),(66,1),(73,1),(88,1),(199,1),(216,1),(226,1),(294,1),(305,1),
   (324,1),(397,1),(415,1),(426,1),(453,1),(595,1),(644,1)]

set_option maxRecDepth 8192 in
private theorem term29 : a 29 = sigmaValue (decode row29) :=
  next_term (k:=27) (r:=row29) term28 (by decide +kernel) (by decide +kernel)

private def row30 : List (ℕ×ℕ) := [
   (0,81),(1,17),(2,10),(3,10),(4,4),(5,4),(6,2),(7,1),(11,1),(12,1),(13,1),(14,1),
   (15,1),(17,1),(19,1),(20,1),(22,1),(24,1),(26,1),(34,1),(35,1),(42,1),(49,1),(98,1),
   (118,1),(138,1),(184,1),(224,1),(228,1),(276,1),(290,1),(321,1),(367,1),(548,1),(619,1),(689,1)]

set_option maxRecDepth 8192 in
private theorem term30 : a 30 = sigmaValue (decode row30) :=
  next_term (k:=28) (r:=row30) term29 (by decide +kernel) (by decide +kernel)

private def row31 : List (ℕ×ℕ) := [
   (0,98),(1,22),(2,8),(3,8),(4,2),(5,2),(7,6),(8,1),(10,2),(11,2),(22,1),(53,1),
   (54,1),(57,1),(62,1),(81,1),(87,1),(88,1),(127,1),(156,1),(237,1),(245,1),(338,1),(397,1),
   (489,1),(584,1),(598,1),(616,1),(638,1),(662,1)]

set_option maxRecDepth 8192 in
private theorem term31 : a 31 = sigmaValue (decode row31) :=
  next_term (k:=29) (r:=row31) term30 (by decide +kernel) (by decide +kernel)

private def row32 : List (ℕ×ℕ) := [
   (0,74),(1,24),(2,2),(3,7),(4,1),(5,2),(6,1),(7,3),(8,2),(9,1),(10,1),(11,1),
   (13,1),(14,1),(17,1),(18,2),(20,2),(23,1),(33,1),(38,1),(40,1),(42,1),(45,1),(54,1),
   (59,1),(66,1),(73,1),(98,1),(120,1),(128,1),(134,1),(148,1),(315,1),(352,1),(430,1),(466,1),
   (483,1),(513,1),(585,1),(601,1),(644,1),(671,1)]

set_option maxRecDepth 8192 in
private theorem term32 : a 32 = sigmaValue (decode row32) :=
  next_term (k:=30) (r:=row32) term31 (by decide +kernel) (by decide +kernel)

private def row33 : List (ℕ×ℕ) := [
   (0,104),(1,25),(2,16),(3,10),(4,3),(5,2),(6,1),(7,3),(10,6),(13,1),(14,1),(16,1),
   (17,1),(21,1),(22,2),(30,1),(35,1),(36,1),(41,1),(83,1),(106,1),(149,1),(159,1),(176,1),
   (189,2),(199,1),(300,1),(313,1),(333,1),(444,1),(468,1),(476,1),(499,1),(539,1),(548,1),(581,1)]

set_option maxRecDepth 8192 in
private theorem term33 : a 33 = sigmaValue (decode row33) :=
  next_term (k:=31) (r:=row33) term32 (by decide +kernel) (by decide +kernel)

private def row34 : List (ℕ×ℕ) := [
   (0,103),(1,16),(2,7),(3,6),(4,3),(5,2),(6,2),(7,2),(9,1),(10,2),(11,1),(12,1),
   (13,1),(17,2),(19,1),(21,1),(26,1),(27,1),(30,2),(35,1),(41,1),(59,1),(67,1),(71,1),
   (72,1),(78,1),(105,1),(106,1),(156,1),(245,1),(250,1),(289,1),(392,1),(413,1),(449,1),(455,1),
   (465,1),(467,1),(489,1),(500,1),(525,1),(567,1),(633,1),(642,1)]

set_option maxRecDepth 8192 in
private theorem term34 : a 34 = sigmaValue (decode row34) :=
  next_term (k:=32) (r:=row34) term33 (by decide +kernel) (by decide +kernel)

private def row35 : List (ℕ×ℕ) := [
   (0,97),(1,20),(2,8),(3,5),(4,4),(5,8),(6,3),(7,3),(8,1),(9,1),(12,3),(13,1),
   (14,1),(15,1),(17,2),(18,1),(20,1),(23,1),(24,1),(30,1),(33,1),(36,1),(58,1),(59,1),
   (62,1),(64,1),(66,1),(109,1),(125,1),(166,1),(171,1),(179,2),(191,1),(226,1),(267,1),(276,1),
   (292,1),(293,1),(305,1),(379,1),(391,1),(401,1),(500,1),(527,1),(552,1),(574,1),(628,1)]

set_option maxRecDepth 8192 in
private theorem term35 : a 35 = sigmaValue (decode row35) :=
  next_term (k:=33) (r:=row35) term34 (by decide +kernel) (by decide +kernel)

private def row36 : List (ℕ×ℕ) := [
   (0,130),(1,30),(2,10),(3,6),(4,5),(5,5),(6,3),(7,4),(9,3),(10,3),(11,1),(13,2),
   (14,1),(17,1),(18,1),(21,1),(22,1),(24,2),(26,1),(30,1),(33,1),(36,1),(41,1),(55,1),
   (57,1),(67,1),(109,1),(118,2),(122,1),(134,1),(152,1),(202,1),(237,1),(244,1),(251,1),(387,1),
   (459,1),(494,1),(536,1),(541,1),(693,1),(694,1)]

set_option maxRecDepth 8192 in
private theorem term36 : a 36 = sigmaValue (decode row36) :=
  next_term (k:=34) (r:=row36) term35 (by decide +kernel) (by decide +kernel)

private def row37 : List (ℕ×ℕ) := [
   (0,113),(1,20),(2,9),(3,7),(4,4),(5,5),(6,2),(7,4),(9,3),(10,1),(11,2),(12,1),
   (17,2),(20,1),(21,1),(22,1),(26,1),(35,1),(36,1),(40,1),(55,1),(80,1),(97,1),(111,1),
   (115,1),(118,1),(134,1),(138,1),(212,1),(236,1),(267,1),(405,1),(422,1),(426,1),(443,1),(446,1),
   (469,1),(564,1),(584,1),(683,1),(757,1)]

set_option maxRecDepth 8192 in
private theorem term37 : a 37 = sigmaValue (decode row37) :=
  next_term (k:=35) (r:=row37) term36 (by decide +kernel) (by decide +kernel)

private def row38 : List (ℕ×ℕ) := [
   (0,107),(1,27),(2,11),(3,8),(4,6),(5,4),(7,6),(11,1),(14,1),(17,1),(18,1),(19,2),
   (21,2),(22,1),(24,1),(28,1),(32,1),(35,1),(36,1),(38,1),(46,1),(55,1),(62,1),(65,1),
   (69,1),(70,1),(78,1),(80,1),(83,1),(94,1),(101,1),(138,1),(152,1),(159,1),(225,1),(237,1),
   (299,1),(315,1),(319,1),(400,1),(418,1),(472,1),(494,1),(507,1),(533,1),(546,1),(615,1),(749,1)]

set_option maxRecDepth 8192 in
private theorem term38 : a 38 = sigmaValue (decode row38) :=
  next_term (k:=36) (r:=row38) term37 (by decide +kernel) (by decide +kernel)

private def row39 : List (ℕ×ℕ) := [
   (0,132),(1,31),(2,10),(3,12),(4,7),(5,4),(6,2),(7,5),(8,2),(9,2),(10,2),(11,2),
   (12,1),(13,2),(15,2),(16,1),(20,1),(21,1),(23,2),(28,1),(29,1),(33,1),(40,1),(46,1),
   (48,1),(66,1),(68,1),(97,2),(106,2),(120,1),(130,1),(148,1),(152,1),(176,1),(271,1),(356,1),
   (358,1),(395,1),(397,1),(405,1),(411,1),(415,1),(416,1),(430,1),(438,1),(480,1),(484,1),(485,1),
   (733,1)]

set_option maxRecDepth 8192 in
private theorem term39 : a 39 = sigmaValue (decode row39) :=
  next_term (k:=37) (r:=row39) term38 (by decide +kernel) (by decide +kernel)

private def row40 : List (ℕ×ℕ) := [
   (0,106),(1,29),(2,11),(3,11),(4,4),(5,4),(6,1),(7,4),(9,1),(11,1),(12,1),(15,1),
   (17,1),(18,2),(21,1),(22,2),(25,1),(26,1),(30,3),(37,1),(42,1),(43,1),(62,1),(66,2),
   (75,1),(78,2),(97,1),(108,1),(111,1),(180,1),(219,1),(227,1),(297,1),(304,1),(316,1),(333,1),
   (334,1),(375,1),(381,1),(397,1),(456,1),(460,1),(507,1),(584,1),(593,1),(663,1),(674,1),(755,1)]

set_option maxRecDepth 8192 in
private theorem term40 : a 40 = sigmaValue (decode row40) :=
  next_term (k:=38) (r:=row40) term39 (by decide +kernel) (by decide +kernel)

private def row41 : List (ℕ×ℕ) := [
   (0,141),(1,31),(2,14),(3,11),(4,5),(5,5),(6,1),(7,3),(8,1),(10,5),(12,2),(13,1),
   (17,2),(21,2),(24,1),(26,1),(32,1),(35,1),(38,1),(41,1),(42,1),(45,1),(57,2),(62,1),
   (68,1),(71,1),(95,1),(106,1),(121,1),(138,1),(164,1),(179,1),(194,1),(237,1),(264,1),(265,1),
   (273,1),(315,1),(318,1),(397,1),(421,1),(423,1),(451,1),(622,1),(752,1),(754,1)]

set_option maxRecDepth 8192 in
private theorem term41 : a 41 = sigmaValue (decode row41) :=
  next_term (k:=39) (r:=row41) term40 (by decide +kernel) (by decide +kernel)

private def row42 : List (ℕ×ℕ) := [
   (0,245),(1,27),(2,10),(3,13),(4,3),(5,4),(6,1),(7,6),(8,2),(9,3),(10,1),(11,1),
   (12,1),(13,3),(17,1),(19,2),(23,1),(24,1),(31,2),(33,1),(36,1),(38,1),(40,1),(41,3),
   (42,1),(43,1),(46,1),(56,1),(66,1),(172,1),(176,1),(184,1),(185,1),(209,1),(221,1),(263,1),
   (268,1),(332,1),(384,1),(396,1),(478,1),(532,1),(593,1),(605,1),(606,1),(620,1),(700,1),(715,1)]

set_option maxRecDepth 8192 in
private theorem term42 : a 42 = sigmaValue (decode row42) :=
  next_term (k:=40) (r:=row42) term41 (by decide +kernel) (by decide +kernel)

private def row43 : List (ℕ×ℕ) := [
   (0,126),(1,25),(2,9),(3,15),(4,4),(5,2),(6,3),(7,2),(8,2),(9,2),(10,3),(11,1),
   (15,1),(17,2),(18,1),(21,3),(22,2),(24,1),(29,2),(30,1),(37,1),(57,1),(60,1),(72,1),
   (73,1),(80,1),(81,1),(97,1),(120,1),(122,1),(124,1),(131,1),(138,1),(152,1),(217,1),(259,1),
   (267,1),(271,1),(285,1),(338,1),(353,1),(357,1),(358,1),(360,1),(362,1),(371,1),(397,1),(406,1),
   (430,1),(470,1),(561,1),(584,1),(588,1),(592,1),(616,1),(662,1),(724,1),(729,1)]

set_option maxRecDepth 8192 in
private theorem term43 : a 43 = sigmaValue (decode row43) :=
  next_term (k:=41) (r:=row43) term42 (by decide +kernel) (by decide +kernel)

private def row44 : List (ℕ×ℕ) := [
   (0,155),(1,38),(2,15),(3,4),(4,5),(5,7),(6,7),(7,6),(8,2),(9,2),(11,3),(12,1),
   (14,1),(17,1),(18,1),(19,2),(21,1),(24,1),(26,1),(30,1),(31,1),(32,1),(38,1),(42,1),
   (46,1),(47,1),(54,1),(55,1),(71,1),(94,1),(96,1),(97,1),(98,1),(123,1),(128,1),(144,1),
   (159,1),(219,1),(227,1),(235,1),(237,1),(305,1),(310,1),(314,1),(315,1),(333,1),(352,1),(409,1),
   (412,1),(434,1),(463,1),(471,1),(483,1),(500,1),(525,1),(554,1),(687,1),(758,1)]

set_option maxRecDepth 8192 in
private theorem term44 : a 44 = sigmaValue (decode row44) :=
  next_term (k:=42) (r:=row44) term43 (by decide +kernel) (by decide +kernel)

private def row45 : List (ℕ×ℕ) := [
   (0,292),(1,32),(2,11),(3,13),(4,4),(5,8),(6,4),(7,3),(8,3),(9,2),(10,3),(11,2),
   (12,1),(13,1),(14,1),(15,2),(16,1),(18,1),(21,2),(22,2),(30,1),(32,2),(33,2),(36,1),
   (40,1),(47,1),(57,1),(64,3),(71,1),(78,1),(106,1),(109,1),(120,1),(149,1),(155,1),(162,1),
   (164,1),(176,1),(179,1),(205,1),(226,1),(228,1),(235,1),(271,1),(291,1),(298,1),(300,1),(305,1),
   (331,1),(345,1),(376,1),(410,1),(430,1),(453,1),(479,1),(500,1),(525,1),(595,1),(626,1)]

set_option maxRecDepth 8192 in
private theorem term45 : a 45 = sigmaValue (decode row45) :=
  next_term (k:=43) (r:=row45) term44 (by decide +kernel) (by decide +kernel)

private def row46 : List (ℕ×ℕ) := [
   (0,156),(1,26),(2,16),(3,11),(4,3),(5,7),(6,4),(7,6),(8,2),(9,2),(10,1),(11,4),
   (12,1),(13,3),(14,1),(15,2),(17,1),(18,3),(20,1),(21,1),(24,1),(25,1),(26,2),(27,1),
   (29,2),(30,1),(36,2),(37,1),(41,1),(42,1),(43,2),(46,1),(47,1),(49,1),(56,1),(71,1),
   (74,1),(78,1),(88,1),(92,1),(98,1),(106,1),(109,1),(118,1),(138,1),(219,1),(237,1),(249,1),
   (267,1),(321,1),(333,1),(439,1),(500,1),(541,1),(649,1),(747,1),(761,1)]

set_option maxRecDepth 8192 in
private theorem term46 : a 46 = sigmaValue (decode row46) :=
  next_term (k:=44) (r:=row46) term45 (by decide +kernel) (by decide +kernel)

private def row47 : List (ℕ×ℕ) := [
   (0,154),(1,32),(2,16),(3,10),(4,2),(5,6),(6,4),(7,5),(8,3),(10,2),(11,3),(12,4),
   (13,2),(15,1),(17,1),(18,1),(21,1),(22,1),(26,1),(27,1),(28,1),(40,1),(41,1),(53,1),
   (55,1),(59,1),(78,2),(82,1),(84,1),(109,1),(120,1),(127,1),(144,1),(164,1),(187,1),(243,1),
   (258,1),(306,1),(308,1),(345,1),(414,1),(430,1),(439,1),(469,1),(540,1),(555,1),(633,1),(641,1),
   (675,1),(691,1),(710,1),(721,1),(726,1),(760,1)]

set_option maxRecDepth 8192 in
private theorem term47 : a 47 = sigmaValue (decode row47) :=
  next_term (k:=45) (r:=row47) term46 (by decide +kernel) (by decide +kernel)

private def row48 : List (ℕ×ℕ) := [
   (0,132),(1,34),(2,16),(3,11),(4,4),(5,7),(6,2),(7,5),(8,1),(9,1),(10,5),(11,1),
   (14,2),(15,2),(18,1),(23,1),(26,1),(30,1),(32,1),(43,1),(47,1),(63,2),(66,1),(69,1),
   (73,1),(78,1),(85,1),(90,1),(111,1),(132,1),(133,1),(156,1),(175,1),(227,1),(249,1),(328,1),
   (330,1),(333,1),(414,1),(421,1),(429,1),(431,1),(439,1),(489,1),(510,1),(517,1),(522,1),(566,1),
   (572,1),(574,1),(589,1),(591,1),(633,1),(648,1),(649,1),(658,1),(661,1),(664,1),(701,1),(730,1),
   (738,1)]

set_option maxRecDepth 8192 in
private theorem term48 : a 48 = sigmaValue (decode row48) :=
  next_term (k:=46) (r:=row48) term47 (by decide +kernel) (by decide +kernel)

private def row49 : List (ℕ×ℕ) := [
   (0,195),(1,37),(2,16),(3,10),(4,4),(5,2),(6,2),(7,6),(8,2),(9,1),(10,2),(11,1),
   (12,3),(13,3),(15,2),(16,1),(17,2),(18,2),(19,2),(20,2),(21,1),(22,3),(24,2),(27,1),
   (28,1),(29,1),(30,2),(31,1),(32,1),(41,1),(44,1),(49,1),(51,1),(59,1),(62,1),(64,1),
   (66,1),(78,2),(89,1),(107,1),(145,1),(152,1),(172,1),(230,1),(237,1),(238,1),(239,1),(246,1),
   (270,1),(277,1),(296,1),(328,1),(344,1),(345,1),(347,1),(414,1),(459,1),(490,1),(507,1),(535,1),
   (547,1),(555,1),(574,1),(577,1),(583,1),(625,1),(633,1),(639,1),(653,1),(755,1)]

set_option maxRecDepth 8192 in
private theorem term49 : a 49 = sigmaValue (decode row49) :=
  next_term (k:=47) (r:=row49) term48 (by decide +kernel) (by decide +kernel)

private def row50 : List (ℕ×ℕ) := [
   (0,184),(1,36),(2,18),(3,13),(4,6),(5,4),(6,1),(7,5),(8,3),(9,6),(10,2),(11,2),
   (13,3),(14,1),(15,1),(17,2),(19,1),(21,2),(22,2),(24,2),(25,1),(29,1),(30,1),(31,1),
   (36,1),(40,1),(42,1),(43,1),(44,1),(46,1),(49,1),(62,1),(66,1),(69,1),(78,2),(90,1),
   (92,1),(97,1),(118,1),(120,1),(156,1),(163,1),(170,1),(175,1),(177,1),(189,1),(212,1),(231,1),
   (236,1),(237,1),(271,1),(276,1),(328,1),(403,1),(421,1),(430,1),(445,1),(459,1),(481,1),(486,1),
   (489,1),(493,1),(511,1),(558,1),(574,1),(633,1),(666,1),(693,1),(694,1),(696,1),(752,1)]

set_option maxRecDepth 8192 in
private theorem term50 : a 50 = sigmaValue (decode row50) :=
  next_term (k:=48) (r:=row50) term49 (by decide +kernel) (by decide +kernel)

private def row51 : List (ℕ×ℕ) := [
   (0,157),(1,49),(2,21),(3,15),(4,7),(5,2),(6,4),(7,7),(8,3),(9,3),(10,2),(11,2),
   (12,1),(13,5),(14,1),(15,3),(16,1),(17,1),(18,2),(19,1),(20,2),(21,1),(22,2),(24,2),
   (29,1),(30,1),(31,1),(32,1),(33,1),(39,1),(40,1),(42,1),(47,1),(57,1),(59,1),(65,2),
   (66,1),(71,1),(75,1),(134,1),(138,1),(172,1),(173,1),(212,1),(215,1),(219,1),(222,1),(236,1),
   (263,1),(267,1),(282,1),(288,1),(333,1),(386,1),(397,1),(404,1),(415,1),(421,1),(443,1),(459,1),
   (503,1),(532,1),(562,1),(574,1),(586,1),(609,1),(636,1),(665,1),(683,1),(715,1),(720,1),(748,1)]

set_option maxRecDepth 8192 in
private theorem term51 : a 51 = sigmaValue (decode row51) :=
  next_term (k:=49) (r:=row51) term50 (by decide +kernel) (by decide +kernel)

private def row52 : List (ℕ×ℕ) := [
   (0,208),(1,54),(2,17),(3,15),(4,6),(5,2),(6,4),(7,5),(8,4),(9,3),(10,2),(11,1),
   (12,1),(14,1),(15,3),(17,3),(18,2),(19,1),(21,1),(22,2),(26,1),(33,1),(35,1),(36,1),
   (41,1),(42,1),(55,1),(59,2),(65,1),(66,1),(71,1),(72,1),(73,1),(80,1),(83,1),(103,1),
   (109,1),(111,1),(131,1),(159,1),(160,1),(164,1),(172,1),(189,1),(212,1),(217,1),(224,1),(236,1),
   (248,1),(252,1),(259,1),(274,1),(297,1),(299,1),(313,1),(348,1),(402,1),(406,1),(418,1),(435,1),
   (439,1),(459,1),(471,1),(499,1),(508,1),(526,1),(529,1),(546,1),(584,1),(596,1),(619,1),(689,1),
   (702,1),(740,1),(745,1)]

set_option maxRecDepth 8192 in
private theorem term52 : a 52 = sigmaValue (decode row52) :=
  next_term (k:=50) (r:=row52) term51 (by decide +kernel) (by decide +kernel)

private def row53 : List (ℕ×ℕ) := [
   (0,200),(1,47),(2,18),(3,19),(4,11),(5,3),(6,6),(7,10),(8,5),(9,4),(10,4),(11,2),
   (13,2),(14,1),(15,2),(17,1),(19,1),(20,1),(21,2),(22,1),(23,2),(26,1),(28,1),(30,2),
   (33,1),(38,1),(46,1),(47,1),(48,1),(59,2),(65,1),(66,1),(68,1),(71,2),(72,1),(73,1),
   (80,1),(95,1),(96,1),(106,1),(107,1),(109,1),(118,1),(123,1),(130,1),(134,1),(159,1),(168,1),
   (190,1),(192,1),(212,1),(249,1),(272,1),(315,1),(414,1),(415,1),(432,1),(439,1),(452,1),(471,1),
   (488,1),(507,1),(598,1),(614,1),(638,1),(660,1),(672,1),(682,1),(713,1),(718,1),(719,1),(746,1)]

set_option maxRecDepth 8192 in
private theorem term53 : a 53 = sigmaValue (decode row53) :=
  next_term (k:=51) (r:=row53) term52 (by decide +kernel) (by decide +kernel)

private def row54 : List (ℕ×ℕ) := [
   (0,189),(1,32),(2,17),(3,21),(4,6),(5,9),(6,5),(7,10),(9,2),(10,1),(11,3),(12,1),
   (13,3),(15,3),(16,1),(17,1),(18,1),(20,1),(21,1),(22,2),(24,1),(26,2),(27,1),(28,2),
   (29,1),(31,1),(33,1),(42,2),(43,2),(46,1),(52,1),(57,1),(59,1),(71,1),(78,1),(102,1),
   (106,1),(111,1),(116,1),(123,1),(129,1),(144,1),(151,1),(155,1),(176,1),(178,1),(228,1),(241,1),
   (254,1),(276,1),(288,1),(290,1),(294,1),(302,1),(304,1),(328,1),(335,1),(361,1),(378,1),(382,1),
   (414,1),(420,1),(433,1),(447,1),(523,1),(551,1),(556,1),(562,1),(585,1),(599,1),(601,1),(608,1),
   (617,1),(651,1),(667,1),(679,1),(688,1),(708,1),(753,1)]

set_option maxRecDepth 8192 in
private theorem term54 : a 54 = sigmaValue (decode row54) :=
  next_term (k:=52) (r:=row54) term53 (by decide +kernel) (by decide +kernel)

private def row55 : List (ℕ×ℕ) := [
   (0,197),(1,40),(2,18),(3,21),(4,9),(5,11),(6,4),(7,4),(8,5),(10,6),(11,2),(12,1),
   (13,5),(14,4),(15,1),(18,2),(21,1),(23,1),(28,1),(30,1),(32,1),(33,1),(42,1),(49,1),
   (52,1),(57,1),(59,1),(62,1),(66,2),(71,1),(82,1),(87,1),(88,1),(101,1),(117,1),(119,1),
   (134,1),(156,1),(157,1),(165,1),(174,1),(187,1),(194,1),(195,1),(206,1),(207,1),(209,1),(213,1),
   (243,1),(249,1),(272,1),(286,1),(301,1),(303,1),(323,1),(328,1),(329,1),(341,1),(388,1),(397,1),
   (415,1),(427,1),(435,1),(441,1),(447,1),(472,1),(476,1),(489,1),(507,1),(538,1),(539,1),(560,1),
   (578,1),(580,1),(582,1),(608,1),(613,1),(632,1),(649,1),(670,1),(734,1),(743,1)]

set_option maxRecDepth 8192 in
private theorem term55 : a 55 = sigmaValue (decode row55) :=
  next_term (k:=53) (r:=row55) term54 (by decide +kernel) (by decide +kernel)

private def row56 : List (ℕ×ℕ) := [
   (0,230),(1,46),(2,20),(3,19),(4,10),(5,7),(6,4),(7,7),(8,7),(9,2),(10,6),(13,2),
   (14,3),(16,1),(17,1),(18,5),(19,1),(20,2),(21,1),(22,4),(23,2),(25,2),(26,1),(27,1),
   (28,1),(33,1),(34,2),(35,1),(36,1),(37,1),(38,1),(39,1),(42,2),(45,1),(47,1),(50,1),
   (59,1),(67,1),(76,1),(82,1),(93,1),(99,1),(102,1),(105,1),(111,1),(117,1),(118,1),(138,1),
   (150,1),(156,1),(160,1),(207,1),(237,1),(273,1),(275,1),(279,1),(288,1),(295,1),(339,1),(341,1),
   (350,1),(366,1),(369,1),(370,1),(390,1),(411,1),(413,1),(437,1),(439,1),(442,1),(466,1),(489,1),
   (509,1),(513,1),(524,1),(549,1),(555,1),(562,1),(582,1),(642,1),(643,1),(671,1),(677,1),(678,1),
   (680,1),(716,1)]

set_option maxRecDepth 8192 in
private theorem term56 : a 56 = sigmaValue (decode row56) :=
  next_term (k:=54) (r:=row56) term55 (by decide +kernel) (by decide +kernel)

private def row57 : List (ℕ×ℕ) := [
   (0,213),(1,41),(2,26),(3,25),(4,8),(5,10),(6,10),(7,3),(8,1),(9,1),(10,6),(12,1),
   (14,2),(15,1),(18,2),(20,2),(21,2),(22,1),(23,1),(26,1),(28,1),(29,1),(30,1),(33,1),
   (35,1),(36,1),(40,1),(41,1),(42,2),(45,2),(54,1),(59,2),(66,1),(67,2),(72,1),(73,1),
   (83,1),(87,1),(90,1),(107,1),(111,1),(161,1),(171,1),(175,1),(189,1),(199,1),(203,1),(214,1),
   (220,1),(221,1),(228,1),(248,1),(254,1),(261,1),(280,1),(295,1),(304,1),(322,1),(324,1),(344,1),
   (345,1),(355,1),(367,1),(377,1),(379,1),(391,1),(414,1),(435,1),(439,1),(457,1),(461,1),(468,1),
   (506,1),(513,1),(514,1),(543,1),(565,1),(573,1),(603,1),(611,1),(642,1),(650,1),(676,1),(698,1),
   (731,1),(756,1)]

set_option maxRecDepth 8192 in
private theorem term57 : a 57 = sigmaValue (decode row57) :=
  next_term (k:=55) (r:=row57) term56 (by decide +kernel) (by decide +kernel)

private def row58 : List (ℕ×ℕ) := [
   (0,197),(1,41),(2,22),(3,19),(4,11),(5,9),(6,8),(7,9),(8,3),(9,4),(10,4),(11,2),
   (13,5),(15,3),(17,2),(19,1),(21,3),(22,2),(25,1),(28,3),(34,1),(41,1),(43,1),(49,1),
   (54,1),(57,1),(72,1),(79,1),(88,1),(97,1),(107,1),(110,1),(113,1),(114,1),(123,1),(134,1),
   (136,1),(137,1),(140,1),(147,1),(152,1),(171,1),(181,1),(189,1),(194,1),(195,1),(199,1),(202,1),
   (208,1),(212,1),(222,1),(248,1),(256,1),(275,1),(283,1),(289,1),(320,1),(328,1),(337,1),(363,1),
   (364,1),(391,1),(398,1),(414,1),(462,1),(494,1),(542,1),(550,1),(571,1),(604,1),(623,1),(642,1),
   (657,1),(663,1),(669,1),(692,1),(697,1),(737,1),(750,1),(754,1)]

set_option maxRecDepth 8192 in
private theorem term58 : a 58 = sigmaValue (decode row58) :=
  next_term (k:=56) (r:=row58) term57 (by decide +kernel) (by decide +kernel)

private def row59 : List (ℕ×ℕ) := [
   (0,308),(1,55),(2,24),(3,18),(4,12),(5,15),(6,8),(7,8),(8,6),(10,3),(11,2),(12,1),
   (13,5),(14,2),(15,3),(17,1),(18,2),(19,1),(20,1),(22,1),(23,1),(24,3),(26,1),(27,1),
   (30,1),(32,1),(33,1),(35,1),(38,1),(42,2),(45,1),(48,1),(50,1),(51,1),(59,2),(62,1),
   (71,1),(83,1),(85,1),(93,1),(97,2),(111,1),(118,1),(121,1),(126,1),(127,1),(138,1),(143,1),
   (152,1),(154,1),(155,1),(158,1),(171,1),(179,1),(196,1),(201,1),(204,1),(206,1),(208,1),(213,1),
   (228,1),(235,1),(254,1),(269,1),(275,1),(287,1),(314,1),(328,1),(361,1),(369,1),(391,1),(397,1),
   (405,1),(408,1),(451,1),(466,1),(494,1),(497,1),(513,1),(515,1),(523,1),(534,1),(545,1),(570,1),
   (659,1),(671,1),(685,1),(716,1),(727,1),(735,1)]

set_option maxRecDepth 8192 in
private theorem term59 : a 59 = sigmaValue (decode row59) :=
  next_term (k:=57) (r:=row59) term58 (by decide +kernel) (by decide +kernel)

private def row60 : List (ℕ×ℕ) := [
   (0,229),(1,56),(2,23),(3,25),(4,7),(5,11),(6,3),(7,6),(8,6),(9,6),(10,3),(11,5),
   (12,2),(13,4),(14,2),(17,1),(18,2),(19,2),(20,1),(21,1),(25,1),(28,1),(30,2),(31,1),
   (33,1),(36,1),(37,1),(42,2),(46,1),(47,1),(48,1),(49,1),(52,1),(53,1),(56,1),(57,1),
   (59,1),(61,1),(62,1),(73,1),(77,1),(78,1),(79,1),(83,1),(88,1),(95,1),(97,2),(99,1),
   (108,1),(111,1),(123,1),(139,1),(146,1),(152,2),(159,1),(195,1),(199,1),(205,1),(229,1),(303,1),
   (324,1),(345,1),(358,1),(393,1),(394,1),(405,1),(468,1),(502,1),(518,1),(534,1),(569,1),(579,1),
   (597,1),(631,1),(635,1),(652,1),(655,1),(695,1),(698,1),(706,1),(725,1),(741,1),(742,1),(759,1)]

set_option maxRecDepth 8192 in
private theorem term60 : a 60 = sigmaValue (decode row60) :=
  next_term (k:=58) (r:=row60) term59 (by decide +kernel) (by decide +kernel)

private def row61 : List (ℕ×ℕ) := [
   (0,191),(1,48),(2,18),(3,22),(4,9),(5,9),(6,6),(7,6),(8,4),(9,2),(10,6),(11,4),
   (12,2),(13,3),(14,4),(15,2),(17,3),(18,2),(21,3),(25,1),(31,1),(32,1),(34,1),(36,2),
   (37,1),(43,1),(49,1),(62,1),(64,1),(78,1),(82,1),(93,1),(94,1),(106,2),(108,1),(119,1),
   (120,2),(135,1),(144,1),(159,1),(163,1),(177,1),(184,1),(198,1),(210,1),(223,1),(227,1),(232,1),
   (234,1),(235,1),(266,1),(271,1),(276,1),(289,1),(297,1),(325,1),(336,1),(349,1),(351,1),(354,1),
   (368,1),(390,1),(399,1),(430,1),(473,1),(474,1),(482,1),(493,1),(495,1),(498,1),(500,1),(528,1),
   (537,1),(553,1),(559,1),(563,1),(569,1),(576,1),(609,1),(623,1),(629,1),(634,1),(645,1),(646,1),
   (647,1),(663,1),(669,1),(686,1),(712,1),(717,1),(722,1),(744,1)]

set_option maxRecDepth 8192 in
private theorem term61 : a 61 = sigmaValue (decode row61) :=
  next_term (k:=59) (r:=row61) term60 (by decide +kernel) (by decide +kernel)

private def row62 : List (ℕ×ℕ) := [
   (0,194),(1,37),(2,30),(3,16),(4,14),(5,5),(6,4),(7,1),(8,2),(9,1),(10,5),(11,1),
   (12,4),(13,2),(14,2),(15,2),(17,1),(18,1),(19,2),(22,1),(23,1),(24,2),(26,2),(28,2),
   (35,2),(36,1),(38,2),(39,1),(42,1),(43,1),(44,1),(45,1),(47,1),(52,1),(54,1),(57,2),
   (60,1),(62,1),(63,1),(74,2),(78,1),(81,1),(90,1),(91,1),(95,1),(100,1),(106,1),(109,1),
   (112,1),(117,1),(120,1),(121,1),(126,1),(131,1),(152,1),(179,1),(184,1),(188,1),(190,1),(193,1),
   (196,1),(213,1),(219,1),(233,1),(235,1),(237,1),(240,1),(247,1),(253,1),(258,1),(276,1),(287,1),
   (288,1),(307,1),(308,1),(312,1),(316,1),(327,1),(333,1),(339,2),(344,1),(350,1),(372,1),(397,1),
   (404,1),(407,1),(419,1),(424,1),(428,1),(430,1),(436,1),(451,1),(458,1),(488,1),(497,1),(501,1),
   (505,1),(512,1),(520,1),(521,1),(526,1),(528,1),(531,1),(562,1),(575,1),(594,1),(599,1),(642,1),
   (681,1),(705,1),(707,1),(711,1),(728,1),(736,1)]

set_option maxRecDepth 8192 in
private theorem term62 : a 62 = sigmaValue (decode row62) :=
  next_term (k:=60) (r:=row62) term61 (by decide +kernel) (by decide +kernel)

private def row63 : List (ℕ×ℕ) := [
   (0,247),(1,73),(2,17),(3,24),(4,10),(5,7),(6,3),(7,8),(8,1),(9,2),(10,3),(11,2),
   (12,4),(13,2),(14,2),(17,4),(18,2),(19,3),(20,1),(21,3),(23,1),(24,2),(26,1),(27,1),
   (28,1),(29,1),(30,1),(31,3),(32,1),(35,1),(36,1),(40,4),(42,1),(46,1),(47,2),(48,1),
   (49,2),(54,1),(56,1),(57,1),(66,2),(67,1),(68,1),(78,1),(81,1),(84,1),(93,1),(97,1),
   (101,1),(102,1),(111,1),(133,1),(142,1),(152,1),(160,1),(164,1),(171,1),(177,1),(182,1),(190,1),
   (214,1),(221,1),(231,1),(236,1),(237,1),(243,1),(260,1),(265,1),(271,1),(284,1),(302,1),(305,1),
   (327,1),(333,1),(340,1),(341,1),(342,1),(346,1),(384,1),(385,1),(389,1),(391,1),(425,1),(435,1),
   (439,1),(445,1),(453,1),(464,1),(477,1),(492,1),(493,1),(510,1),(557,1),(618,1),(621,1),(640,1),
   (654,1),(673,1),(690,1),(709,1),(714,1),(723,1),(732,1),(751,1)]

set_option maxRecDepth 8192 in
private theorem term63 : a 63 = sigmaValue (decode row63) :=
  next_term (k:=61) (r:=row63) term62 (by decide +kernel) (by decide +kernel)

private def row64 : List (ℕ×ℕ) := [
   (0,268),(1,65),(2,31),(3,15),(4,12),(5,10),(6,8),(7,10),(8,4),(9,4),(10,4),(11,3),
   (12,2),(13,1),(14,3),(15,4),(17,1),(18,4),(21,2),(22,1),(24,1),(29,1),(30,1),(31,3),
   (32,1),(34,1),(35,1),(40,1),(41,1),(49,1),(52,1),(54,1),(62,1),(65,1),(75,1),(86,1),
   (88,1),(90,2),(92,1),(95,1),(97,1),(104,1),(107,1),(111,2),(134,1),(164,1),(183,1),(200,1),
   (212,1),(216,1),(218,1),(219,1),(228,1),(235,1),(236,1),(242,1),(272,1),(273,1),(278,1),(285,1),
   (309,1),(311,1),(326,1),(343,1),(345,1),(355,1),(359,1),(365,1),(373,1),(374,1),(380,1),(394,1),
   (404,1),(414,1),(417,1),(448,1),(450,1),(454,1),(475,1),(487,1),(491,1),(496,1),(510,1),(543,1),
   (544,1),(568,1),(586,1),(602,1),(607,1),(610,1),(612,1),(624,1),(627,1),(630,1),(637,1),(648,1),
   (656,1),(665,1),(684,1),(703,1),(704,1),(739,1)]

set_option maxRecDepth 8192 in
private theorem term64 : a 64 = sigmaValue (decode row64) :=
  next_term (k:=62) (r:=row64) term63 (by decide +kernel) (by decide +kernel)

/-- 64 is the least positive index at which the conjectured divisibility fails. -/
theorem valid_before_64 {n : ℕ} (hn : 1 ≤ n) (hlt : n < 64) :
    ArithmeticFunction.sigma 1 n ∣ a n := by
  interval_cases n
  · decide +kernel
  · rw [term2]
    decide +kernel
  · rw [term3]
    decide +kernel
  · rw [term4]
    decide +kernel
  · rw [term5]
    decide +kernel
  · rw [term6]
    decide +kernel
  · rw [term7]
    decide +kernel
  · rw [term8]
    decide +kernel
  · rw [term9]
    decide +kernel
  · rw [term10]
    decide +kernel
  · rw [term11]
    decide +kernel
  · rw [term12]
    decide +kernel
  · rw [term13]
    decide +kernel
  · rw [term14]
    decide +kernel
  · rw [term15]
    decide +kernel
  · rw [term16]
    decide +kernel
  · rw [term17]
    decide +kernel
  · rw [term18]
    decide +kernel
  · rw [term19]
    decide +kernel
  · rw [term20]
    decide +kernel
  · rw [term21]
    decide +kernel
  · rw [term22]
    decide +kernel
  · rw [term23]
    decide +kernel
  · rw [term24]
    decide +kernel
  · rw [term25]
    decide +kernel
  · rw [term26]
    decide +kernel
  · rw [term27]
    decide +kernel
  · rw [term28]
    decide +kernel
  · rw [term29]
    decide +kernel
  · rw [term30]
    decide +kernel
  · rw [term31]
    decide +kernel
  · rw [term32]
    decide +kernel
  · rw [term33]
    decide +kernel
  · rw [term34]
    decide +kernel
  · rw [term35]
    decide +kernel
  · rw [term36]
    decide +kernel
  · rw [term37]
    decide +kernel
  · rw [term38]
    decide +kernel
  · rw [term39]
    decide +kernel
  · rw [term40]
    decide +kernel
  · rw [term41]
    decide +kernel
  · rw [term42]
    decide +kernel
  · rw [term43]
    decide +kernel
  · rw [term44]
    decide +kernel
  · rw [term45]
    decide +kernel
  · rw [term46]
    decide +kernel
  · rw [term47]
    decide +kernel
  · rw [term48]
    decide +kernel
  · rw [term49]
    decide +kernel
  · rw [term50]
    decide +kernel
  · rw [term51]
    decide +kernel
  · rw [term52]
    decide +kernel
  · rw [term53]
    decide +kernel
  · rw [term54]
    decide +kernel
  · rw [term55]
    decide +kernel
  · rw [term56]
    decide +kernel
  · rw [term57]
    decide +kernel
  · rw [term58]
    decide +kernel
  · rw [term59]
    decide +kernel
  · rw [term60]
    decide +kernel
  · rw [term61]
    decide +kernel
  · rw [term62]
    decide +kernel
  · rw [term63]
    decide +kernel

theorem counterexample : a 64 % 127 = 43 := by
  rw [term64]
  decide +kernel

end OMA.A180710

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a180710.main) := by
  intro universal
  have hs : ArithmeticFunction.sigma 1 64 = 127 := by decide +kernel
  have h := Nat.mod_eq_zero_of_dvd (universal 64 (by decide))
  rw [hs, OMA.A180710.counterexample] at h
  contradiction
