import OMAStatements.S_oeis_a375522
import Mathlib.Data.Nat.ModEq

namespace A375522

open OMA.S_oeis_a375522

private theorem prime_at (n p : ℕ) (hc : Nat.count Nat.Prime p = n) (hp : p.Prime) :
    Nat.nth Nat.Prime n = p :=
  hc ▸ Nat.nth_count hp

private theorem base : deficit 7 = 1 / (892896284280 : ℚ) := by
  have h1 : deficit 1 = 1 / (2 : ℚ) := by
    rw [deficit, prime_at 0 2 (by decide) (by decide), deficit]
    norm_num [greedyStep]
    rw [show Nat.floor (1 / 2 : ℚ) = 0 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  have h2 : deficit 2 = 1 / (6 : ℚ) := by
    rw [deficit, prime_at 1 3 (by decide) (by decide), h1]
    norm_num [greedyStep]
    rw [show Nat.floor (2 / 3 : ℚ) = 0 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  have h3 : deficit 3 = 1 / (15 : ℚ) := by
    rw [deficit, prime_at 2 5 (by decide) (by decide), h2]
    norm_num [greedyStep]
    rw [show Nat.floor (6 / 5 : ℚ) = 1 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  have h4 : deficit 4 = 2 / (105 : ℚ) := by
    rw [deficit, prime_at 3 7 (by decide) (by decide), h3]
    norm_num [greedyStep]
    rw [show Nat.floor (15 / 7 : ℚ) = 2 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  have h5 : deficit 5 = 1 / (1155 : ℚ) := by
    rw [deficit, prime_at 4 11 (by decide) (by decide), h4]
    norm_num [greedyStep]
    rw [show Nat.floor (105 / 22 : ℚ) = 4 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  have h6 : deficit 6 = 2 / (1336335 : ℚ) := by
    rw [deficit, prime_at 5 13 (by decide) (by decide), h5]
    norm_num [greedyStep]
    rw [show Nat.floor (1155 / 13 : ℚ) = 88 from
      (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    norm_num
  rw [deficit, prime_at 6 17 (by decide) (by decide), h6]
  norm_num [greedyStep]
  rw [show Nat.floor (1336335 / 34 : ℚ) = 39303 from
    (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
  norm_num

/-- For a unit deficit, the next subtraction uses the first multiple of p above D. -/
private theorem step {p D r : ℕ} (hD : 0 < D) (hp : 0 < p) (hr : r = p - D % p) :
    greedyStep p (1 / (D : ℚ)) = (r : ℚ) / ((D * (D + r) : ℕ) : ℚ) := by
  have hmultiple : p * (D / p + 1) = D + r := by
    have h := Nat.mod_add_div D p
    have hrem := Nat.mod_lt D hp
    rw [Nat.mul_add, Nat.mul_one]
    omega
  unfold greedyStep
  rw [show (1 : ℚ) / ((p : ℚ) * (1 / D)) = D / p by simp [div_eq_mul_inv],
    Rat.natFloor_natCast_div_natCast, ← Nat.cast_one (R := ℚ), ← Nat.cast_add,
    ← Nat.cast_mul, hmultiple]
  push_cast
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hsum : (0 : ℚ) < (D : ℚ) + r := by positivity
  field_simp
  ring

private def State (n m a : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ deficit n = 1 / (D : ℚ) ∧ D ≡ a [MOD m]

-- Keep the modulus divisible by r * m' so that the exact division by r
-- preserves the next residue modulo m'.
private theorem advance {n p m a r m' a' : ℕ}
    (hp : Nat.nth Nat.Prime n = p) (h : State n m a)
    (hr : 0 < r) (hpm : p ∣ m) (hrm : r * m' ∣ m) (hra : r = p - a % p)
    (ha' : a * (a + r) ≡ r * a' [MOD r * m']) : State (n + 1) m' a' := by
  obtain ⟨D, hD, hd, ha⟩ := h
  have hrem : D % p = a % p := ha.of_dvd hpm
  let N := D * (D + r)
  have hN : 0 < N := by dsimp [N]; positivity
  have hmod : N ≡ r * a' [MOD r * m'] :=
    ((ha.mul (ha.add_right r)).of_dvd hrm).trans ha'
  have hdiv : r ∣ N := (hmod.dvd_iff (dvd_mul_right r m')).mpr (dvd_mul_right r a')
  obtain ⟨E, hE⟩ := hdiv
  have hEpos : 0 < E := by
    by_contra! hzero
    have : E = 0 := by omega
    simp [hE, this] at hN
  refine ⟨E, hEpos, ?_, (hE ▸ hmod : r * E ≡ r * a' [MOD r * m']).mul_left_cancel' hr.ne'⟩
  rw [deficit, hp, hd, step hD (by omega) (by rw [hrem, ← hra]), show D * (D + r) = r * E from hE]
  push_cast
  field_simp

private theorem unit_of_claim {n : ℕ}
    (h : ((partialSum n).den : ℤ) - (partialSum n).num = 1) :
    deficit n = 1 / ((partialSum n).den : ℚ) := by
  let q := partialSum n
  have hq : deficit n = 1 - q := by dsimp [q, partialSum]; ring
  have hcast : ((q.den : ℚ) - q.num) = 1 := by exact_mod_cast h
  have hnz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  change deficit n = 1 / (q.den : ℚ)
  calc
    deficit n = 1 - q := hq
    _ = ((q.den : ℚ) - q.num) / q.den := by
      conv_lhs => rw [← Rat.num_div_den q]
      field_simp
    _ = _ := by rw [hcast]

-- Each row gives the gap to the next multiple of the prime, the next
-- modulus, and the next denominator residue. The moduli shrink as factors
-- are consumed by the remainder test and the exact division.
set_option maxRecDepth 4096 in
private theorem state41 : State 41 22625 18880 := by
  have h7 : State 7 1140455979822329858986505820805414182326340025572366237585310344093702411927382607025335184026705180472901632000000000000 892896284280 := ⟨_, by decide, base, Nat.ModEq.refl _⟩
  have h8 := advance (prime_at 7 19 (by decide) (by decide)) h7
    (r := 2) (m' := 30011999469008680499644890021195110061219474357167532568034482739307958208615331763824610105965925801918464000000000000) (a' := 398631887241408183843480)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 := advance (prime_at 8 23 (by decide) (by decide)) h8
    (r := 8) (m' := 163108692766351524454591793593451685115323230201997459608883058365804120698996368281655489706336553271296000000000000) (a' := 19863422690705846097977473796903171171326157280)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := advance (prime_at 9 29 (by decide) (by decide)) h9
    (r := 28) (m' := 200872774342797443909595804918043947186358657884233324641481598972665173274626069312383608012729745408000000000000) (a' := 14091270035344566960604487534521565339065390839583445590118556137472614250693240040301050080)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := advance (prime_at 10 31 (by decide) (by decide)) h10
    (r := 3) (m' := 2159922304761262837737589300194020937487727504131541125177221494329733045963721175401974279706771456000000000000) (a' := 1838398908209727673985042140584590174717310338394231106788350844225090284450549892159951437522731825890523718880)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := advance (prime_at 11 37 (by decide) (by decide)) h11
    (r := 26) (m' := 2245241481040813760641984719536404300922793663338400338022059765415522916802204964035316299071488000000000000) (a' := 1478591197243051060072449097052136505889894953540622336503862663776288249301434272936122993881836962264813280)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := advance (prime_at 12 41 (by decide) (by decide)) h12
    (r := 20) (m' := 2738099367122943610539005755532200366979016662607805290270804591970149898539274346384532072038400000000000) (a' := 1049792930796613249304621951516930268884574634156092548059911119237079778744165536445212302128001928031200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := advance (prime_at 13 43 (by decide) (by decide)) h13
    (r := 21) (m' := 3032225212760734895392032951862901846045422660695243953788266436290309965159772255132372172800000000000) (a' := 2168191720536532684456838923716032206207356210243537012770945000091437323132293131069800463330888671200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := advance (prime_at 14 47 (by decide) (by decide)) h14
    (r := 8) (m' := 8064428757342380040936257850699207037354847501849053068585814990133803098829181529607372800000000000) (a' := 6979769772276533828031397065564710304494732128672174283431899614265513987518134423941813593602351200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := advance (prime_at 15 53 (by decide) (by decide)) h15
    (r := 33) (m' := 4610879792648587787842342967809723863553371927872528912856383642157691880405478290227200000000000) (a' := 1985855104661807583260729424264047106821960047764277006906245978073446145632341884252083546031200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 := advance (prime_at 16 59 (by decide) (by decide)) h16
    (r := 30) (m' := 2605016832004851857538046874468770544380436117442106730427335391049543435257332367360000000000) (a' := 1384474963210390477643595044895885471896508563100746540938668826739349061016515612979258479200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 := advance (prime_at 17 61 (by decide) (by decide)) h17
    (r := 46) (m' := 928373781897666378310066598171336615958815437434820645198622733802403219977666560000000000) (a' := 292471035938890171001089117601791817262569074744397040883461301357045439338903851798319200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 := advance (prime_at 18 67 (by decide) (by decide)) h18
    (r := 1) (m' := 13856325102950244452389053704049800238191275185594337988039145280632883880263680000000000) (a' := 7277724807662666568541877932813048501194187932938173570816403757890168093630836886959200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := advance (prime_at 19 71 (by decide) (by decide)) h19
    (r := 52) (m' := 3753067471004941617656840114856392263865459151027718848331296121514865623040000000000) (a' := 3049220206545517311630423631304018316780899707355912439234427756235209774535011279200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := advance (prime_at 20 73 (by decide) (by decide)) h20
    (r := 56) (m' := 918069342222343839935626251187962882550259087824784454092782808589742080000000000) (a' := 402494099253865779681435181404608852438850976040066829728824906878387555374719200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := advance (prime_at 21 79 (by decide) (by decide)) h21
    (r := 34) (m' := 341797968064908354406413347426642919787884991744149089386739690465280000000000) (a' := 259779742270352455327983115667617053752679356979046856652828575287962399679200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := advance (prime_at 22 83 (by decide) (by decide)) h22
    (r := 4) (m' := 1029511952002736007248232974176635300565918649831774365622709911040000000000) (a' := 359664439640343081827423305526298444271818186449026778516608078708127839200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := advance (prime_at 23 89 (by decide) (by decide)) h23
    (r := 89) (m' := 129972472162951143447573914174553124676924460274179316452810240000000000) (a' := 115612872589978383352665505980116331500286735672045041066151256229599200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 := advance (prime_at 24 97 (by decide) (by decide)) h24
    (r := 93) (m' := 14407767671317053923907982948071513654464522810573031421440000000000) (a' := 8812132175840720971698072826918840891749514228388047981342602079200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := advance (prime_at 25 101 (by decide) (by decide)) h25
    (r := 101) (m' := 1412387772896486023322025580636360519014265543630333440000000000) (a' := 947208244785515409019598310965997634115588083655243924810719200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 := advance (prime_at 26 103 (by decide) (by decide)) h26
    (r := 103) (m' := 133131093684276182799700780529395844944317611804160000000000) (a' := 91021663148358141614796455254006963831949108395138997599200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 := advance (prime_at 27 107 (by decide) (by decide)) h27
    (r := 104) (m' := 11963613738702029367334721471009691314191014720000000000) (a' := 5867847413298925289916950065954109068333320809803759200)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 := advance (prime_at 28 109 (by decide) (by decide)) h28
    (r := 100) (m' := 1097579242082754987828873529450430395797340800000000) (a' := 129473356916299552737686702449796420932784719605600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 := advance (prime_at 29 113 (by decide) (by decide)) h29
    (r := 56) (m' := 173448047105365832463475589356894816023600000000) (a' := 169963686985342850527034908306165855531440165600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 := advance (prime_at 30 127 (by decide) (by decide)) h30
    (r := 23) (m' := 59379680624911274379827315767509351600000000) (a' := 47996688860501840225348086372928484232485600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 := advance (prime_at 31 131 (by decide) (by decide)) h31
    (r := 131) (m' := 3460152708170344058028513243255600000000) (a' := 1559311603980482210820296050909947045600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h33 := advance (prime_at 32 137 (by decide) (by decide)) h32
    (r := 110) (m' := 229605355552113076179728815080000000) (a' := 82212342674928348461104519573221600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 := advance (prime_at 33 139 (by decide) (by decide)) h33
    (r := 7) (m' := 235976727186138824439597960000000) (a' := 214657965850988538237186851301600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h35 := advance (prime_at 34 149 (by decide) (by decide)) h34
    (r := 92) (m' := 17214526348565715234870000000) (a' := 7311467159727547916256981600)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h36 := advance (prime_at 35 151 (by decide) (by decide)) h35
    (r := 128) (m' := 890652232438209604453125) (a' := 601260755218691872439100)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h37 := advance (prime_at 36 157 (by decide) (by decide)) h36
    (r := 105) (m' := 54028039577689390625) (a' := 50177222847422151725)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h38 := advance (prime_at 37 163 (by decide) (by decide)) h37
    (r := 125) (m' := 2651682924058375) (a' := 90505504894905)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h39 := advance (prime_at 38 167 (by decide) (by decide)) h38
    (r := 131) (m' := 121208708875) (a' := 64645283680)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h40 := advance (prime_at 39 173 (by decide) (by decide)) h39
    (r := 173) (m' := 4049875) (a' := 3094730)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h41 := advance (prime_at 40 179 (by decide) (by decide)) h40
    (r := 1) (m' := 22625) (a' := 18880)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h41

set_option maxRecDepth 4096 in
theorem counterexample :
    ((partialSum 42).den : ℤ) - (partialSum 42).num ≠ 1 := by
  intro h
  obtain ⟨D, hD, hd, ha⟩ := state41
  have hrem : D % 181 = 18880 % 181 := ha.of_dvd (by decide)
  have hr : 125 = 181 - D % 181 := by rw [hrem]
  have heq := unit_of_claim h
  rw [deficit, prime_at 41 181 (by decide) (by decide), hd, step hD (by decide) hr] at heq
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hNq : (0 : ℚ) < ((D * (D + 125) : ℕ) : ℚ) := by positivity
  have hEq : (0 : ℚ) < ((partialSum 42).den : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (partialSum 42).den_ne_zero
  have hmul : 125 * (partialSum 42).den = D * (D + 125) := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul]
    simpa only [one_mul] using (div_eq_div_iff hNq.ne' hEq.ne').mp heq
  have hmod : D * (D + 125) ≡ 18880 * (18880 + 125) [MOD 125] :=
    (ha.mul (ha.add_right 125)).of_dvd (by decide)
  have hv : 125 ∣ D * (D + 125) := ⟨_, hmul.symm⟩
  exact (by decide : ¬ 125 ∣ 18880 * (18880 + 125)) ((hmod.dvd_iff (dvd_refl 125)).mp hv)

end A375522

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375522.main) := by
  intro h
  exact A375522.counterexample (h 42 (by decide) (by decide) (by decide))
