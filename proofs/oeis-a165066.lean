import OMAStatements.S_oeis_a165066
import Mathlib

namespace BaseSixKaprekar

abbrev Pair := ℕ × ℕ
def gap (p : Pair) := p.2 - p.1

/-- Lower endpoints in ascending order, then the center, then the upper endpoints in reverse. -/
def packed : List Pair → ℕ → ℕ → List ℕ
  | [], c, z => List.replicate z c
  | (i,j)::ps,c,z => i :: (packed ps c z ++ [j])

/-- The uncorrected output has a uniform column rule. One correction at each borrow
boundary yields the ordinary fixed-width difference. -/
def plain : List Pair → ℕ → List ℕ
  | [],z => List.replicate z 5
  | p::ps,z => (5-gap p) :: (plain ps z ++ [gap p])

@[simp] theorem packedLength (ps : List Pair) (c z : ℕ) :
    (packed ps c z).length = 2*ps.length + z := by
  induction ps with
  | nil => simp [packed]
  | cons p ps ih => obtain ⟨i,j⟩ := p; simp [packed,ih]; omega

@[simp] theorem plainLength (ps : List Pair) (z : ℕ) :
    (plain ps z).length = 2*ps.length + z := by
  induction ps with
  | nil => simp [plain]
  | cons p ps ih => simp [plain,ih]; omega

def val (w : List ℕ) : ℤ := (Nat.ofDigits (6:ℕ) w : ℕ)

theorem valBookend (a b : ℕ) (w : List ℕ) :
    val (a :: (w++[b])) = a + 6*val w + 6^(w.length+1)*(b : ℤ) := by
  simp only [val,Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_nil,Nat.cast_zero,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

theorem valFives (z : ℕ) : val (List.replicate z 5) = 6^z-1 := by
  induction z with
  | zero => simp [val]
  | succ z ih =>
    rw [List.replicate_succ]
    change ((5+6*Nat.ofDigits 6 (List.replicate z 5) : ℕ):ℤ)=_
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change 5+6*val (List.replicate z 5)=_
    rw [ih,pow_succ];ring

theorem sortedDifference (ps : List Pair) (c z : ℕ)
    (hp : ∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2-p.1 ≤ 5) :
    val (packed ps c z) - val (packed ps c z).reverse =
      val (plain ps z) + 1 - 6^(ps.length+z) := by
  induction ps with
  | nil => simp [packed,plain,valFives]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have h := hp (a,b) (by simp)
    have I := ih (fun q hq => hp q (by simp [hq]))
    have hg : (gap (a,b) : ℤ) = (b:ℤ)-a := by
      unfold gap
      rw [Nat.cast_sub h.1]
    have hc : ((5-gap (a,b) : ℕ):ℤ) = 5-((b:ℤ)-a) := by
      rw [Nat.cast_sub (show gap (a,b) ≤ 5 from h.2),hg];norm_num
    have er : (a :: (packed ps c z ++ [b])).reverse = b :: ((packed ps c z).reverse ++ [a]) := by simp
    simp only [packed,plain]
    rw [er,valBookend,valBookend,valBookend,List.length_reverse,packedLength,plainLength,List.length_cons]
    rw [hc,hg,Nat.succ_add]
    simp only [pow_succ]
    linear_combination 6*I

end BaseSixKaprekar

namespace BaseSixKaprekar

inductive Nested : ℕ → ℕ → List Pair → ℕ → Prop
  | nil {lo hi c : ℕ} : lo ≤ c → c ≤ hi → Nested lo hi [] c
  | cons {lo hi a b c : ℕ} {ps : List Pair} :
    lo ≤ a → a < b → b ≤ hi → Nested a b ps c → Nested lo hi ((a,b)::ps) c

theorem sortedPacked {w : List ℕ} {lo hi : ℕ} (hlh : lo≤hi)
    (hs : w.Pairwise (· ≤ ·)) (hh : ∀ d ∈ w, lo ≤ d ∧ d ≤ hi) :
    ∃ ps c z, Nested lo hi ps c ∧ w = packed ps c z := by
  induction w using List.bidirectionalRec generalizing lo hi with
  | nil => exact ⟨[],lo,0,.nil le_rfl hlh,rfl⟩
  | singleton d =>
    have h := hh d (by simp)
    exact ⟨[],d,1,.nil h.1 h.2,rfl⟩
  | cons_append a w b ih =>
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    simp only [List.pairwise_cons,List.pairwise_append] at hs
    have hab : a ≤ b := hs.1 b (by simp)
    have hw (d : ℕ) (hd : d ∈ w) : a ≤ d ∧ d ≤ b :=
      ⟨hs.1 d (by simp [hd]),hs.2.2.2 d hd b (by simp)⟩
    by_cases he : a=b
    · subst b
      refine ⟨[],a,(a::(w++[a])).length,.nil ha.1 ha.2,?_⟩
      apply List.eq_replicate_of_mem
      intro d hd
      simp at hd
      rcases hd with rfl | hd | rfl
      · rfl
      · exact le_antisymm (hw _ hd).2 (hw _ hd).1
      · rfl
    · obtain ⟨ps,c,z,hp,hr⟩ := ih hab hs.2.1 hw
      exact ⟨(a,b)::ps,c,z,.cons ha.1 (by omega) hb.2 hp,by simp [packed,hr]⟩

end BaseSixKaprekar

namespace BaseSixKaprekar

def plainWord (g : List ℕ) (z : ℕ) :=
  g.map (5-·) ++ (List.replicate z 5 ++ g.reverse)

theorem plainWord_eq (ps : List Pair) (z : ℕ) :
    plain ps z = plainWord (ps.map gap) z := by
  induction ps with
  | nil => simp [plain,plainWord]
  | cons p ps ih => simp [plain,ih,plainWord,List.append_assoc]

def predHead : List ℕ → List ℕ
  | [] => []
  | d::w => (d-1)::w

def resultWord (d : ℕ) (g : List ℕ) (z : ℕ) :=
  ((6-d) :: (g.map (5-·) ++ List.replicate z 5)) ++ predHead (d::g).reverse

theorem valCons (a : ℕ) (w : List ℕ) :
    val (a::w) = a+6*val w := by
  simp only [val,Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem valAppend (u v : List ℕ) :
    val (u++v) = val u + 6^u.length*val v := by
  simp only [val,Nat.ofDigits_append,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem valPredHead (g : List ℕ) (hne : g ≠ []) (hpos : ∀ t ∈ g, 0<t) :
    val (predHead g) = val g-1 := by
  cases g with
  | nil => contradiction
  | cons a g =>
    have ha := hpos a (by simp)
    simp only [predHead,valCons,Nat.cast_sub (by omega : 1≤a),Nat.cast_one]
    ring

theorem borrowWord (d : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ t ∈ d::g, 0<t ∧ t≤5) :
    val (resultWord d g z) =
    val (plainWord (d::g) z) + 1 - 6^((d::g).length+z) := by
  have hd := h d (by simp)
  have hp := valPredHead (d::g).reverse (by simp) (fun t ht => (h t (List.mem_reverse.mp ht)).1)
  have hlen : (((6-d)::(g.map (5-·) ++ List.replicate z 5)).length) = (d::g).length+z := by
    simp;omega
  have hlen' : (((5-d)::(g.map (5-·) ++ List.replicate z 5)).length) = (d::g).length+z := by
    simp;omega
  have ew : plainWord (d::g) z = ((5-d)::(g.map (5-·)++List.replicate z 5))++(d::g).reverse := by
    simp [plainWord,List.append_assoc]
  rw [resultWord,ew,valAppend,valAppend,hlen,hlen',hp,valCons,valCons]
  have hdiff : ((6-d:ℕ):ℤ)=((5-d:ℕ):ℤ)+1 := by omega
  rw [hdiff];ring

theorem numericalDifference (p : Pair) (ps : List Pair) (c z : ℕ)
    (hp : ∀ q ∈ p::ps, q.1<q.2 ∧ gap q ≤ 5) :
    val (packed (p::ps) c z) - val (packed (p::ps) c z).reverse =
      val (resultWord (gap p) (ps.map gap) z) := by
  have hw : ∀ t ∈ (p::ps).map gap, 0<t ∧ t≤5 := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have hq' := hp q hq
    exact ⟨Nat.sub_pos_of_lt hq'.1,hq'.2⟩
  have h := sortedDifference (p::ps) c z (fun q hq => ⟨(hp q hq).1.le,(hp q hq).2⟩)
  rw [plainWord_eq] at h
  simpa using h.trans (by simpa using (borrowWord (gap p) (ps.map gap) z hw).symm)

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Key := List Pair × ℕ
abbrev Histogram := ℕ → ℤ

def singletonHist (letter : ℕ) (weight : ℤ) : Histogram :=
  fun d => if letter=d then weight else 0

def contributions (f : Pair → Histogram) (pairs : List Pair) (m : ℕ → ℤ) : Histogram :=
  match pairs with
  | [] => 0
  | p::ps => fun d => m 0 * f p d + contributions f ps (fun i => m (i+1)) d

def inPair (p : Pair) (d : ℕ) : ℤ :=
  singletonHist p.1 1 d + singletonHist p.2 1 d

def outPair (p : Pair) (d : ℕ) : ℤ :=
  singletonHist (5-gap p) 1 d + singletonHist (gap p) 1 d

def inHist (k : Key) (m : ℕ → ℤ) (z : ℤ) : Histogram :=
  fun d => contributions inPair k.1 m d + singletonHist k.2 z d

def outHist (k : Key) (m : ℕ → ℤ) (z : ℤ) : Histogram :=
  let top:=gap (k.1.headD (0,0))
  let bottom:=gap (k.1.getLastD (0,0))
  fun d => contributions outPair k.1 m d + singletonHist 5 z d
    - singletonHist (5-top) 1 d + singletonHist (6-top) 1 d
    - singletonHist bottom 1 d + singletonHist (bottom-1) 1 d

def totalPairs (ps : List Pair) (m : ℕ → ℤ) : ℤ :=
  match ps with
  | [] => 0
  | _::rest => m 0 + totalPairs rest (fun i => m (i+1))

def fullWidth (k : Key) (m : ℕ → ℤ) : Prop :=
  1 < gap (k.1.headD (0,0)) ∨ 1 < totalPairs k.1 m

def families (h : Histogram) : Prop :=
  (1 ≤ h 0 ∧ 1 ≤ h 1 ∧ h 1 = h 2 ∧ h 2 = h 3 ∧ h 3 = h 4 ∧ h 0 ≤ h 5 ∧ h 5 < h 0+h 1) ∨
  (h 0 = 0 ∧ h 1 = h 4 ∧ h 2 = h 3 ∧ h 3 = h 5 ∧ 1 ≤ h 2 ∧ h 1 ≤ h 2) ∨
  (h 0 = 1 ∧ h 1 = h 3-1 ∧ h 2 = h 3+1 ∧ h 4 = h 3+1 ∧ h 5 = 0 ∧ 1 ≤ h 3)

def agree (h v : Histogram) : Prop :=
  h 0=v 0 ∧ h 1=v 1 ∧ h 2=v 2 ∧ h 3=v 3 ∧ h 4=v 4 ∧ h 5=v 5

def positiveOn : List Pair → (ℕ → ℤ) → Prop
  | [], _ => True
  | _::ps,m => 1 ≤ m 0 ∧ positiveOn ps (fun i => m (i+1))

def Correct (k : Key) : Prop :=
  ∀ m z, positiveOn k.1 m → 0 ≤ z →
    (agree (inHist k m z) (outHist k m z) ∧ fullWidth k m ↔ families (inHist k m z))

/-- Enumerate distinct nested intervals by a strict bound on their width. -/
def keys (lo hi : ℕ) : ℕ → List Key
  | 0 => (List.range 6).filterMap fun c =>
      if lo ≤ c ∧ c ≤ hi then some ([],c) else none
  | fuel+1 =>
      ((List.range 6).filterMap fun c =>
        if lo ≤ c ∧ c ≤ hi then some ([],c) else none) ++
      ((List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
        if lo ≤ i ∧ i<j ∧ j≤hi ∧ j-i = fuel+1 then
          (keys i j fuel).map fun k => ((i,j)::k.1,k.2)
        else [])
      ++ ((keys lo hi fuel).filter fun k => !k.1.isEmpty)
termination_by fuel => fuel

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Run := Pair × ℕ
def expand (rs : List Run) : List Pair := rs.flatMap fun (p,n) => List.replicate n p
def shape (rs : List Run) : List Pair := rs.map Prod.fst

def admissible (lo hi bound : ℕ) : List Pair → ℕ → Prop
  | [],c => lo ≤ c ∧ c ≤ hi
  | (a,b)::ps,c => lo ≤ a ∧ a<b ∧ b ≤ hi ∧ b-a ≤ bound ∧ admissible a b (b-a-1) ps c

theorem compress {lo hi c : ℕ} {ps : List Pair} (hp : Nested lo hi ps c) :
    ∃ rs : List Run, expand rs = ps ∧ (∀ r ∈ rs, 0<r.2) ∧
      admissible lo hi (hi-lo) (shape rs) c := by
  induction hp with
  | nil hl hh => exact ⟨[],rfl,by simp,hl,hh⟩
  | @cons lo hi a b c ps hl hab hh hn ih =>
    obtain ⟨rs,hr,hm,hs⟩ := ih
    cases rs with
    | nil =>
      refine ⟨[((a,b),1)],?_,by simp,hl,hab,hh,by omega,?_⟩
      · simpa [expand] using congrArg (List.cons (a,b)) hr
      · exact hs
    | cons r rs =>
      obtain ⟨⟨i,j⟩,n⟩ := r
      have hpos := hm ((i,j),n) (by simp)
      have hrest : ∀ r ∈ rs, 0<r.2 := fun r hr => hm r (by simp [hr])
      change a ≤ i ∧ i<j ∧ j ≤ b ∧ j-i ≤ b-a ∧ admissible i j (j-i-1) (shape rs) c at hs
      by_cases eqp : a=i ∧ b=j
      · obtain ⟨rfl,rfl⟩ := eqp
        refine ⟨((a,b),n+1)::rs,?_,?_,hl,hab,hh,by omega,hs.2.2.2.2⟩
        · simpa [expand,List.replicate_succ] using congrArg (List.cons (a,b)) hr
        · simpa using hrest
      · refine ⟨((a,b),1)::((i,j),n)::rs,?_,?_,hl,hab,hh,by omega,hs.1,hs.2.1,hs.2.2.1,by omega,hs.2.2.2.2⟩
        · simpa [expand] using congrArg (List.cons (a,b)) hr
        · simpa using hm

theorem emptyKey {lo hi fuel c : ℕ} (hc : c<6) (hb : lo ≤ c ∧ c ≤ hi) :
    ([],c) ∈ keys lo hi fuel := by
  cases fuel <;> simp [keys,List.mem_filterMap,hb,hc]

theorem keepKey {lo hi f g : ℕ} {p : Pair} {ps : List Pair} {c : ℕ} (hfg : f ≤ g)
    (h : (p::ps,c) ∈ keys lo hi f) : (p::ps,c) ∈ keys lo hi g := by
  induction hfg with
  | refl => exact h
  | step _ ih => simp [keys,ih]

theorem keyMember {lo hi bound c : ℕ} {ps : List Pair} (hh : hi<6)
    (h : admissible lo hi bound ps c) : (ps,c) ∈ keys lo hi bound := by
  induction ps generalizing lo hi bound with
  | nil => exact emptyKey (by have := h.2; omega) h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    change lo ≤ a ∧ a<b ∧ b ≤ hi ∧ b-a ≤ bound ∧ admissible a b (b-a-1) ps c at h
    obtain ⟨ha,hab,hb,hd,ht⟩ := h
    have inner := ih (by omega : b<6) ht
    apply keepKey hd
    have ee : b-a = (b-a-1)+1 := by omega
    rw [ee,keys]
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos ⟨ha,hab,hb,ee⟩]
    exact List.mem_map.mpr ⟨(ps,c),inner,rfl⟩

end BaseSixKaprekar

namespace BaseSixKaprekar

def wordHist (w : List ℕ) (digit : ℕ) : ℤ := (w.count digit : ℕ)
def mu : List Run → ℕ → ℤ
  | [],_ => 0
  | r::_,0 => r.2
  | _::rs,n+1 => mu rs n

theorem wcCons (a : ℕ) (w : List ℕ) (d : ℕ) :
    wordHist (a::w) d = singletonHist a 1 d + wordHist w d := by
  by_cases h : a=d <;> simp_all [wordHist,singletonHist,List.count_cons,add_comm]

theorem wcAppend (u v : List ℕ) (d : ℕ) :
    wordHist (u++v) d = wordHist u d + wordHist v d := by simp [wordHist]

theorem wcRep (a n d : ℕ) : wordHist (List.replicate n a) d = singletonHist a n d := by
  by_cases h : a=d <;> simp_all [wordHist,singletonHist,List.count_replicate]

theorem wcLast (u : List ℕ) (b d : ℕ) :
    wordHist (u++[b]) d = wordHist u d + singletonHist b 1 d := by
  rw [wcAppend,wcCons];simp [wordHist]

theorem listSum (f : Pair → Histogram) (rs : List Run) (d : ℕ) :
    (((expand rs).map (fun p => f p d)).sum) = contributions f (shape rs) (mu rs) d := by
  induction rs with
  | nil => simp [expand,shape,contributions]
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    change (((List.replicate n p ++ expand rs).map _).sum) = _
    simp [shape,contributions,mu,List.sum_replicate,ih,nsmul_eq_mul]

theorem packedCounts (ps : List Pair) (c z d : ℕ) :
    wordHist (packed ps c z) d = (ps.map (fun p => inPair p d)).sum + singletonHist c z d := by
  induction ps with
  | nil => simp [packed,wcRep]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [packed,wcCons,wcLast,ih,List.map_cons,List.sum_cons,inPair]
    ring

theorem plainCounts (ps : List Pair) (z d : ℕ) :
    wordHist (plain ps z) d = (ps.map (fun p => outPair p d)).sum + singletonHist 5 z d := by
  induction ps with
  | nil => simp [plain,wcRep]
  | cons p ps ih =>
    simp only [plain,wcCons,wcLast,ih,List.map_cons,List.sum_cons,outPair]
    ring

theorem inputCounts (rs : List Run) (c z d : ℕ) :
    wordHist (packed (expand rs) c z) d = inHist (shape rs,c) (mu rs) z d := by
  rw [packedCounts,listSum];rfl

theorem predCount (ds : List ℕ) (hne : ds ≠ []) (d : ℕ) :
    wordHist (predHead ds) d = wordHist ds d - singletonHist (ds.headD 0) 1 d +
      singletonHist (ds.headD 0-1) 1 d := by
  cases ds with
  | nil => contradiction
  | cons a ds => simp [predHead,wcCons];ring

theorem resultCount (a : ℕ) (g : List ℕ) (z d : ℕ) :
    wordHist (resultWord a g z) d = wordHist (plainWord (a::g) z) d -
      singletonHist (5-a) 1 d + singletonHist (6-a) 1 d -
      singletonHist ((a::g).reverse.headD 0) 1 d +
      singletonHist ((a::g).reverse.headD 0-1) 1 d := by
  have p := predCount (a::g).reverse (by simp) d
  have e : plainWord (a::g) z =
      ((5-a)::(g.map (5-·)++List.replicate z 5))++(a::g).reverse := by simp [plainWord,List.append_assoc]
  rw [e,resultWord,wcAppend,wcAppend,p,wcCons,wcCons];ring

theorem muPositive (rs : List Run) (h : ∀ r ∈ rs, 0<r.2) : positiveOn (shape rs) (mu rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨by have := h r (by simp); simp [mu]; omega,ih (fun q hq => h q (by simp [hq]))⟩

theorem pairCount (rs : List Run) : ((expand rs).length : ℤ) = totalPairs (shape rs) (mu rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    change ((List.replicate n p ++ expand rs).length : ℤ) = _
    simp [shape,totalPairs,mu,ih]

end BaseSixKaprekar

namespace BaseSixKaprekar

@[simp] theorem predLength (w : List ℕ) : (predHead w).length = w.length := by
  cases w <;> simp [predHead]

theorem resultLength (a : ℕ) (g : List ℕ) (z : ℕ) :
    (resultWord a g z).length = 2*(g.length+1)+z := by simp [resultWord];omega

theorem predAppend (w : List ℕ) (hne : w ≠ []) (v : List ℕ) :
    predHead (w++v) = predHead w ++ v := by cases w <;> simp_all [predHead]

theorem resultLast (a : ℕ) (g : List ℕ) (z : ℕ) :
    (resultWord a g z).getLast? = some (if g=[] then a-1 else a) := by
  cases g with
  | nil => rw [resultWord,List.getLast?_append]; rfl
  | cons j g =>
    have e : predHead ((a::j::g).reverse) = predHead ((j::g).reverse)++[a] := by
      rw [List.reverse_cons,predAppend _ (by simp)]
    rw [resultWord,List.getLast?_append,e,List.getLast?_append];simp

theorem predBound (w : List ℕ) (h : ∀ a ∈ w, a<6) : ∀ a ∈ predHead w, a<6 := by
  cases w with
  | nil => simp [predHead]
  | cons b w =>
    have hb := h b (by simp)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h _ (by simp [ha])

theorem resultBound (a : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ b ∈ a::g, 0<b ∧ b≤5) :
    ∀ b ∈ resultWord a g z, b<6 := by
  have ha := h a (by simp)
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_cons.mp hb with rfl | hb
    · omega
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      omega
    · have he := List.eq_of_mem_replicate hb
      omega
  · apply predBound _ _ _ hb
    intro i hi
    have := (h i (List.mem_reverse.mp hi)).2
    omega

theorem resultDigits (a : ℕ) (g : List ℕ) (z : ℕ) (h : ∀ b ∈ a::g, 0<b ∧ b≤5)
    (hw : 1<a ∨ g≠[]) :
    Nat.digits 6 (Nat.ofDigits 6 (resultWord a g z)) = resultWord a g z := by
  apply Nat.digits_ofDigits _ (by decide) _ (resultBound _ _ _ h)
  intro hn
  have ha := h a (by simp)
  have he := resultLast a g z
  rw [List.getLast?_eq_some_getLast hn] at he
  split_ifs at he <;> simp_all <;> omega

end BaseSixKaprekar

namespace BaseSixKaprekar

theorem expandedEnds (rs : List Run) (h : ∀ r ∈ rs, 0<r.2) :
    (expand rs).head? = (shape rs).head? ∧ (expand rs).getLast? = (shape rs).getLast? := by
  induction rs with
  | nil => simp [expand,shape]
  | cons r rs ih =>
    obtain ⟨p,n⟩ := r
    have hp := h (p,n) (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    cases n with
    | zero => simp at hp
    | succ n =>
      change (List.replicate (n+1) p ++ expand rs).head? = (p::shape rs).head? ∧
        (List.replicate (n+1) p ++ expand rs).getLast? = (p::shape rs).getLast?
      constructor
      · simp [List.replicate_succ]
      · rw [List.getLast?_append,hr.2,List.getLast?_replicate]
        cases shape rs with
        | nil => simp
        | cons q qs => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil q qs)]

theorem headGap {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) : gap ((shape rs).headD (0,0)) = gap a := by
  have h := (expandedEnds rs hp).1
  rw [he] at h
  simp [List.headD_eq_head?_getD,←h]

theorem lastGap {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) :
    ((gap a :: ps.map gap).reverse).headD 0 = gap ((shape rs).getLastD (0,0)) := by
  change ((List.map gap (a::ps)).reverse).headD 0 = _
  have h := (expandedEnds rs hp).2
  rw [he] at h
  simp only [List.headD_eq_head?_getD,List.head?_reverse,List.getLast?_map,List.getLastD_eq_getLast?,h]
  cases (shape rs).getLast? <;> rfl

theorem outputCounts {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) (c z d : ℕ) :
    wordHist (resultWord (gap a) (ps.map gap) z) d = outHist (shape rs,c) (mu rs) z d := by
  have hg := headGap he hp
  have hl := lastGap he hp
  have ev := resultCount (gap a) (ps.map gap) z d
  have e : plainWord (gap a :: ps.map gap) z = plain (expand rs) z := by
    rw [he,plainWord_eq];rfl
  rw [e,plainCounts,listSum,hl] at ev
  unfold outHist
  rw [hg]
  exact ev

theorem widthEquiv {a : Pair} {ps : List Pair} {rs : List Run} (he : expand rs=a::ps)
    (hp : ∀ r ∈ rs, 0<r.2) (c : ℕ) :
    fullWidth (shape rs,c) (mu rs) ↔ 1 < gap a ∨ ps ≠ [] := by
  simp only [fullWidth,headGap he hp,←pairCount,he,List.length_cons]
  cases ps <;> simp

end BaseSixKaprekar

namespace BaseSixKaprekar

def ordered (s : List ℕ) : ℕ := Nat.ofDigits 6 s - Nat.ofDigits 6 s.reverse

theorem nestedDigits {lo hi c : ℕ} {ps : List Pair} (h : Nested lo hi ps c) (hb : hi<6) :
    ∀ q ∈ ps, q.1<q.2 ∧ gap q≤5 := by
  induction h with
  | nil => simp
  | @cons lo hi a b c ps ha hab hh h ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hab,by dsimp [gap];omega⟩
    · exact ih (by omega) q hq

theorem producedValue (a : Pair) (ps : List Pair) (c z : ℕ)
    (h : ∀ q ∈ a::ps, q.1<q.2 ∧ gap q ≤ 5) :
    ordered (packed (a::ps) c z) = Nat.ofDigits 6 (resultWord (gap a) (ps.map gap) z) := by
  have he := numericalDifference a ps c z h
  unfold val at he
  unfold ordered
  omega

theorem digitsLengthBound (w : List ℕ) (h : ∀ a ∈ w, a<6) :
    (Nat.digits 6 (Nat.ofDigits 6 w)).length ≤ w.length := by
  let v := Nat.ofDigits 6 w
  have hv : v < 6^w.length := Nat.ofDigits_lt_base_pow_length (by decide) h
  change (Nat.digits 6 v).length ≤ w.length
  by_contra! hh
  have hn : v ≠ 0 := by intro hn; simp [hn] at hh
  have ht := Nat.base_pow_length_digits_le 6 v (by decide) hn
  have hl : 6^(w.length+1) ≤ 6^(Nat.digits 6 v).length := Nat.pow_le_pow_right (by decide) hh
  rw [pow_succ] at hl
  omega

theorem agreeIffPerm {u w : List ℕ} (hu : ∀ a ∈ u, a<6) (hw : ∀ a ∈ w, a<6) :
    agree (wordHist u) (wordHist w) ↔ u.Perm w := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    apply List.perm_iff_count.mpr
    intro a
    by_cases h : a<6
    · unfold wordHist at *
      interval_cases a <;> omega
    · have gu : a ∉ u := fun e => h (hu _ e)
      have gw : a ∉ w := fun e => h (hw _ e)
      simp [List.count_eq_zero.mpr gu,List.count_eq_zero.mpr gw]
  · intro hp
    have eq (j : ℕ) : wordHist u j = wordHist w j := by
      unfold wordHist
      rw [hp.count_eq j]
    exact ⟨eq 0,eq 1,eq 2,eq 3,eq 4,eq 5⟩

theorem sortedOutput (w : List ℕ) :
    w.insertionSort (· ≥ ·) = (w.insertionSort (· ≤ ·)).reverse := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
  · exact List.pairwise_reverse.mpr (List.pairwise_insertionSort (· ≤ ·) w)
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort _ _).symm.trans (List.reverse_perm _).symm)

theorem sortSame {w v : List ℕ} (hp : w.Perm v) (hs : v.Pairwise (· ≤ ·)) :
    w.insertionSort (· ≤ ·) = v :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) hs ((List.perm_insertionSort _ _).trans hp)

end BaseSixKaprekar

namespace BaseSixKaprekar

theorem uniformNotFamily (c z : ℕ) (hc : c<6)
    (checker : ∀ k ∈ keys 0 5 5, Correct k) :
    ¬ families (wordHist (List.replicate z c)) := by
  have ck := checker ([],c) (emptyKey hc ⟨by omega,by omega⟩) (mu []) z trivial (by omega)
  have he : wordHist (List.replicate z c) = inHist ([],c) (mu []) z :=
    funext (inputCounts [] c z)
  rw [he]
  intro h
  have f := (ck.mpr h).2
  norm_num [fullWidth,gap,totalPairs] at f

theorem widthOfPerm {p : Pair} {ps : List Pair} {c z : ℕ}
    (h : ∀ t ∈ gap p :: ps.map gap, 0<t ∧ t≤5)
    (perm : (Nat.digits 6 (Nat.ofDigits 6 (resultWord (gap p) (ps.map gap) z))).Perm
      (packed (p::ps) c z)) : 1<gap p ∨ ps≠[] := by
  by_contra! hc
  obtain ⟨hd,rfl⟩ := hc
  have hp : gap p = 1 := by have := h (gap p) (by simp);omega
  have e : resultWord (gap p) ([].map gap) z = (5::List.replicate z 5)++[0] := by
    simp [hp,resultWord,predHead]
  have len := perm.length_eq
  rw [e,Nat.ofDigits_append_zero,packedLength] at len
  have bound := digitsLengthBound (5::List.replicate z 5) (by simp)
  simp at len bound
  omega

theorem sortedClassification (w : List ℕ) (hn : w ≠ []) (hs : w.Pairwise (· ≤ ·))
    (digits : ∀ d ∈ w, d<6) (checker : ∀ k ∈ keys 0 5 5, Correct k) :
    (Nat.digits 6 (ordered w)).Perm w ↔ families (wordHist w) := by
  obtain ⟨ps,c,z,nest,rfl⟩ := sortedPacked (lo:=0) (hi:=5) (by decide) hs
    (fun t ht => ⟨by omega,by have := digits t ht;omega⟩)
  cases ps with
  | nil =>
    cases nest with
    | nil hl hh =>
      have hf := uniformNotFamily c z (by omega) checker
      have hz : z ≠ 0 := fun e => hn (by simp [packed,e])
      simpa [packed,ordered,hz] using hf
  | cons p ps =>
    obtain ⟨rs,he,hpos,hsig⟩ := compress nest
    have legal := nestedDigits nest (by decide)
    have glegal : ∀ t ∈ gap p :: ps.map gap, 0<t ∧ t≤5 := by
      change ∀ t ∈ (p::ps).map gap, _
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact ⟨Nat.sub_pos_of_lt (legal q hq).1,(legal q hq).2⟩
    have ck := checker (shape rs,c) (keyMember (by decide) hsig) (mu rs) z
      (muPositive rs hpos) (by omega)
    have hin : wordHist (packed (p::ps) c z) = inHist (shape rs,c) (mu rs) z := by
      rw [←he];exact funext (inputCounts rs c z)
    have hout : wordHist (resultWord (gap p) (ps.map gap) z) = outHist (shape rs,c) (mu rs) z :=
      funext (outputCounts he hpos c z)
    have hr := producedValue p ps c z legal
    rw [hr]
    rw [←hin,←hout, widthEquiv he hpos] at ck
    constructor
    · intro perm
      have wid := widthOfPerm glegal perm
      have wid' : 1<gap p ∨ ps.map gap ≠ [] := by simpa using wid
      rw [resultDigits _ _ _ glegal wid'] at perm
      exact ck.mp ⟨(agreeIffPerm digits (resultBound _ _ _ glegal)).mpr perm.symm,wid⟩
    · intro hf
      obtain ⟨ha,hw⟩ := ck.mpr hf
      have wid : 1<gap p ∨ ps.map gap ≠ [] := by simpa using hw
      rw [resultDigits _ _ _ glegal wid]
      exact ((agreeIffPerm digits (resultBound _ _ _ glegal)).mp ha).symm

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Vector := Fin 6 → ℕ
def spell (h : Vector) : List ℕ :=
  List.replicate (h 0) 0 ++ List.replicate (h 1) 1 ++ List.replicate (h 2) 2 ++
  List.replicate (h 3) 3 ++ List.replicate (h 4) 4 ++ List.replicate (h 5) 5
def sampleVector (w : List ℕ) : Vector := fun i => w.count (i:ℕ)
def extend (h : Vector) : Histogram := fun i => if hi : i<6 then h ⟨i,hi⟩ else 0

theorem spellSorted (h : Vector) : (spell h).Pairwise (· ≤ ·) := by
  simp [spell,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
  grind

theorem spellBound (h : Vector) : ∀ d ∈ spell h, d<6 := by
  simp [spell,List.mem_replicate]
  omega

theorem spellCount (h : Vector) : wordHist (spell h) = extend h := by
  funext i
  by_cases hi : i<6
  · interval_cases i <;> simp [spell,wordHist,extend,List.count_replicate]
  · have no : i ∉ spell h := fun hmem => hi (spellBound h _ hmem)
    simp [wordHist,extend,hi,List.count_eq_zero.mpr no]

theorem extendSample (w : List ℕ) (hb : ∀ d ∈ w, d<6) : extend (sampleVector w) = wordHist w := by
  funext i
  by_cases hi : i<6
  · simp [extend,hi,sampleVector,wordHist]
  · have he : i ∉ w := fun h => hi (hb _ h)
    simp [extend,hi,wordHist,List.count_eq_zero.mpr he]

theorem spellSample (w : List ℕ) (hs : w.Pairwise (· ≤ ·)) (hb : ∀ d ∈ w, d<6) :
    spell (sampleVector w) = w := by
  apply List.Perm.eq_of_pairwise' (spellSorted _) hs
  apply List.perm_iff_count.mpr
  intro i
  have h := congrFun ((spellCount _).trans (extendSample w hb)) i
  unfold wordHist at h
  exact_mod_cast h

inductive Code
  | sym (a s v : ℕ)
  | triad (w : ℕ)
  | nonzero (u w : ℕ)
  | single (t : ℕ)
deriving DecidableEq

def profile : Code → Vector
  | .sym a s v => ![a+1,v+s+1,v+s+1,v+s+1,v+s+1,a+v+1]
  | .triad w => ![0,0,w+1,w+1,0,w+1]
  | .nonzero u w => ![0,u+1,u+w+1,u+w+1,u+1,u+w+1]
  | .single t => ![1,t,t+2,t+1,t+2,0]

def decode (h : Vector) : Code :=
  if h 0=0 then
    if h 1=0 then .triad (h 2 - 1) else .nonzero (h 1-1) (h 2-h 1)
  else if h 5=0 then .single (h 3-1)
  else .sym (h 0-1) (h 1-(h 5-h 0)-1) (h 5-h 0)

def codeSize : Code → ℕ
  | .sym a s v => 2*a+4*s+5*v+6
  | .triad w => 3*w+3
  | .nonzero u w => 5*u+3*w+5
  | .single t => 4*t+6

def codeWord (p : Code) := spell (profile p)
def codeValue (p : Code) := ordered (codeWord p)

theorem inverseProfile (p : Code) : decode (profile p) = p := by
  cases p <;> simp [decode,profile] <;> omega

theorem profileFamilies (p : Code) : families (extend (profile p)) := by
  cases p <;> norm_num [profile,extend,families] <;> omega

theorem recoverProfile (h : Vector) (hf : families (extend h)) : profile (decode h) = h := by
  have aux (a b c d e f : ℕ) (hf : families (extend ![a,b,c,d,e,f])) :
      profile (decode ![a,b,c,d,e,f]) = ![a,b,c,d,e,f] := by
    norm_num [families,extend] at hf
    funext i
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases he : f=0 <;> fin_cases i <;> simp [decode,profile,ha,hb,he] <;> omega
  let v : Vector := ![h 0,h 1,h 2,h 3,h 4,h 5]
  have e : h = v := by funext i;fin_cases i <;> rfl
  exact (congrArg (fun z => profile (decode z)) e).trans ((aux _ _ _ _ _ _ (e ▸ hf)).trans e.symm)

theorem wordSize (p : Code) : (codeWord p).length = codeSize p := by
  cases p <;> simp [codeWord,spell,codeSize,profile] <;> omega

theorem codePositive (p : Code) : 0 < codeSize p := by cases p <;> simp [codeSize]

end BaseSixKaprekar

namespace BaseSixKaprekar


abbrev Box : List ℕ → Type
  | [] => Unit
  | _::ws => ℕ × Box ws

/-- The stored weight is one less than the positive weight of the coordinate. -/
def degree : (ws : List ℕ) → Box ws → ℕ
  | [],_ => 0
  | w::ws,(t,rest) => (w+1)*t + degree ws rest

noncomputable def boxes : (ws : List ℕ) → ℕ → Finset (Box ws)
  | [],n => if n=0 then {()} else ∅
  | w::ws,n => by
    classical
    exact (Finset.range (n+1)).biUnion fun t =>
      if (w+1)*t ≤ n then (boxes ws (n-(w+1)*t)).image (Prod.mk t) else ∅

theorem memBoxes (ws : List ℕ) (n : ℕ) (x : Box ws) : x ∈ boxes ws n ↔ degree ws x = n := by
  classical
  induction ws generalizing n with
  | nil =>
    cases x
    by_cases h : n=0 <;> simp_all [boxes,degree,eq_comm]
  | cons w ws ih =>
    obtain ⟨s,r⟩ := x
    simp only [boxes,Finset.mem_biUnion,Finset.mem_range,degree]
    constructor
    · rintro ⟨t,ht,h⟩
      split at h
      · obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
        cases he
        have := (ih _ _).mp hu
        omega
      · contradiction
    · intro h
      have hs : s ≤ (w+1)*s := by rw [Nat.add_mul];simp
      refine ⟨s,by omega,?_⟩
      rw [if_pos (by omega)]
      apply Finset.mem_image.mpr
      exact ⟨r,(ih _ _).mpr (by omega),rfl⟩

noncomputable def numBoxes (ws : List ℕ) (n : ℕ) := (boxes ws n).card

theorem countStep (w : ℕ) (ws : List ℕ) (n : ℕ) :
    numBoxes (w::ws) n = numBoxes ws n + if w+1≤n then numBoxes (w::ws) (n-(w+1)) else 0 := by
  classical
  let left : Box ws ↪ Box (w::ws) := ⟨Prod.mk 0,fun _ _ h => (Prod.mk.inj h).2⟩
  let bump : Box (w::ws) ↪ Box (w::ws) :=
    ⟨fun v => (v.1+1,v.2),fun ⟨a,b⟩ ⟨c,d⟩ h => by
      change (a+1,b) = (c+1,d) at h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact Prod.ext (by omega) h2⟩
  let pos := if w+1≤n then (boxes (w::ws) (n-(w+1))).map bump else ∅
  have leftMember (t : ℕ) (r : Box ws) :
      (t,r) ∈ (boxes ws n).map left ↔ t=0 ∧ degree ws r=n := by
    constructor
    · intro hm
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hm
      change (0,q)=(t,r) at he
      cases he
      exact ⟨rfl,(memBoxes ws n _).mp hq⟩
    · rintro ⟨rfl,hq⟩
      exact Finset.mem_map.mpr ⟨r,(memBoxes ws n _).mpr hq,rfl⟩
  have rightMember (t : ℕ) (r : Box ws) (h : w+1≤n) :
      (t,r) ∈ pos ↔ ∃ j, j+1=t ∧ (w+1)*j+degree ws r=n-(w+1) := by
    rw [show pos=(boxes (w::ws) (n-(w+1))).map bump from if_pos h]
    constructor
    · intro hm
      obtain ⟨⟨j,q⟩,hq,he⟩ := Finset.mem_map.mp hm
      change (j+1,q)=(t,r) at he
      cases he
      exact ⟨j,rfl,(memBoxes (w::ws) _ _).mp hq⟩
    · rintro ⟨j,rfl,hj⟩
      exact Finset.mem_map.mpr ⟨(j,r),(memBoxes (w::ws) _ _).mpr hj,rfl⟩
  have partition : boxes (w::ws) n = (boxes ws n).map left ∪ pos := by
    ext x
    obtain ⟨t,r⟩ := x
    rw [memBoxes (w::ws) n (t,r),Finset.mem_union,leftMember]
    change (w+1)*t+degree ws r=n ↔ _
    by_cases h : w+1≤n
    · rw [rightMember t r h]
      cases t with
      | zero => simp
      | succ t => simp [Nat.mul_succ];omega
    · rw [show pos=∅ from if_neg h]
      simp only [Finset.notMem_empty,or_false]
      cases t with
      | zero => simp
      | succ t => simp [Nat.mul_succ];omega
  have disj : Disjoint ((boxes ws n).map left) pos := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp hx
    dsimp only [pos] at hp
    split at hp
    · obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_map.mp hp
      change (i+1,j)=(0,r) at he
      exact Nat.succ_ne_zero i (congrArg Prod.fst he)
    · contradiction
  unfold numBoxes
  rw [partition,Finset.card_union_of_disjoint disj,Finset.card_map]
  by_cases h : w+1≤n <;> simp [pos,h]

open PowerSeries
noncomputable def boxGF (ws : List ℕ) : PowerSeries ℤ := mk fun n => (numBoxes ws n : ℤ)

theorem boxGF_nil : boxGF [] = 1 := by
  ext n
  cases n <;> simp [boxGF,numBoxes,boxes]

theorem boxGF_cons (w : ℕ) (ws : List ℕ) :
    boxGF (w::ws) * (1-X^(w+1)) = boxGF ws := by
  ext n
  rw [mul_sub,mul_one,mul_comm _ (X^(w+1)),map_sub,coeff_X_pow_mul']
  simp only [boxGF,coeff_mk]
  have h := countStep w ws n
  split_ifs at * <;> rw [h] <;> push_cast <;> ring

end BaseSixKaprekar

namespace BaseSixKaprekar

abbrev Checked := ∀ k ∈ keys 0 5 5, Correct k
def actualMap (x : ℕ) := ordered ((Nat.digits 6 x).insertionSort (· ≤ ·))

theorem realizes (p : Code) (ck : Checked) : (Nat.digits 6 (codeValue p)).Perm (codeWord p) := by
  have hp : codeWord p ≠ [] := by
    intro h
    have ha := wordSize p
    have hb := codePositive p
    simp [h] at ha
    omega
  apply (sortedClassification _ hp (spellSorted _) (spellBound _) ck).mpr
  rw [codeWord,spellCount]
  exact profileFamilies p

theorem realizeFixed (p : Code) (ck : Checked) : actualMap (codeValue p) = codeValue p := by
  unfold actualMap
  rw [sortSame (realizes p ck) (spellSorted _)]
  rfl

theorem realizeLength (p : Code) (ck : Checked) :
    (Nat.digits 6 (codeValue p)).length = codeSize p := (realizes p ck).length_eq.trans (wordSize p)

theorem valuePos (p : Code) (ck : Checked) : 0<codeValue p := by
  have h := realizeLength p ck
  have w := codePositive p
  by_contra! he
  have e : codeValue p = 0 := by omega
  simp [e] at h
  omega

theorem codeInjective (ck : Checked) : Function.Injective codeValue := by
  intro p q e
  have hp := realizes p ck
  rw [e] at hp
  have hperm := hp.symm.trans (realizes q ck)
  have hv : profile p = profile q := by
    funext i
    have h := hperm.count_eq (i:ℕ)
    change (codeWord p).count (i:ℕ) = (codeWord q).count (i:ℕ) at h
    have hh : wordHist (codeWord p) i = wordHist (codeWord q) i := by
      unfold wordHist; exact_mod_cast h
    simpa [codeWord,spellCount,extend] using hh
  simpa [inverseProfile] using congrArg decode hv

theorem represented {x : ℕ} (hx : 0<x) (he : actualMap x=x) (ck : Checked) :
    ∃ p, codeValue p=x := by
  let w := (Nat.digits 6 x).insertionSort (· ≤ ·)
  have hs : w.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hp : w.Perm (Nat.digits 6 x) := List.perm_insertionSort _ _
  have hn : w ≠ [] := by
    intro h
    have e := hp.length_eq
    simp [h] at e
    have ee : Nat.digits 6 x=[] := List.length_eq_zero_iff.mp e.symm
    have ht := Nat.ofDigits_digits 6 x
    simp [ee] at ht
    omega
  have hb : ∀ a ∈ w, a<6 := fun a ha => Nat.digits_lt_base (by decide) (hp.mem_iff.mp ha)
  have hx' : ordered w=x := he
  have hm := (sortedClassification w hn hs hb ck).mp (by simpa [hx'] using hp.symm)
  let v := sampleVector w
  have hc : profile (decode v)=v := recoverProfile _ (by simpa [v,extendSample _ hb] using hm)
  refine ⟨decode v,?_⟩
  simpa [codeValue,codeWord,hc,v,spellSample _ hs hb] using hx'

end BaseSixKaprekar

namespace BaseSixKaprekar

def symEmb : Box [1,3,4] ↪ Code where
  toFun v := .sym v.1 v.2.1 v.2.2.1
  inj' := by rintro ⟨a,b,c,⟨⟩⟩ ⟨d,e,f,⟨⟩⟩ h; cases h; rfl

def triadEmb : Box [2] ↪ Code where
  toFun v := .triad v.1
  inj' := by rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h; cases h; rfl

def nonzeroEmb : Box [4,2] ↪ Code where
  toFun v := .nonzero v.1 v.2.1
  inj' := by rintro ⟨a,b,⟨⟩⟩ ⟨c,d,⟨⟩⟩ h; cases h; rfl

def singleEmb : Box [3] ↪ Code where
  toFun v := .single v.1
  inj' := by rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h; cases h; rfl

noncomputable def part (ws : List ℕ) (off n : ℕ) (e : Box ws ↪ Code) :=
  if off≤n then (boxes ws (n-off)).map e else ∅

noncomputable def shifted (ws : List ℕ) (off n : ℕ) :=
  if off≤n then numBoxes ws (n-off) else 0

theorem partCard (ws : List ℕ) (off n : ℕ) (e : Box ws ↪ Code) :
    (part ws off n e).card = shifted ws off n := by
  by_cases h : off≤n <;> simp [part,shifted,numBoxes,h]

theorem partMem {ws : List ℕ} {off n : ℕ} {e : Box ws ↪ Code} {p : Code} :
    p ∈ part ws off n e ↔ ∃ x, degree ws x+off=n ∧ e x=p := by
  by_cases h : off≤n
  · simp only [part,if_pos h,Finset.mem_map,memBoxes]
    constructor <;> rintro ⟨x,hx,he⟩ <;> exact ⟨x,by omega,he⟩
  · simp only [part,if_neg h,Finset.notMem_empty,false_iff,not_exists]
    intro x he
    omega

noncomputable def candidates (n : ℕ) : Finset Code :=
  (part [1,3,4] 6 n symEmb ∪ part [2] 3 n triadEmb) ∪
  (part [4,2] 5 n nonzeroEmb ∪ part [3] 6 n singleEmb)

theorem candidatesMem (p : Code) (n : ℕ) : p ∈ candidates n ↔ codeSize p=n := by
  simp only [candidates,Finset.mem_union,partMem]
  constructor
  · rintro ((⟨⟨a,b,c,⟨⟩⟩,h,rfl⟩ | ⟨⟨a,⟨⟩⟩,h,rfl⟩) | (⟨⟨a,b,⟨⟩⟩,h,rfl⟩ | ⟨⟨a,⟨⟩⟩,h,rfl⟩))
    · change 2*a+4*b+5*c+6=n
      simp [degree] at h
      omega
    · change 3*a+3=n
      simp [degree] at h
      omega
    · change 5*a+3*b+5=n
      simp [degree] at h
      omega
    · change 4*a+6=n
      simp [degree] at h
      omega
  · intro h
    cases p with
    | sym a s v => exact Or.inl (Or.inl ⟨(a,s,v,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | triad w => exact Or.inl (Or.inr ⟨(w,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | nonzero u w => exact Or.inr (Or.inl ⟨(u,w,()),by simp [degree,codeSize] at *;omega,rfl⟩)
    | single t => exact Or.inr (Or.inr ⟨(t,()),by simp [degree,codeSize] at *;omega,rfl⟩)

def tag : Code → ℕ
  | .sym .. => 0
  | .triad .. => 1
  | .nonzero .. => 2
  | .single .. => 3

theorem partTag {ws : List ℕ} {off n : ℕ} {e : Box ws ↪ Code} {k : ℕ}
    (t : ∀ x, tag (e x)=k) {p : Code} (h : p ∈ part ws off n e) : tag p=k := by
  obtain ⟨x,_,rfl⟩ := partMem.mp h
  exact t x

theorem candidatesCard (n : ℕ) : (candidates n).card =
    shifted [1,3,4] 6 n + shifted [2] 3 n + (shifted [4,2] 5 n + shifted [3] 6 n) := by
  have hs {p} (h : p∈part [1,3,4] 6 n symEmb) := partTag (k:=0) (fun _ => rfl) h
  have ht {p} (h : p∈part [2] 3 n triadEmb) := partTag (k:=1) (fun _ => rfl) h
  have hz {p} (h : p∈part [4,2] 5 n nonzeroEmb) := partTag (k:=2) (fun _ => rfl) h
  have hi {p} (h : p∈part [3] 6 n singleEmb) := partTag (k:=3) (fun _ => rfl) h
  unfold candidates
  repeat rw [Finset.card_union_of_disjoint]
  · simp only [partCard]
  all_goals
    apply Finset.disjoint_left.mpr
    try simp only [Finset.mem_union]
    grind

end BaseSixKaprekar

namespace BaseSixKaprekar

open Classical in
noncomputable def actualFin (n : ℕ) :=
  (Finset.range (6^n)).filter fun x => (n=1 ∨ 6^(n-1)≤x) ∧ actualMap x=x

theorem powerWindow {x n : ℕ} (hx : 0<x) :
    (x<6^n ∧ (n=1 ∨ 6^(n-1)≤x)) ↔ (Nat.digits 6 x).length = n := by
  let l := (Nat.digits 6 x).length
  have hl : 0<l := by
    by_contra! h
    have he : Nat.digits 6 x = [] := List.length_eq_zero_iff.mp (by change l=0;omega)
    have hval := Nat.ofDigits_digits 6 x
    simp [he] at hval
    omega
  have hupper : x<6^l := Nat.lt_base_pow_length_digits (by decide)
  have hlower : 6^l ≤ 6*x := Nat.base_pow_length_digits_le _ _ (by decide) (by omega)
  change _ ↔ l=n
  constructor
  · rintro ⟨hu,hd⟩
    have hn : l≤n := by
      by_contra! h
      have h' : 6^(n+1)≤6^l := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at h'
      omega
    rcases hd with rfl | hd
    · omega
    · by_contra! h
      have h' : 6^l ≤ 6^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · rintro rfl
    refine ⟨hupper,Or.inr ?_⟩
    have h : l = (l-1)+1 := by omega
    rw [h,pow_succ] at hlower
    omega

theorem actualMem (n x : ℕ) : x ∈ actualFin n ↔
    (x=0 ∧ n=1) ∨ (0<x ∧ actualMap x=x ∧ (Nat.digits 6 x).length=n) := by
  simp only [actualFin,Finset.mem_filter,Finset.mem_range]
  by_cases hx : x=0
  · subst x
    simp [actualMap,ordered]
  · have hn : 0<x := by omega
    have h := powerWindow (n:=n) hn
    tauto

theorem formalCount (ck : Checked) (n : ℕ) :
    (actualFin n).card = (if n=1 then 1 else 0) + (candidates n).card := by
  classical
  let emb : Code ↪ ℕ := ⟨codeValue,codeInjective ck⟩
  let base : Finset ℕ := if n=1 then {0} else ∅
  have baseMem (x : ℕ) : x∈base ↔ x=0 ∧ n=1 := by
    by_cases h : n=1 <;> simp [base,h]
  have candMem (x : ℕ) : x ∈ (candidates n).map emb ↔
      0<x ∧ actualMap x=x ∧ (Nat.digits 6 x).length=n := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact ⟨valuePos p ck,realizeFixed p ck,(realizeLength p ck).trans ((candidatesMem _ _).mp hp)⟩
    · rintro ⟨hp,hf,hl⟩
      obtain ⟨p,rfl⟩ := represented hp hf ck
      exact Finset.mem_map.mpr ⟨p,(candidatesMem _ _).mpr ((realizeLength p ck).symm.trans hl),rfl⟩
  have sets : actualFin n = base ∪ (candidates n).map emb := by
    ext x
    rw [actualMem,Finset.mem_union,baseMem,candMem]
  have disj : Disjoint base ((candidates n).map emb) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hl hr
    obtain ⟨rfl,_⟩ := (baseMem x).mp hl
    exact Nat.lt_irrefl 0 ((candMem 0).mp hr).1
  rw [sets,Finset.card_union_of_disjoint disj,Finset.card_map]
  by_cases h : n=1 <;> simp [base,h]

end BaseSixKaprekar

namespace BaseSixKaprekar
open PowerSeries

noncomputable def shiftedAux (ws : List ℕ) (k n : ℕ) := if k ≤ n then numBoxes ws (n-k) else 0

theorem coeffShift (ws : List ℕ) (k n : ℕ) :
    coeff n (X^k*boxGF ws) = (shiftedAux ws k n : ℤ) := by
  rw [coeff_X_pow_mul']
  by_cases h : k≤n <;> simp [boxGF,shiftedAux,h]

theorem seriesFromCounts (f : ℕ → ℕ) (hc : ∀ n, f n = (if n=1 then 1 else 0) +
      (shiftedAux [1,3,4] 6 n + shiftedAux [2] 3 n + (shiftedAux [4,2] 5 n + shiftedAux [3] 6 n))) :
    let A := mk fun n => (f n : ℤ)
    A*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
      X*(-X^14+X^8-X^5+X^4-X^2-X-1) := by
  let A := mk fun n => (f n : ℤ)
  let x : PowerSeries ℤ := X
  let D (k : ℕ) := 1-x^k
  have base : A = x + (x^6*boxGF [1,3,4]+x^3*boxGF [2]+(x^5*boxGF [4,2]+x^6*boxGF [3])) := by
    ext n
    simp only [A,x,coeff_mk,map_add,coeffShift,coeff_X]
    rw [hc n]
    split_ifs <;> push_cast <;> ring
  have s : boxGF [1,3,4]*(D 2*D 4*D 5)=1 := by
    calc _ = ((boxGF [1,3,4]*D 2)*D 4)*D 5 := by ring
         _ = 1 := by rw [boxGF_cons 1 [3,4],boxGF_cons 3 [4],boxGF_cons 4 [],boxGF_nil]
  have t : boxGF [2]*D 3=1 := (boxGF_cons 2 []).trans boxGF_nil
  have u : boxGF [4,2]*(D 5*D 3)=1 := by
    rw [←mul_assoc,boxGF_cons 4 [2],t]
  have v : boxGF [3]*D 4=1 := (boxGF_cons 3 []).trans boxGF_nil
  let M := D 2*D 3*D 4*D 5
  have nonzero : M≠0 := by
    intro hp
    have bad := congrArg (fun p : PowerSeries ℤ => constantCoeff p) hp
    norm_num [M,D,x] at bad
  have e : A*M = (x-1)*M + x^6*D 3 + D 2*D 4 + x^6*D 2*D 3*D 5 := by
    rw [base]
    dsimp [M,D] at *
    linear_combination x^6*(1-x^3)*s + x^3*(1-x^2)*(1-x^4)*(1-x^5)*t +
      x^5*(1-x^2)*(1-x^4)*u + x^6*(1-x^2)*(1-x^3)*(1-x^5)*v
  change A*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)) =
    x*(-x^14+x^8-x^5+x^4-x^2-x-1)
  apply mul_right_cancel₀ nonzero
  calc (A*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)))*M =
      (A*M)*((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)) := by ring
    _ = _ := by rw [e];dsimp [M,D];ring

end BaseSixKaprekar

namespace BaseSixKaprekar
open PowerSeries

theorem recurrenceFromSeries (f : ℕ → ℕ)
    (hg : (mk fun n => (f n : ℤ))*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
        X*(-X^14+X^8-X^5+X^4-X^2-X-1)) (n : ℕ) (hn : 15<n) :
    (f n : ℤ) = -(f (n-1) : ℤ) + f (n-3) + 2*f (n-4) + 2*f (n-5) + f (n-6) -
      f (n-7) - 2*f (n-8) - 2*f (n-9) - f (n-10) + f (n-12) + f (n-13) := by
  let A := mk fun n => (f n : ℤ)
  have e : A*((X-1)^3*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1)) =
      -A-X^1*A+X^3*A+(2:ℕ) • (X^4*A)+(2:ℕ) • (X^5*A)+X^6*A-
        X^7*A-(2:ℕ) • (X^8*A)-(2:ℕ) • (X^9*A)-X^10*A+X^12*A+X^13*A := by
    simp only [nsmul_eq_mul];norm_num;ring
  have num : (X*(-X^14+X^8-X^5+X^4-X^2-X-1) : PowerSeries ℤ) =
      -X^15+X^9-X^6+X^5-X^3-X^2-X^1 := by ring
  change A*_=_ at hg
  rw [e,num] at hg
  have he := congrArg (coeff n) hg
  simp only [map_sub,map_add,map_neg,map_nsmul,coeff_X_pow_mul',coeff_X_pow,A,coeff_mk] at he
  have low (k : ℕ) (h : k≤15) : k≤n := by omega
  have ne (k : ℕ) (h : k≤15) : n≠k := by omega
  simp only [if_pos (low 1 (by decide)),if_pos (low 3 (by decide)),if_pos (low 4 (by decide)),
    if_pos (low 5 (by decide)),if_pos (low 6 (by decide)),if_pos (low 7 (by decide)),
    if_pos (low 8 (by decide)),if_pos (low 9 (by decide)),if_pos (low 10 (by decide)),
    if_pos (low 12 (by decide)),if_pos (low 13 (by decide)),if_neg (ne 15 (by decide)),
    if_neg (ne 9 (by decide)),if_neg (ne 6 (by decide)),if_neg (ne 5 (by decide)),
    if_neg (ne 3 (by decide)),if_neg (ne 2 (by decide)),if_neg (ne 1 (by decide)),
    nsmul_eq_mul] at he
  norm_num at he
  omega

end BaseSixKaprekar

namespace BaseSixKaprekar

private theorem correct000 : Correct ([],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct001 : Correct ([],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct002 : Correct ([],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct003 : Correct ([],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct004 : Correct ([],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct005 : Correct ([],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct006 : Correct ([(0,5)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct007 : Correct ([(0,5)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct008 : Correct ([(0,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct009 : Correct ([(0,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct010 : Correct ([(0,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct011 : Correct ([(0,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct012 : Correct ([(0,5),(0,4)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct013 : Correct ([(0,5),(0,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct014 : Correct ([(0,5),(0,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct015 : Correct ([(0,5),(0,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block0 : List Key := [([],0),([],1),([],2),([],3),([],4),([],5),([(0,5)],0),([(0,5)],1),([(0,5)],2),([(0,5)],3),([(0,5)],4),([(0,5)],5),([(0,5),(0,4)],0),([(0,5),(0,4)],1),([(0,5),(0,4)],2),([(0,5),(0,4)],3)]
private theorem checkedBlock0 : ∀ k ∈ block0, Correct k := by
  intro key h
  simp only [block0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct000
  · exact correct001
  · exact correct002
  · exact correct003
  · exact correct004
  · exact correct005
  · exact correct006
  · exact correct007
  · exact correct008
  · exact correct009
  · exact correct010
  · exact correct011
  · exact correct012
  · exact correct013
  · exact correct014
  · exact correct015
private theorem correct016 : Correct ([(0,5),(0,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct017 : Correct ([(0,5),(0,4),(0,3)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct018 : Correct ([(0,5),(0,4),(0,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct019 : Correct ([(0,5),(0,4),(0,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct020 : Correct ([(0,5),(0,4),(0,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct021 : Correct ([(0,5),(0,4),(0,3),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct022 : Correct ([(0,5),(0,4),(0,3),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct023 : Correct ([(0,5),(0,4),(0,3),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct024 : Correct ([(0,5),(0,4),(0,3),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct025 : Correct ([(0,5),(0,4),(0,3),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct026 : Correct ([(0,5),(0,4),(0,3),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct027 : Correct ([(0,5),(0,4),(0,3),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct028 : Correct ([(0,5),(0,4),(0,3),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct029 : Correct ([(0,5),(0,4),(0,3),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct030 : Correct ([(0,5),(0,4),(0,3),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct031 : Correct ([(0,5),(0,4),(0,3),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block1 : List Key := [([(0,5),(0,4)],4),([(0,5),(0,4),(0,3)],0),([(0,5),(0,4),(0,3)],1),([(0,5),(0,4),(0,3)],2),([(0,5),(0,4),(0,3)],3),([(0,5),(0,4),(0,3),(0,2)],0),([(0,5),(0,4),(0,3),(0,2)],1),([(0,5),(0,4),(0,3),(0,2)],2),([(0,5),(0,4),(0,3),(0,2),(0,1)],0),([(0,5),(0,4),(0,3),(0,2),(0,1)],1),([(0,5),(0,4),(0,3),(0,2),(1,2)],1),([(0,5),(0,4),(0,3),(0,2),(1,2)],2),([(0,5),(0,4),(0,3),(1,3)],1),([(0,5),(0,4),(0,3),(1,3)],2),([(0,5),(0,4),(0,3),(1,3)],3),([(0,5),(0,4),(0,3),(1,3),(1,2)],1)]
private theorem checkedBlock1 : ∀ k ∈ block1, Correct k := by
  intro key h
  simp only [block1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct016
  · exact correct017
  · exact correct018
  · exact correct019
  · exact correct020
  · exact correct021
  · exact correct022
  · exact correct023
  · exact correct024
  · exact correct025
  · exact correct026
  · exact correct027
  · exact correct028
  · exact correct029
  · exact correct030
  · exact correct031
private theorem correct032 : Correct ([(0,5),(0,4),(0,3),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct033 : Correct ([(0,5),(0,4),(0,3),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct034 : Correct ([(0,5),(0,4),(0,3),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct035 : Correct ([(0,5),(0,4),(0,3),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct036 : Correct ([(0,5),(0,4),(0,3),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct037 : Correct ([(0,5),(0,4),(0,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct038 : Correct ([(0,5),(0,4),(0,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct039 : Correct ([(0,5),(0,4),(0,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct040 : Correct ([(0,5),(0,4),(0,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct041 : Correct ([(0,5),(0,4),(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct042 : Correct ([(0,5),(0,4),(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct043 : Correct ([(0,5),(0,4),(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct044 : Correct ([(0,5),(0,4),(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct045 : Correct ([(0,5),(0,4),(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct046 : Correct ([(0,5),(0,4),(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct047 : Correct ([(0,5),(0,4),(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block2 : List Key := [([(0,5),(0,4),(0,3),(1,3),(1,2)],2),([(0,5),(0,4),(0,3),(1,3),(2,3)],2),([(0,5),(0,4),(0,3),(1,3),(2,3)],3),([(0,5),(0,4),(0,3),(0,1)],0),([(0,5),(0,4),(0,3),(0,1)],1),([(0,5),(0,4),(0,3),(1,2)],1),([(0,5),(0,4),(0,3),(1,2)],2),([(0,5),(0,4),(0,3),(2,3)],2),([(0,5),(0,4),(0,3),(2,3)],3),([(0,5),(0,4),(1,4)],1),([(0,5),(0,4),(1,4)],2),([(0,5),(0,4),(1,4)],3),([(0,5),(0,4),(1,4)],4),([(0,5),(0,4),(1,4),(1,3)],1),([(0,5),(0,4),(1,4),(1,3)],2),([(0,5),(0,4),(1,4),(1,3)],3)]
private theorem checkedBlock2 : ∀ k ∈ block2, Correct k := by
  intro key h
  simp only [block2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct032
  · exact correct033
  · exact correct034
  · exact correct035
  · exact correct036
  · exact correct037
  · exact correct038
  · exact correct039
  · exact correct040
  · exact correct041
  · exact correct042
  · exact correct043
  · exact correct044
  · exact correct045
  · exact correct046
  · exact correct047
private theorem correct048 : Correct ([(0,5),(0,4),(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct049 : Correct ([(0,5),(0,4),(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct050 : Correct ([(0,5),(0,4),(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct051 : Correct ([(0,5),(0,4),(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct052 : Correct ([(0,5),(0,4),(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct053 : Correct ([(0,5),(0,4),(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct054 : Correct ([(0,5),(0,4),(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct055 : Correct ([(0,5),(0,4),(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct056 : Correct ([(0,5),(0,4),(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct057 : Correct ([(0,5),(0,4),(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct058 : Correct ([(0,5),(0,4),(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct059 : Correct ([(0,5),(0,4),(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct060 : Correct ([(0,5),(0,4),(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct061 : Correct ([(0,5),(0,4),(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct062 : Correct ([(0,5),(0,4),(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct063 : Correct ([(0,5),(0,4),(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block3 : List Key := [([(0,5),(0,4),(1,4),(1,3),(1,2)],1),([(0,5),(0,4),(1,4),(1,3),(1,2)],2),([(0,5),(0,4),(1,4),(1,3),(2,3)],2),([(0,5),(0,4),(1,4),(1,3),(2,3)],3),([(0,5),(0,4),(1,4),(2,4)],2),([(0,5),(0,4),(1,4),(2,4)],3),([(0,5),(0,4),(1,4),(2,4)],4),([(0,5),(0,4),(1,4),(2,4),(2,3)],2),([(0,5),(0,4),(1,4),(2,4),(2,3)],3),([(0,5),(0,4),(1,4),(2,4),(3,4)],3),([(0,5),(0,4),(1,4),(2,4),(3,4)],4),([(0,5),(0,4),(1,4),(1,2)],1),([(0,5),(0,4),(1,4),(1,2)],2),([(0,5),(0,4),(1,4),(2,3)],2),([(0,5),(0,4),(1,4),(2,3)],3),([(0,5),(0,4),(1,4),(3,4)],3)]
private theorem checkedBlock3 : ∀ k ∈ block3, Correct k := by
  intro key h
  simp only [block3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct048
  · exact correct049
  · exact correct050
  · exact correct051
  · exact correct052
  · exact correct053
  · exact correct054
  · exact correct055
  · exact correct056
  · exact correct057
  · exact correct058
  · exact correct059
  · exact correct060
  · exact correct061
  · exact correct062
  · exact correct063
private theorem correct064 : Correct ([(0,5),(0,4),(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct065 : Correct ([(0,5),(0,4),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct066 : Correct ([(0,5),(0,4),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct067 : Correct ([(0,5),(0,4),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct068 : Correct ([(0,5),(0,4),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct069 : Correct ([(0,5),(0,4),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct070 : Correct ([(0,5),(0,4),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct071 : Correct ([(0,5),(0,4),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct072 : Correct ([(0,5),(0,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct073 : Correct ([(0,5),(0,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct074 : Correct ([(0,5),(0,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct075 : Correct ([(0,5),(0,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct076 : Correct ([(0,5),(0,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct077 : Correct ([(0,5),(0,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct078 : Correct ([(0,5),(0,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct079 : Correct ([(0,5),(0,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block4 : List Key := [([(0,5),(0,4),(1,4),(3,4)],4),([(0,5),(0,4),(0,2)],0),([(0,5),(0,4),(0,2)],1),([(0,5),(0,4),(0,2)],2),([(0,5),(0,4),(0,2),(0,1)],0),([(0,5),(0,4),(0,2),(0,1)],1),([(0,5),(0,4),(0,2),(1,2)],1),([(0,5),(0,4),(0,2),(1,2)],2),([(0,5),(0,4),(1,3)],1),([(0,5),(0,4),(1,3)],2),([(0,5),(0,4),(1,3)],3),([(0,5),(0,4),(1,3),(1,2)],1),([(0,5),(0,4),(1,3),(1,2)],2),([(0,5),(0,4),(1,3),(2,3)],2),([(0,5),(0,4),(1,3),(2,3)],3),([(0,5),(0,4),(2,4)],2)]
private theorem checkedBlock4 : ∀ k ∈ block4, Correct k := by
  intro key h
  simp only [block4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct064
  · exact correct065
  · exact correct066
  · exact correct067
  · exact correct068
  · exact correct069
  · exact correct070
  · exact correct071
  · exact correct072
  · exact correct073
  · exact correct074
  · exact correct075
  · exact correct076
  · exact correct077
  · exact correct078
  · exact correct079
private theorem correct080 : Correct ([(0,5),(0,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct081 : Correct ([(0,5),(0,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct082 : Correct ([(0,5),(0,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct083 : Correct ([(0,5),(0,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct084 : Correct ([(0,5),(0,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct085 : Correct ([(0,5),(0,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct086 : Correct ([(0,5),(0,4),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct087 : Correct ([(0,5),(0,4),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct088 : Correct ([(0,5),(0,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct089 : Correct ([(0,5),(0,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct090 : Correct ([(0,5),(0,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct091 : Correct ([(0,5),(0,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct092 : Correct ([(0,5),(0,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct093 : Correct ([(0,5),(0,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct094 : Correct ([(0,5),(1,5)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct095 : Correct ([(0,5),(1,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block5 : List Key := [([(0,5),(0,4),(2,4)],3),([(0,5),(0,4),(2,4)],4),([(0,5),(0,4),(2,4),(2,3)],2),([(0,5),(0,4),(2,4),(2,3)],3),([(0,5),(0,4),(2,4),(3,4)],3),([(0,5),(0,4),(2,4),(3,4)],4),([(0,5),(0,4),(0,1)],0),([(0,5),(0,4),(0,1)],1),([(0,5),(0,4),(1,2)],1),([(0,5),(0,4),(1,2)],2),([(0,5),(0,4),(2,3)],2),([(0,5),(0,4),(2,3)],3),([(0,5),(0,4),(3,4)],3),([(0,5),(0,4),(3,4)],4),([(0,5),(1,5)],1),([(0,5),(1,5)],2)]
private theorem checkedBlock5 : ∀ k ∈ block5, Correct k := by
  intro key h
  simp only [block5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct080
  · exact correct081
  · exact correct082
  · exact correct083
  · exact correct084
  · exact correct085
  · exact correct086
  · exact correct087
  · exact correct088
  · exact correct089
  · exact correct090
  · exact correct091
  · exact correct092
  · exact correct093
  · exact correct094
  · exact correct095
private theorem correct096 : Correct ([(0,5),(1,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct097 : Correct ([(0,5),(1,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct098 : Correct ([(0,5),(1,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct099 : Correct ([(0,5),(1,5),(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct100 : Correct ([(0,5),(1,5),(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct101 : Correct ([(0,5),(1,5),(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct102 : Correct ([(0,5),(1,5),(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct103 : Correct ([(0,5),(1,5),(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct104 : Correct ([(0,5),(1,5),(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct105 : Correct ([(0,5),(1,5),(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct106 : Correct ([(0,5),(1,5),(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct107 : Correct ([(0,5),(1,5),(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct108 : Correct ([(0,5),(1,5),(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct109 : Correct ([(0,5),(1,5),(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct110 : Correct ([(0,5),(1,5),(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct111 : Correct ([(0,5),(1,5),(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block6 : List Key := [([(0,5),(1,5)],3),([(0,5),(1,5)],4),([(0,5),(1,5)],5),([(0,5),(1,5),(1,4)],1),([(0,5),(1,5),(1,4)],2),([(0,5),(1,5),(1,4)],3),([(0,5),(1,5),(1,4)],4),([(0,5),(1,5),(1,4),(1,3)],1),([(0,5),(1,5),(1,4),(1,3)],2),([(0,5),(1,5),(1,4),(1,3)],3),([(0,5),(1,5),(1,4),(1,3),(1,2)],1),([(0,5),(1,5),(1,4),(1,3),(1,2)],2),([(0,5),(1,5),(1,4),(1,3),(2,3)],2),([(0,5),(1,5),(1,4),(1,3),(2,3)],3),([(0,5),(1,5),(1,4),(2,4)],2),([(0,5),(1,5),(1,4),(2,4)],3)]
private theorem checkedBlock6 : ∀ k ∈ block6, Correct k := by
  intro key h
  simp only [block6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct096
  · exact correct097
  · exact correct098
  · exact correct099
  · exact correct100
  · exact correct101
  · exact correct102
  · exact correct103
  · exact correct104
  · exact correct105
  · exact correct106
  · exact correct107
  · exact correct108
  · exact correct109
  · exact correct110
  · exact correct111
private theorem correct112 : Correct ([(0,5),(1,5),(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct113 : Correct ([(0,5),(1,5),(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct114 : Correct ([(0,5),(1,5),(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct115 : Correct ([(0,5),(1,5),(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct116 : Correct ([(0,5),(1,5),(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct117 : Correct ([(0,5),(1,5),(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct118 : Correct ([(0,5),(1,5),(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct119 : Correct ([(0,5),(1,5),(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct120 : Correct ([(0,5),(1,5),(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct121 : Correct ([(0,5),(1,5),(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct122 : Correct ([(0,5),(1,5),(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct123 : Correct ([(0,5),(1,5),(2,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct124 : Correct ([(0,5),(1,5),(2,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct125 : Correct ([(0,5),(1,5),(2,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct126 : Correct ([(0,5),(1,5),(2,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct127 : Correct ([(0,5),(1,5),(2,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block7 : List Key := [([(0,5),(1,5),(1,4),(2,4)],4),([(0,5),(1,5),(1,4),(2,4),(2,3)],2),([(0,5),(1,5),(1,4),(2,4),(2,3)],3),([(0,5),(1,5),(1,4),(2,4),(3,4)],3),([(0,5),(1,5),(1,4),(2,4),(3,4)],4),([(0,5),(1,5),(1,4),(1,2)],1),([(0,5),(1,5),(1,4),(1,2)],2),([(0,5),(1,5),(1,4),(2,3)],2),([(0,5),(1,5),(1,4),(2,3)],3),([(0,5),(1,5),(1,4),(3,4)],3),([(0,5),(1,5),(1,4),(3,4)],4),([(0,5),(1,5),(2,5)],2),([(0,5),(1,5),(2,5)],3),([(0,5),(1,5),(2,5)],4),([(0,5),(1,5),(2,5)],5),([(0,5),(1,5),(2,5),(2,4)],2)]
private theorem checkedBlock7 : ∀ k ∈ block7, Correct k := by
  intro key h
  simp only [block7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct112
  · exact correct113
  · exact correct114
  · exact correct115
  · exact correct116
  · exact correct117
  · exact correct118
  · exact correct119
  · exact correct120
  · exact correct121
  · exact correct122
  · exact correct123
  · exact correct124
  · exact correct125
  · exact correct126
  · exact correct127
private theorem correct128 : Correct ([(0,5),(1,5),(2,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct129 : Correct ([(0,5),(1,5),(2,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct130 : Correct ([(0,5),(1,5),(2,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct131 : Correct ([(0,5),(1,5),(2,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct132 : Correct ([(0,5),(1,5),(2,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct133 : Correct ([(0,5),(1,5),(2,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct134 : Correct ([(0,5),(1,5),(2,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct135 : Correct ([(0,5),(1,5),(2,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct136 : Correct ([(0,5),(1,5),(2,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct137 : Correct ([(0,5),(1,5),(2,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct138 : Correct ([(0,5),(1,5),(2,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct139 : Correct ([(0,5),(1,5),(2,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct140 : Correct ([(0,5),(1,5),(2,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct141 : Correct ([(0,5),(1,5),(2,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct142 : Correct ([(0,5),(1,5),(2,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct143 : Correct ([(0,5),(1,5),(2,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block8 : List Key := [([(0,5),(1,5),(2,5),(2,4)],3),([(0,5),(1,5),(2,5),(2,4)],4),([(0,5),(1,5),(2,5),(2,4),(2,3)],2),([(0,5),(1,5),(2,5),(2,4),(2,3)],3),([(0,5),(1,5),(2,5),(2,4),(3,4)],3),([(0,5),(1,5),(2,5),(2,4),(3,4)],4),([(0,5),(1,5),(2,5),(3,5)],3),([(0,5),(1,5),(2,5),(3,5)],4),([(0,5),(1,5),(2,5),(3,5)],5),([(0,5),(1,5),(2,5),(3,5),(3,4)],3),([(0,5),(1,5),(2,5),(3,5),(3,4)],4),([(0,5),(1,5),(2,5),(3,5),(4,5)],4),([(0,5),(1,5),(2,5),(3,5),(4,5)],5),([(0,5),(1,5),(2,5),(2,3)],2),([(0,5),(1,5),(2,5),(2,3)],3),([(0,5),(1,5),(2,5),(3,4)],3)]
private theorem checkedBlock8 : ∀ k ∈ block8, Correct k := by
  intro key h
  simp only [block8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct128
  · exact correct129
  · exact correct130
  · exact correct131
  · exact correct132
  · exact correct133
  · exact correct134
  · exact correct135
  · exact correct136
  · exact correct137
  · exact correct138
  · exact correct139
  · exact correct140
  · exact correct141
  · exact correct142
  · exact correct143
private theorem correct144 : Correct ([(0,5),(1,5),(2,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct145 : Correct ([(0,5),(1,5),(2,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct146 : Correct ([(0,5),(1,5),(2,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct147 : Correct ([(0,5),(1,5),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct148 : Correct ([(0,5),(1,5),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct149 : Correct ([(0,5),(1,5),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct150 : Correct ([(0,5),(1,5),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct151 : Correct ([(0,5),(1,5),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct152 : Correct ([(0,5),(1,5),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct153 : Correct ([(0,5),(1,5),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct154 : Correct ([(0,5),(1,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct155 : Correct ([(0,5),(1,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct156 : Correct ([(0,5),(1,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct157 : Correct ([(0,5),(1,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct158 : Correct ([(0,5),(1,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct159 : Correct ([(0,5),(1,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block9 : List Key := [([(0,5),(1,5),(2,5),(3,4)],4),([(0,5),(1,5),(2,5),(4,5)],4),([(0,5),(1,5),(2,5),(4,5)],5),([(0,5),(1,5),(1,3)],1),([(0,5),(1,5),(1,3)],2),([(0,5),(1,5),(1,3)],3),([(0,5),(1,5),(1,3),(1,2)],1),([(0,5),(1,5),(1,3),(1,2)],2),([(0,5),(1,5),(1,3),(2,3)],2),([(0,5),(1,5),(1,3),(2,3)],3),([(0,5),(1,5),(2,4)],2),([(0,5),(1,5),(2,4)],3),([(0,5),(1,5),(2,4)],4),([(0,5),(1,5),(2,4),(2,3)],2),([(0,5),(1,5),(2,4),(2,3)],3),([(0,5),(1,5),(2,4),(3,4)],3)]
private theorem checkedBlock9 : ∀ k ∈ block9, Correct k := by
  intro key h
  simp only [block9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct144
  · exact correct145
  · exact correct146
  · exact correct147
  · exact correct148
  · exact correct149
  · exact correct150
  · exact correct151
  · exact correct152
  · exact correct153
  · exact correct154
  · exact correct155
  · exact correct156
  · exact correct157
  · exact correct158
  · exact correct159
private theorem correct160 : Correct ([(0,5),(1,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct161 : Correct ([(0,5),(1,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct162 : Correct ([(0,5),(1,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct163 : Correct ([(0,5),(1,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct164 : Correct ([(0,5),(1,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct165 : Correct ([(0,5),(1,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct166 : Correct ([(0,5),(1,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct167 : Correct ([(0,5),(1,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct168 : Correct ([(0,5),(1,5),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct169 : Correct ([(0,5),(1,5),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct170 : Correct ([(0,5),(1,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct171 : Correct ([(0,5),(1,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct172 : Correct ([(0,5),(1,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct173 : Correct ([(0,5),(1,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct174 : Correct ([(0,5),(1,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct175 : Correct ([(0,5),(1,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block10 : List Key := [([(0,5),(1,5),(2,4),(3,4)],4),([(0,5),(1,5),(3,5)],3),([(0,5),(1,5),(3,5)],4),([(0,5),(1,5),(3,5)],5),([(0,5),(1,5),(3,5),(3,4)],3),([(0,5),(1,5),(3,5),(3,4)],4),([(0,5),(1,5),(3,5),(4,5)],4),([(0,5),(1,5),(3,5),(4,5)],5),([(0,5),(1,5),(1,2)],1),([(0,5),(1,5),(1,2)],2),([(0,5),(1,5),(2,3)],2),([(0,5),(1,5),(2,3)],3),([(0,5),(1,5),(3,4)],3),([(0,5),(1,5),(3,4)],4),([(0,5),(1,5),(4,5)],4),([(0,5),(1,5),(4,5)],5)]
private theorem checkedBlock10 : ∀ k ∈ block10, Correct k := by
  intro key h
  simp only [block10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct160
  · exact correct161
  · exact correct162
  · exact correct163
  · exact correct164
  · exact correct165
  · exact correct166
  · exact correct167
  · exact correct168
  · exact correct169
  · exact correct170
  · exact correct171
  · exact correct172
  · exact correct173
  · exact correct174
  · exact correct175
private theorem correct176 : Correct ([(0,5),(0,3)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct177 : Correct ([(0,5),(0,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct178 : Correct ([(0,5),(0,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct179 : Correct ([(0,5),(0,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct180 : Correct ([(0,5),(0,3),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct181 : Correct ([(0,5),(0,3),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct182 : Correct ([(0,5),(0,3),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct183 : Correct ([(0,5),(0,3),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct184 : Correct ([(0,5),(0,3),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct185 : Correct ([(0,5),(0,3),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct186 : Correct ([(0,5),(0,3),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct187 : Correct ([(0,5),(0,3),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct188 : Correct ([(0,5),(0,3),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct189 : Correct ([(0,5),(0,3),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct190 : Correct ([(0,5),(0,3),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct191 : Correct ([(0,5),(0,3),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block11 : List Key := [([(0,5),(0,3)],0),([(0,5),(0,3)],1),([(0,5),(0,3)],2),([(0,5),(0,3)],3),([(0,5),(0,3),(0,2)],0),([(0,5),(0,3),(0,2)],1),([(0,5),(0,3),(0,2)],2),([(0,5),(0,3),(0,2),(0,1)],0),([(0,5),(0,3),(0,2),(0,1)],1),([(0,5),(0,3),(0,2),(1,2)],1),([(0,5),(0,3),(0,2),(1,2)],2),([(0,5),(0,3),(1,3)],1),([(0,5),(0,3),(1,3)],2),([(0,5),(0,3),(1,3)],3),([(0,5),(0,3),(1,3),(1,2)],1),([(0,5),(0,3),(1,3),(1,2)],2)]
private theorem checkedBlock11 : ∀ k ∈ block11, Correct k := by
  intro key h
  simp only [block11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct176
  · exact correct177
  · exact correct178
  · exact correct179
  · exact correct180
  · exact correct181
  · exact correct182
  · exact correct183
  · exact correct184
  · exact correct185
  · exact correct186
  · exact correct187
  · exact correct188
  · exact correct189
  · exact correct190
  · exact correct191
private theorem correct192 : Correct ([(0,5),(0,3),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct193 : Correct ([(0,5),(0,3),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct194 : Correct ([(0,5),(0,3),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct195 : Correct ([(0,5),(0,3),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct196 : Correct ([(0,5),(0,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct197 : Correct ([(0,5),(0,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct198 : Correct ([(0,5),(0,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct199 : Correct ([(0,5),(0,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct200 : Correct ([(0,5),(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct201 : Correct ([(0,5),(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct202 : Correct ([(0,5),(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct203 : Correct ([(0,5),(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct204 : Correct ([(0,5),(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct205 : Correct ([(0,5),(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct206 : Correct ([(0,5),(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct207 : Correct ([(0,5),(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block12 : List Key := [([(0,5),(0,3),(1,3),(2,3)],2),([(0,5),(0,3),(1,3),(2,3)],3),([(0,5),(0,3),(0,1)],0),([(0,5),(0,3),(0,1)],1),([(0,5),(0,3),(1,2)],1),([(0,5),(0,3),(1,2)],2),([(0,5),(0,3),(2,3)],2),([(0,5),(0,3),(2,3)],3),([(0,5),(1,4)],1),([(0,5),(1,4)],2),([(0,5),(1,4)],3),([(0,5),(1,4)],4),([(0,5),(1,4),(1,3)],1),([(0,5),(1,4),(1,3)],2),([(0,5),(1,4),(1,3)],3),([(0,5),(1,4),(1,3),(1,2)],1)]
private theorem checkedBlock12 : ∀ k ∈ block12, Correct k := by
  intro key h
  simp only [block12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct192
  · exact correct193
  · exact correct194
  · exact correct195
  · exact correct196
  · exact correct197
  · exact correct198
  · exact correct199
  · exact correct200
  · exact correct201
  · exact correct202
  · exact correct203
  · exact correct204
  · exact correct205
  · exact correct206
  · exact correct207
private theorem correct208 : Correct ([(0,5),(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct209 : Correct ([(0,5),(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct210 : Correct ([(0,5),(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct211 : Correct ([(0,5),(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct212 : Correct ([(0,5),(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct213 : Correct ([(0,5),(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct214 : Correct ([(0,5),(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct215 : Correct ([(0,5),(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct216 : Correct ([(0,5),(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct217 : Correct ([(0,5),(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct218 : Correct ([(0,5),(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct219 : Correct ([(0,5),(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct220 : Correct ([(0,5),(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct221 : Correct ([(0,5),(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct222 : Correct ([(0,5),(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct223 : Correct ([(0,5),(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block13 : List Key := [([(0,5),(1,4),(1,3),(1,2)],2),([(0,5),(1,4),(1,3),(2,3)],2),([(0,5),(1,4),(1,3),(2,3)],3),([(0,5),(1,4),(2,4)],2),([(0,5),(1,4),(2,4)],3),([(0,5),(1,4),(2,4)],4),([(0,5),(1,4),(2,4),(2,3)],2),([(0,5),(1,4),(2,4),(2,3)],3),([(0,5),(1,4),(2,4),(3,4)],3),([(0,5),(1,4),(2,4),(3,4)],4),([(0,5),(1,4),(1,2)],1),([(0,5),(1,4),(1,2)],2),([(0,5),(1,4),(2,3)],2),([(0,5),(1,4),(2,3)],3),([(0,5),(1,4),(3,4)],3),([(0,5),(1,4),(3,4)],4)]
private theorem checkedBlock13 : ∀ k ∈ block13, Correct k := by
  intro key h
  simp only [block13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct208
  · exact correct209
  · exact correct210
  · exact correct211
  · exact correct212
  · exact correct213
  · exact correct214
  · exact correct215
  · exact correct216
  · exact correct217
  · exact correct218
  · exact correct219
  · exact correct220
  · exact correct221
  · exact correct222
  · exact correct223
private theorem correct224 : Correct ([(0,5),(2,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct225 : Correct ([(0,5),(2,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct226 : Correct ([(0,5),(2,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct227 : Correct ([(0,5),(2,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct228 : Correct ([(0,5),(2,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct229 : Correct ([(0,5),(2,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct230 : Correct ([(0,5),(2,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct231 : Correct ([(0,5),(2,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct232 : Correct ([(0,5),(2,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct233 : Correct ([(0,5),(2,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct234 : Correct ([(0,5),(2,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct235 : Correct ([(0,5),(2,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct236 : Correct ([(0,5),(2,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct237 : Correct ([(0,5),(2,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct238 : Correct ([(0,5),(2,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct239 : Correct ([(0,5),(2,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block14 : List Key := [([(0,5),(2,5)],2),([(0,5),(2,5)],3),([(0,5),(2,5)],4),([(0,5),(2,5)],5),([(0,5),(2,5),(2,4)],2),([(0,5),(2,5),(2,4)],3),([(0,5),(2,5),(2,4)],4),([(0,5),(2,5),(2,4),(2,3)],2),([(0,5),(2,5),(2,4),(2,3)],3),([(0,5),(2,5),(2,4),(3,4)],3),([(0,5),(2,5),(2,4),(3,4)],4),([(0,5),(2,5),(3,5)],3),([(0,5),(2,5),(3,5)],4),([(0,5),(2,5),(3,5)],5),([(0,5),(2,5),(3,5),(3,4)],3),([(0,5),(2,5),(3,5),(3,4)],4)]
private theorem checkedBlock14 : ∀ k ∈ block14, Correct k := by
  intro key h
  simp only [block14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct224
  · exact correct225
  · exact correct226
  · exact correct227
  · exact correct228
  · exact correct229
  · exact correct230
  · exact correct231
  · exact correct232
  · exact correct233
  · exact correct234
  · exact correct235
  · exact correct236
  · exact correct237
  · exact correct238
  · exact correct239
private theorem correct240 : Correct ([(0,5),(2,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct241 : Correct ([(0,5),(2,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct242 : Correct ([(0,5),(2,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct243 : Correct ([(0,5),(2,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct244 : Correct ([(0,5),(2,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct245 : Correct ([(0,5),(2,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct246 : Correct ([(0,5),(2,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct247 : Correct ([(0,5),(2,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct248 : Correct ([(0,5),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct249 : Correct ([(0,5),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct250 : Correct ([(0,5),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct251 : Correct ([(0,5),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct252 : Correct ([(0,5),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct253 : Correct ([(0,5),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct254 : Correct ([(0,5),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct255 : Correct ([(0,5),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block15 : List Key := [([(0,5),(2,5),(3,5),(4,5)],4),([(0,5),(2,5),(3,5),(4,5)],5),([(0,5),(2,5),(2,3)],2),([(0,5),(2,5),(2,3)],3),([(0,5),(2,5),(3,4)],3),([(0,5),(2,5),(3,4)],4),([(0,5),(2,5),(4,5)],4),([(0,5),(2,5),(4,5)],5),([(0,5),(0,2)],0),([(0,5),(0,2)],1),([(0,5),(0,2)],2),([(0,5),(0,2),(0,1)],0),([(0,5),(0,2),(0,1)],1),([(0,5),(0,2),(1,2)],1),([(0,5),(0,2),(1,2)],2),([(0,5),(1,3)],1)]
private theorem checkedBlock15 : ∀ k ∈ block15, Correct k := by
  intro key h
  simp only [block15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct240
  · exact correct241
  · exact correct242
  · exact correct243
  · exact correct244
  · exact correct245
  · exact correct246
  · exact correct247
  · exact correct248
  · exact correct249
  · exact correct250
  · exact correct251
  · exact correct252
  · exact correct253
  · exact correct254
  · exact correct255
private theorem correct256 : Correct ([(0,5),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct257 : Correct ([(0,5),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct258 : Correct ([(0,5),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct259 : Correct ([(0,5),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct260 : Correct ([(0,5),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct261 : Correct ([(0,5),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct262 : Correct ([(0,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct263 : Correct ([(0,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct264 : Correct ([(0,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct265 : Correct ([(0,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct266 : Correct ([(0,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct267 : Correct ([(0,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct268 : Correct ([(0,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct269 : Correct ([(0,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct270 : Correct ([(0,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct271 : Correct ([(0,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block16 : List Key := [([(0,5),(1,3)],2),([(0,5),(1,3)],3),([(0,5),(1,3),(1,2)],1),([(0,5),(1,3),(1,2)],2),([(0,5),(1,3),(2,3)],2),([(0,5),(1,3),(2,3)],3),([(0,5),(2,4)],2),([(0,5),(2,4)],3),([(0,5),(2,4)],4),([(0,5),(2,4),(2,3)],2),([(0,5),(2,4),(2,3)],3),([(0,5),(2,4),(3,4)],3),([(0,5),(2,4),(3,4)],4),([(0,5),(3,5)],3),([(0,5),(3,5)],4),([(0,5),(3,5)],5)]
private theorem checkedBlock16 : ∀ k ∈ block16, Correct k := by
  intro key h
  simp only [block16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct256
  · exact correct257
  · exact correct258
  · exact correct259
  · exact correct260
  · exact correct261
  · exact correct262
  · exact correct263
  · exact correct264
  · exact correct265
  · exact correct266
  · exact correct267
  · exact correct268
  · exact correct269
  · exact correct270
  · exact correct271
private theorem correct272 : Correct ([(0,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct273 : Correct ([(0,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct274 : Correct ([(0,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct275 : Correct ([(0,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct276 : Correct ([(0,5),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct277 : Correct ([(0,5),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct278 : Correct ([(0,5),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct279 : Correct ([(0,5),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct280 : Correct ([(0,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct281 : Correct ([(0,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct282 : Correct ([(0,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct283 : Correct ([(0,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct284 : Correct ([(0,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct285 : Correct ([(0,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct286 : Correct ([(0,4)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct287 : Correct ([(0,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block17 : List Key := [([(0,5),(3,5),(3,4)],3),([(0,5),(3,5),(3,4)],4),([(0,5),(3,5),(4,5)],4),([(0,5),(3,5),(4,5)],5),([(0,5),(0,1)],0),([(0,5),(0,1)],1),([(0,5),(1,2)],1),([(0,5),(1,2)],2),([(0,5),(2,3)],2),([(0,5),(2,3)],3),([(0,5),(3,4)],3),([(0,5),(3,4)],4),([(0,5),(4,5)],4),([(0,5),(4,5)],5),([(0,4)],0),([(0,4)],1)]
private theorem checkedBlock17 : ∀ k ∈ block17, Correct k := by
  intro key h
  simp only [block17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct272
  · exact correct273
  · exact correct274
  · exact correct275
  · exact correct276
  · exact correct277
  · exact correct278
  · exact correct279
  · exact correct280
  · exact correct281
  · exact correct282
  · exact correct283
  · exact correct284
  · exact correct285
  · exact correct286
  · exact correct287
private theorem correct288 : Correct ([(0,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct289 : Correct ([(0,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct290 : Correct ([(0,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct291 : Correct ([(0,4),(0,3)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct292 : Correct ([(0,4),(0,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct293 : Correct ([(0,4),(0,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct294 : Correct ([(0,4),(0,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct295 : Correct ([(0,4),(0,3),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct296 : Correct ([(0,4),(0,3),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct297 : Correct ([(0,4),(0,3),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct298 : Correct ([(0,4),(0,3),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct299 : Correct ([(0,4),(0,3),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct300 : Correct ([(0,4),(0,3),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct301 : Correct ([(0,4),(0,3),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct302 : Correct ([(0,4),(0,3),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct303 : Correct ([(0,4),(0,3),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block18 : List Key := [([(0,4)],2),([(0,4)],3),([(0,4)],4),([(0,4),(0,3)],0),([(0,4),(0,3)],1),([(0,4),(0,3)],2),([(0,4),(0,3)],3),([(0,4),(0,3),(0,2)],0),([(0,4),(0,3),(0,2)],1),([(0,4),(0,3),(0,2)],2),([(0,4),(0,3),(0,2),(0,1)],0),([(0,4),(0,3),(0,2),(0,1)],1),([(0,4),(0,3),(0,2),(1,2)],1),([(0,4),(0,3),(0,2),(1,2)],2),([(0,4),(0,3),(1,3)],1),([(0,4),(0,3),(1,3)],2)]
private theorem checkedBlock18 : ∀ k ∈ block18, Correct k := by
  intro key h
  simp only [block18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct288
  · exact correct289
  · exact correct290
  · exact correct291
  · exact correct292
  · exact correct293
  · exact correct294
  · exact correct295
  · exact correct296
  · exact correct297
  · exact correct298
  · exact correct299
  · exact correct300
  · exact correct301
  · exact correct302
  · exact correct303
private theorem correct304 : Correct ([(0,4),(0,3),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct305 : Correct ([(0,4),(0,3),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct306 : Correct ([(0,4),(0,3),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct307 : Correct ([(0,4),(0,3),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct308 : Correct ([(0,4),(0,3),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct309 : Correct ([(0,4),(0,3),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct310 : Correct ([(0,4),(0,3),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct311 : Correct ([(0,4),(0,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct312 : Correct ([(0,4),(0,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct313 : Correct ([(0,4),(0,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct314 : Correct ([(0,4),(0,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct315 : Correct ([(0,4),(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct316 : Correct ([(0,4),(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct317 : Correct ([(0,4),(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct318 : Correct ([(0,4),(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct319 : Correct ([(0,4),(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block19 : List Key := [([(0,4),(0,3),(1,3)],3),([(0,4),(0,3),(1,3),(1,2)],1),([(0,4),(0,3),(1,3),(1,2)],2),([(0,4),(0,3),(1,3),(2,3)],2),([(0,4),(0,3),(1,3),(2,3)],3),([(0,4),(0,3),(0,1)],0),([(0,4),(0,3),(0,1)],1),([(0,4),(0,3),(1,2)],1),([(0,4),(0,3),(1,2)],2),([(0,4),(0,3),(2,3)],2),([(0,4),(0,3),(2,3)],3),([(0,4),(1,4)],1),([(0,4),(1,4)],2),([(0,4),(1,4)],3),([(0,4),(1,4)],4),([(0,4),(1,4),(1,3)],1)]
private theorem checkedBlock19 : ∀ k ∈ block19, Correct k := by
  intro key h
  simp only [block19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct304
  · exact correct305
  · exact correct306
  · exact correct307
  · exact correct308
  · exact correct309
  · exact correct310
  · exact correct311
  · exact correct312
  · exact correct313
  · exact correct314
  · exact correct315
  · exact correct316
  · exact correct317
  · exact correct318
  · exact correct319
private theorem correct320 : Correct ([(0,4),(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct321 : Correct ([(0,4),(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct322 : Correct ([(0,4),(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct323 : Correct ([(0,4),(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct324 : Correct ([(0,4),(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct325 : Correct ([(0,4),(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct326 : Correct ([(0,4),(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct327 : Correct ([(0,4),(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct328 : Correct ([(0,4),(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct329 : Correct ([(0,4),(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct330 : Correct ([(0,4),(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct331 : Correct ([(0,4),(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct332 : Correct ([(0,4),(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct333 : Correct ([(0,4),(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct334 : Correct ([(0,4),(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct335 : Correct ([(0,4),(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block20 : List Key := [([(0,4),(1,4),(1,3)],2),([(0,4),(1,4),(1,3)],3),([(0,4),(1,4),(1,3),(1,2)],1),([(0,4),(1,4),(1,3),(1,2)],2),([(0,4),(1,4),(1,3),(2,3)],2),([(0,4),(1,4),(1,3),(2,3)],3),([(0,4),(1,4),(2,4)],2),([(0,4),(1,4),(2,4)],3),([(0,4),(1,4),(2,4)],4),([(0,4),(1,4),(2,4),(2,3)],2),([(0,4),(1,4),(2,4),(2,3)],3),([(0,4),(1,4),(2,4),(3,4)],3),([(0,4),(1,4),(2,4),(3,4)],4),([(0,4),(1,4),(1,2)],1),([(0,4),(1,4),(1,2)],2),([(0,4),(1,4),(2,3)],2)]
private theorem checkedBlock20 : ∀ k ∈ block20, Correct k := by
  intro key h
  simp only [block20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct320
  · exact correct321
  · exact correct322
  · exact correct323
  · exact correct324
  · exact correct325
  · exact correct326
  · exact correct327
  · exact correct328
  · exact correct329
  · exact correct330
  · exact correct331
  · exact correct332
  · exact correct333
  · exact correct334
  · exact correct335
private theorem correct336 : Correct ([(0,4),(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct337 : Correct ([(0,4),(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct338 : Correct ([(0,4),(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct339 : Correct ([(0,4),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct340 : Correct ([(0,4),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct341 : Correct ([(0,4),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct342 : Correct ([(0,4),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct343 : Correct ([(0,4),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct344 : Correct ([(0,4),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct345 : Correct ([(0,4),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct346 : Correct ([(0,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct347 : Correct ([(0,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct348 : Correct ([(0,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct349 : Correct ([(0,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct350 : Correct ([(0,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct351 : Correct ([(0,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block21 : List Key := [([(0,4),(1,4),(2,3)],3),([(0,4),(1,4),(3,4)],3),([(0,4),(1,4),(3,4)],4),([(0,4),(0,2)],0),([(0,4),(0,2)],1),([(0,4),(0,2)],2),([(0,4),(0,2),(0,1)],0),([(0,4),(0,2),(0,1)],1),([(0,4),(0,2),(1,2)],1),([(0,4),(0,2),(1,2)],2),([(0,4),(1,3)],1),([(0,4),(1,3)],2),([(0,4),(1,3)],3),([(0,4),(1,3),(1,2)],1),([(0,4),(1,3),(1,2)],2),([(0,4),(1,3),(2,3)],2)]
private theorem checkedBlock21 : ∀ k ∈ block21, Correct k := by
  intro key h
  simp only [block21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct336
  · exact correct337
  · exact correct338
  · exact correct339
  · exact correct340
  · exact correct341
  · exact correct342
  · exact correct343
  · exact correct344
  · exact correct345
  · exact correct346
  · exact correct347
  · exact correct348
  · exact correct349
  · exact correct350
  · exact correct351
private theorem correct352 : Correct ([(0,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct353 : Correct ([(0,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct354 : Correct ([(0,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct355 : Correct ([(0,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct356 : Correct ([(0,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct357 : Correct ([(0,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct358 : Correct ([(0,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct359 : Correct ([(0,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct360 : Correct ([(0,4),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct361 : Correct ([(0,4),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct362 : Correct ([(0,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct363 : Correct ([(0,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct364 : Correct ([(0,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct365 : Correct ([(0,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct366 : Correct ([(0,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct367 : Correct ([(0,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block22 : List Key := [([(0,4),(1,3),(2,3)],3),([(0,4),(2,4)],2),([(0,4),(2,4)],3),([(0,4),(2,4)],4),([(0,4),(2,4),(2,3)],2),([(0,4),(2,4),(2,3)],3),([(0,4),(2,4),(3,4)],3),([(0,4),(2,4),(3,4)],4),([(0,4),(0,1)],0),([(0,4),(0,1)],1),([(0,4),(1,2)],1),([(0,4),(1,2)],2),([(0,4),(2,3)],2),([(0,4),(2,3)],3),([(0,4),(3,4)],3),([(0,4),(3,4)],4)]
private theorem checkedBlock22 : ∀ k ∈ block22, Correct k := by
  intro key h
  simp only [block22,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct352
  · exact correct353
  · exact correct354
  · exact correct355
  · exact correct356
  · exact correct357
  · exact correct358
  · exact correct359
  · exact correct360
  · exact correct361
  · exact correct362
  · exact correct363
  · exact correct364
  · exact correct365
  · exact correct366
  · exact correct367
private theorem correct368 : Correct ([(1,5)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct369 : Correct ([(1,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct370 : Correct ([(1,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct371 : Correct ([(1,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct372 : Correct ([(1,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct373 : Correct ([(1,5),(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct374 : Correct ([(1,5),(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct375 : Correct ([(1,5),(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct376 : Correct ([(1,5),(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct377 : Correct ([(1,5),(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct378 : Correct ([(1,5),(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct379 : Correct ([(1,5),(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct380 : Correct ([(1,5),(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct381 : Correct ([(1,5),(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct382 : Correct ([(1,5),(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct383 : Correct ([(1,5),(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block23 : List Key := [([(1,5)],1),([(1,5)],2),([(1,5)],3),([(1,5)],4),([(1,5)],5),([(1,5),(1,4)],1),([(1,5),(1,4)],2),([(1,5),(1,4)],3),([(1,5),(1,4)],4),([(1,5),(1,4),(1,3)],1),([(1,5),(1,4),(1,3)],2),([(1,5),(1,4),(1,3)],3),([(1,5),(1,4),(1,3),(1,2)],1),([(1,5),(1,4),(1,3),(1,2)],2),([(1,5),(1,4),(1,3),(2,3)],2),([(1,5),(1,4),(1,3),(2,3)],3)]
private theorem checkedBlock23 : ∀ k ∈ block23, Correct k := by
  intro key h
  simp only [block23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct368
  · exact correct369
  · exact correct370
  · exact correct371
  · exact correct372
  · exact correct373
  · exact correct374
  · exact correct375
  · exact correct376
  · exact correct377
  · exact correct378
  · exact correct379
  · exact correct380
  · exact correct381
  · exact correct382
  · exact correct383
private theorem correct384 : Correct ([(1,5),(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct385 : Correct ([(1,5),(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct386 : Correct ([(1,5),(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct387 : Correct ([(1,5),(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct388 : Correct ([(1,5),(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct389 : Correct ([(1,5),(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct390 : Correct ([(1,5),(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct391 : Correct ([(1,5),(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct392 : Correct ([(1,5),(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct393 : Correct ([(1,5),(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct394 : Correct ([(1,5),(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct395 : Correct ([(1,5),(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct396 : Correct ([(1,5),(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct397 : Correct ([(1,5),(2,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct398 : Correct ([(1,5),(2,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct399 : Correct ([(1,5),(2,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block24 : List Key := [([(1,5),(1,4),(2,4)],2),([(1,5),(1,4),(2,4)],3),([(1,5),(1,4),(2,4)],4),([(1,5),(1,4),(2,4),(2,3)],2),([(1,5),(1,4),(2,4),(2,3)],3),([(1,5),(1,4),(2,4),(3,4)],3),([(1,5),(1,4),(2,4),(3,4)],4),([(1,5),(1,4),(1,2)],1),([(1,5),(1,4),(1,2)],2),([(1,5),(1,4),(2,3)],2),([(1,5),(1,4),(2,3)],3),([(1,5),(1,4),(3,4)],3),([(1,5),(1,4),(3,4)],4),([(1,5),(2,5)],2),([(1,5),(2,5)],3),([(1,5),(2,5)],4)]
private theorem checkedBlock24 : ∀ k ∈ block24, Correct k := by
  intro key h
  simp only [block24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct384
  · exact correct385
  · exact correct386
  · exact correct387
  · exact correct388
  · exact correct389
  · exact correct390
  · exact correct391
  · exact correct392
  · exact correct393
  · exact correct394
  · exact correct395
  · exact correct396
  · exact correct397
  · exact correct398
  · exact correct399
private theorem correct400 : Correct ([(1,5),(2,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct401 : Correct ([(1,5),(2,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct402 : Correct ([(1,5),(2,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct403 : Correct ([(1,5),(2,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct404 : Correct ([(1,5),(2,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct405 : Correct ([(1,5),(2,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct406 : Correct ([(1,5),(2,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct407 : Correct ([(1,5),(2,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct408 : Correct ([(1,5),(2,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct409 : Correct ([(1,5),(2,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct410 : Correct ([(1,5),(2,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct411 : Correct ([(1,5),(2,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct412 : Correct ([(1,5),(2,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct413 : Correct ([(1,5),(2,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct414 : Correct ([(1,5),(2,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct415 : Correct ([(1,5),(2,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block25 : List Key := [([(1,5),(2,5)],5),([(1,5),(2,5),(2,4)],2),([(1,5),(2,5),(2,4)],3),([(1,5),(2,5),(2,4)],4),([(1,5),(2,5),(2,4),(2,3)],2),([(1,5),(2,5),(2,4),(2,3)],3),([(1,5),(2,5),(2,4),(3,4)],3),([(1,5),(2,5),(2,4),(3,4)],4),([(1,5),(2,5),(3,5)],3),([(1,5),(2,5),(3,5)],4),([(1,5),(2,5),(3,5)],5),([(1,5),(2,5),(3,5),(3,4)],3),([(1,5),(2,5),(3,5),(3,4)],4),([(1,5),(2,5),(3,5),(4,5)],4),([(1,5),(2,5),(3,5),(4,5)],5),([(1,5),(2,5),(2,3)],2)]
private theorem checkedBlock25 : ∀ k ∈ block25, Correct k := by
  intro key h
  simp only [block25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct400
  · exact correct401
  · exact correct402
  · exact correct403
  · exact correct404
  · exact correct405
  · exact correct406
  · exact correct407
  · exact correct408
  · exact correct409
  · exact correct410
  · exact correct411
  · exact correct412
  · exact correct413
  · exact correct414
  · exact correct415
private theorem correct416 : Correct ([(1,5),(2,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct417 : Correct ([(1,5),(2,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct418 : Correct ([(1,5),(2,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct419 : Correct ([(1,5),(2,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct420 : Correct ([(1,5),(2,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct421 : Correct ([(1,5),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct422 : Correct ([(1,5),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct423 : Correct ([(1,5),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct424 : Correct ([(1,5),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct425 : Correct ([(1,5),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct426 : Correct ([(1,5),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct427 : Correct ([(1,5),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct428 : Correct ([(1,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct429 : Correct ([(1,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct430 : Correct ([(1,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct431 : Correct ([(1,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block26 : List Key := [([(1,5),(2,5),(2,3)],3),([(1,5),(2,5),(3,4)],3),([(1,5),(2,5),(3,4)],4),([(1,5),(2,5),(4,5)],4),([(1,5),(2,5),(4,5)],5),([(1,5),(1,3)],1),([(1,5),(1,3)],2),([(1,5),(1,3)],3),([(1,5),(1,3),(1,2)],1),([(1,5),(1,3),(1,2)],2),([(1,5),(1,3),(2,3)],2),([(1,5),(1,3),(2,3)],3),([(1,5),(2,4)],2),([(1,5),(2,4)],3),([(1,5),(2,4)],4),([(1,5),(2,4),(2,3)],2)]
private theorem checkedBlock26 : ∀ k ∈ block26, Correct k := by
  intro key h
  simp only [block26,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct416
  · exact correct417
  · exact correct418
  · exact correct419
  · exact correct420
  · exact correct421
  · exact correct422
  · exact correct423
  · exact correct424
  · exact correct425
  · exact correct426
  · exact correct427
  · exact correct428
  · exact correct429
  · exact correct430
  · exact correct431
private theorem correct432 : Correct ([(1,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct433 : Correct ([(1,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct434 : Correct ([(1,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct435 : Correct ([(1,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct436 : Correct ([(1,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct437 : Correct ([(1,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct438 : Correct ([(1,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct439 : Correct ([(1,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct440 : Correct ([(1,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct441 : Correct ([(1,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct442 : Correct ([(1,5),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct443 : Correct ([(1,5),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct444 : Correct ([(1,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct445 : Correct ([(1,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct446 : Correct ([(1,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct447 : Correct ([(1,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block27 : List Key := [([(1,5),(2,4),(2,3)],3),([(1,5),(2,4),(3,4)],3),([(1,5),(2,4),(3,4)],4),([(1,5),(3,5)],3),([(1,5),(3,5)],4),([(1,5),(3,5)],5),([(1,5),(3,5),(3,4)],3),([(1,5),(3,5),(3,4)],4),([(1,5),(3,5),(4,5)],4),([(1,5),(3,5),(4,5)],5),([(1,5),(1,2)],1),([(1,5),(1,2)],2),([(1,5),(2,3)],2),([(1,5),(2,3)],3),([(1,5),(3,4)],3),([(1,5),(3,4)],4)]
private theorem checkedBlock27 : ∀ k ∈ block27, Correct k := by
  intro key h
  simp only [block27,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct432
  · exact correct433
  · exact correct434
  · exact correct435
  · exact correct436
  · exact correct437
  · exact correct438
  · exact correct439
  · exact correct440
  · exact correct441
  · exact correct442
  · exact correct443
  · exact correct444
  · exact correct445
  · exact correct446
  · exact correct447
private theorem correct448 : Correct ([(1,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct449 : Correct ([(1,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct450 : Correct ([(0,3)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct451 : Correct ([(0,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct452 : Correct ([(0,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct453 : Correct ([(0,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct454 : Correct ([(0,3),(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct455 : Correct ([(0,3),(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct456 : Correct ([(0,3),(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct457 : Correct ([(0,3),(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct458 : Correct ([(0,3),(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct459 : Correct ([(0,3),(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct460 : Correct ([(0,3),(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct461 : Correct ([(0,3),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct462 : Correct ([(0,3),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct463 : Correct ([(0,3),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block28 : List Key := [([(1,5),(4,5)],4),([(1,5),(4,5)],5),([(0,3)],0),([(0,3)],1),([(0,3)],2),([(0,3)],3),([(0,3),(0,2)],0),([(0,3),(0,2)],1),([(0,3),(0,2)],2),([(0,3),(0,2),(0,1)],0),([(0,3),(0,2),(0,1)],1),([(0,3),(0,2),(1,2)],1),([(0,3),(0,2),(1,2)],2),([(0,3),(1,3)],1),([(0,3),(1,3)],2),([(0,3),(1,3)],3)]
private theorem checkedBlock28 : ∀ k ∈ block28, Correct k := by
  intro key h
  simp only [block28,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct448
  · exact correct449
  · exact correct450
  · exact correct451
  · exact correct452
  · exact correct453
  · exact correct454
  · exact correct455
  · exact correct456
  · exact correct457
  · exact correct458
  · exact correct459
  · exact correct460
  · exact correct461
  · exact correct462
  · exact correct463
private theorem correct464 : Correct ([(0,3),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct465 : Correct ([(0,3),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct466 : Correct ([(0,3),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct467 : Correct ([(0,3),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct468 : Correct ([(0,3),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct469 : Correct ([(0,3),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct470 : Correct ([(0,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct471 : Correct ([(0,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct472 : Correct ([(0,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct473 : Correct ([(0,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct474 : Correct ([(1,4)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct475 : Correct ([(1,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct476 : Correct ([(1,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct477 : Correct ([(1,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct478 : Correct ([(1,4),(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct479 : Correct ([(1,4),(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block29 : List Key := [([(0,3),(1,3),(1,2)],1),([(0,3),(1,3),(1,2)],2),([(0,3),(1,3),(2,3)],2),([(0,3),(1,3),(2,3)],3),([(0,3),(0,1)],0),([(0,3),(0,1)],1),([(0,3),(1,2)],1),([(0,3),(1,2)],2),([(0,3),(2,3)],2),([(0,3),(2,3)],3),([(1,4)],1),([(1,4)],2),([(1,4)],3),([(1,4)],4),([(1,4),(1,3)],1),([(1,4),(1,3)],2)]
private theorem checkedBlock29 : ∀ k ∈ block29, Correct k := by
  intro key h
  simp only [block29,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct464
  · exact correct465
  · exact correct466
  · exact correct467
  · exact correct468
  · exact correct469
  · exact correct470
  · exact correct471
  · exact correct472
  · exact correct473
  · exact correct474
  · exact correct475
  · exact correct476
  · exact correct477
  · exact correct478
  · exact correct479
private theorem correct480 : Correct ([(1,4),(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct481 : Correct ([(1,4),(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct482 : Correct ([(1,4),(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct483 : Correct ([(1,4),(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct484 : Correct ([(1,4),(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct485 : Correct ([(1,4),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct486 : Correct ([(1,4),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct487 : Correct ([(1,4),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct488 : Correct ([(1,4),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct489 : Correct ([(1,4),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct490 : Correct ([(1,4),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct491 : Correct ([(1,4),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct492 : Correct ([(1,4),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct493 : Correct ([(1,4),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct494 : Correct ([(1,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct495 : Correct ([(1,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block30 : List Key := [([(1,4),(1,3)],3),([(1,4),(1,3),(1,2)],1),([(1,4),(1,3),(1,2)],2),([(1,4),(1,3),(2,3)],2),([(1,4),(1,3),(2,3)],3),([(1,4),(2,4)],2),([(1,4),(2,4)],3),([(1,4),(2,4)],4),([(1,4),(2,4),(2,3)],2),([(1,4),(2,4),(2,3)],3),([(1,4),(2,4),(3,4)],3),([(1,4),(2,4),(3,4)],4),([(1,4),(1,2)],1),([(1,4),(1,2)],2),([(1,4),(2,3)],2),([(1,4),(2,3)],3)]
private theorem checkedBlock30 : ∀ k ∈ block30, Correct k := by
  intro key h
  simp only [block30,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct480
  · exact correct481
  · exact correct482
  · exact correct483
  · exact correct484
  · exact correct485
  · exact correct486
  · exact correct487
  · exact correct488
  · exact correct489
  · exact correct490
  · exact correct491
  · exact correct492
  · exact correct493
  · exact correct494
  · exact correct495
private theorem correct496 : Correct ([(1,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct497 : Correct ([(1,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct498 : Correct ([(2,5)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct499 : Correct ([(2,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct500 : Correct ([(2,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct501 : Correct ([(2,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct502 : Correct ([(2,5),(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct503 : Correct ([(2,5),(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct504 : Correct ([(2,5),(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct505 : Correct ([(2,5),(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct506 : Correct ([(2,5),(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct507 : Correct ([(2,5),(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct508 : Correct ([(2,5),(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct509 : Correct ([(2,5),(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct510 : Correct ([(2,5),(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct511 : Correct ([(2,5),(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block31 : List Key := [([(1,4),(3,4)],3),([(1,4),(3,4)],4),([(2,5)],2),([(2,5)],3),([(2,5)],4),([(2,5)],5),([(2,5),(2,4)],2),([(2,5),(2,4)],3),([(2,5),(2,4)],4),([(2,5),(2,4),(2,3)],2),([(2,5),(2,4),(2,3)],3),([(2,5),(2,4),(3,4)],3),([(2,5),(2,4),(3,4)],4),([(2,5),(3,5)],3),([(2,5),(3,5)],4),([(2,5),(3,5)],5)]
private theorem checkedBlock31 : ∀ k ∈ block31, Correct k := by
  intro key h
  simp only [block31,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct496
  · exact correct497
  · exact correct498
  · exact correct499
  · exact correct500
  · exact correct501
  · exact correct502
  · exact correct503
  · exact correct504
  · exact correct505
  · exact correct506
  · exact correct507
  · exact correct508
  · exact correct509
  · exact correct510
  · exact correct511
private theorem correct512 : Correct ([(2,5),(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct513 : Correct ([(2,5),(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct514 : Correct ([(2,5),(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct515 : Correct ([(2,5),(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct516 : Correct ([(2,5),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct517 : Correct ([(2,5),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct518 : Correct ([(2,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct519 : Correct ([(2,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct520 : Correct ([(2,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct521 : Correct ([(2,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct522 : Correct ([(0,2)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct523 : Correct ([(0,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct524 : Correct ([(0,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct525 : Correct ([(0,2),(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct526 : Correct ([(0,2),(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct527 : Correct ([(0,2),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block32 : List Key := [([(2,5),(3,5),(3,4)],3),([(2,5),(3,5),(3,4)],4),([(2,5),(3,5),(4,5)],4),([(2,5),(3,5),(4,5)],5),([(2,5),(2,3)],2),([(2,5),(2,3)],3),([(2,5),(3,4)],3),([(2,5),(3,4)],4),([(2,5),(4,5)],4),([(2,5),(4,5)],5),([(0,2)],0),([(0,2)],1),([(0,2)],2),([(0,2),(0,1)],0),([(0,2),(0,1)],1),([(0,2),(1,2)],1)]
private theorem checkedBlock32 : ∀ k ∈ block32, Correct k := by
  intro key h
  simp only [block32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct512
  · exact correct513
  · exact correct514
  · exact correct515
  · exact correct516
  · exact correct517
  · exact correct518
  · exact correct519
  · exact correct520
  · exact correct521
  · exact correct522
  · exact correct523
  · exact correct524
  · exact correct525
  · exact correct526
  · exact correct527
private theorem correct528 : Correct ([(0,2),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct529 : Correct ([(1,3)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct530 : Correct ([(1,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct531 : Correct ([(1,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct532 : Correct ([(1,3),(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct533 : Correct ([(1,3),(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct534 : Correct ([(1,3),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct535 : Correct ([(1,3),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct536 : Correct ([(2,4)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct537 : Correct ([(2,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct538 : Correct ([(2,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct539 : Correct ([(2,4),(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct540 : Correct ([(2,4),(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct541 : Correct ([(2,4),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct542 : Correct ([(2,4),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct543 : Correct ([(3,5)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block33 : List Key := [([(0,2),(1,2)],2),([(1,3)],1),([(1,3)],2),([(1,3)],3),([(1,3),(1,2)],1),([(1,3),(1,2)],2),([(1,3),(2,3)],2),([(1,3),(2,3)],3),([(2,4)],2),([(2,4)],3),([(2,4)],4),([(2,4),(2,3)],2),([(2,4),(2,3)],3),([(2,4),(3,4)],3),([(2,4),(3,4)],4),([(3,5)],3)]
private theorem checkedBlock33 : ∀ k ∈ block33, Correct k := by
  intro key h
  simp only [block33,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct528
  · exact correct529
  · exact correct530
  · exact correct531
  · exact correct532
  · exact correct533
  · exact correct534
  · exact correct535
  · exact correct536
  · exact correct537
  · exact correct538
  · exact correct539
  · exact correct540
  · exact correct541
  · exact correct542
  · exact correct543
private theorem correct544 : Correct ([(3,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct545 : Correct ([(3,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct546 : Correct ([(3,5),(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct547 : Correct ([(3,5),(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct548 : Correct ([(3,5),(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct549 : Correct ([(3,5),(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct550 : Correct ([(0,1)],0) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct551 : Correct ([(0,1)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct552 : Correct ([(1,2)],1) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct553 : Correct ([(1,2)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct554 : Correct ([(2,3)],2) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct555 : Correct ([(2,3)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct556 : Correct ([(3,4)],3) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct557 : Correct ([(3,4)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct558 : Correct ([(4,5)],4) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private theorem correct559 : Correct ([(4,5)],5) := by
  intro m z hm hz
  norm_num [positiveOn,agree,inHist,outHist,contributions,families,fullWidth,gap,
    inPair,outPair,singletonHist,totalPairs,List.getLastD,List.headD] at hm ⊢ <;> omega

private def block34 : List Key := [([(3,5)],4),([(3,5)],5),([(3,5),(3,4)],3),([(3,5),(3,4)],4),([(3,5),(4,5)],4),([(3,5),(4,5)],5),([(0,1)],0),([(0,1)],1),([(1,2)],1),([(1,2)],2),([(2,3)],2),([(2,3)],3),([(3,4)],3),([(3,4)],4),([(4,5)],4),([(4,5)],5)]
private theorem checkedBlock34 : ∀ k ∈ block34, Correct k := by
  intro key h
  simp only [block34,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact correct544
  · exact correct545
  · exact correct546
  · exact correct547
  · exact correct548
  · exact correct549
  · exact correct550
  · exact correct551
  · exact correct552
  · exact correct553
  · exact correct554
  · exact correct555
  · exact correct556
  · exact correct557
  · exact correct558
  · exact correct559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem keyEnumeration : keys 0 5 5 =
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 := by decide +kernel

theorem correctEveryKey {k : Key} (hk : k ∈ keys 0 5 5) : Correct k := by
  rw [keyEnumeration] at hk
  simp only [List.mem_append,or_assoc] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checkedBlock0 _ h
  · exact checkedBlock1 _ h
  · exact checkedBlock2 _ h
  · exact checkedBlock3 _ h
  · exact checkedBlock4 _ h
  · exact checkedBlock5 _ h
  · exact checkedBlock6 _ h
  · exact checkedBlock7 _ h
  · exact checkedBlock8 _ h
  · exact checkedBlock9 _ h
  · exact checkedBlock10 _ h
  · exact checkedBlock11 _ h
  · exact checkedBlock12 _ h
  · exact checkedBlock13 _ h
  · exact checkedBlock14 _ h
  · exact checkedBlock15 _ h
  · exact checkedBlock16 _ h
  · exact checkedBlock17 _ h
  · exact checkedBlock18 _ h
  · exact checkedBlock19 _ h
  · exact checkedBlock20 _ h
  · exact checkedBlock21 _ h
  · exact checkedBlock22 _ h
  · exact checkedBlock23 _ h
  · exact checkedBlock24 _ h
  · exact checkedBlock25 _ h
  · exact checkedBlock26 _ h
  · exact checkedBlock27 _ h
  · exact checkedBlock28 _ h
  · exact checkedBlock29 _ h
  · exact checkedBlock30 _ h
  · exact checkedBlock31 _ h
  · exact checkedBlock32 _ h
  · exact checkedBlock33 _ h
  · exact checkedBlock34 _ h
end BaseSixKaprekar

open BaseSixKaprekar PowerSeries OMA.S_oeis_a165066

theorem OMA.solution : type_of% @OMA.S_oeis_a165066.main := by
  have kapEq (x : ℕ) : kap x = actualMap x := by
    unfold kap actualMap ordered
    rw [sortedOutput]
  have aEq (n : ℕ) : a n = (actualFin n).card := by simp only [a,actualFin,kapEq]
  have hcount (n : ℕ) : a n = (if n=1 then 1 else 0) +
      (shiftedAux [1,3,4] 6 n + shiftedAux [2] 3 n +
        (shiftedAux [4,2] 5 n + shiftedAux [3] 6 n)) := by
    rw [aEq,formalCount (fun _ h => correctEveryKey h),candidatesCard]
    rfl
  have g := seriesFromCounts a hcount
  have h0 : a 0=0 := by rw [hcount];rfl
  refine ⟨recurrenceFromSeries a g,?_⟩
  have e : (fun n => if n=0 then (0:ℤ) else (a n:ℤ)) = fun n => (a n:ℤ) := by
    funext n
    by_cases hn : n=0 <;> simp [hn,h0]
  rw [e];exact g
