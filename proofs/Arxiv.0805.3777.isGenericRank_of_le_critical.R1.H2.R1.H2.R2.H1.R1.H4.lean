import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1

-- Step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1.H4: hypothesis H4 of reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R2.H1.R1
-- Credit: @kaceymon

/-!
Each of the listed rows of the 567 x 625 tangent matrix is hit, over `ZMod 2`, by an explicit
0/1 vector. The vectors come from Gaussian elimination over GF(2). Each check is reduced to
bitwise operations on 25-bit masks, which the kernel evaluates directly.
-/

namespace OMA.S0805H4

open Matrix

def xx : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
def yy : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
def zz : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]
def bit : Array ℕ → ℕ → ℕ → ℤ := fun arr t i =>
    if (arr[t]?.getD 0).testBit i then 1 else 0
def E : (Fin 7 × Fin 9 × Fin 9) ≃ Fin 567 :=
    ((Equiv.refl (Fin 7)).prodCongr
      (finProdFinEquiv : (Fin 9 × Fin 9) ≃ Fin 81)).trans
      (finProdFinEquiv : (Fin 7 × Fin 81) ≃ Fin 567)
def e : (Fin 7 ⊕ (Fin 9 ⊕ Fin 9)) ≃ Fin 25 :=
    (Equiv.sumCongr (Equiv.refl (Fin 7))
      (finSumFinEquiv : (Fin 9 ⊕ Fin 9) ≃ Fin 18)).trans
      (finSumFinEquiv : (Fin 7 ⊕ Fin 18) ≃ Fin 25)
def F : (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ≃ Fin 625 :=
    ((Equiv.refl (Fin 25)).prodCongr e).trans
      (finProdFinEquiv : (Fin 25 × Fin 25) ≃ Fin 625)
def tangent : Matrix (Fin 7 × Fin 9 × Fin 9)
      (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ℤ :=
    fun (i,j,k) (t,s) =>
      match s with
      | .inl ii => if ii=i then bit yy t.val j.val * bit zz t.val k.val else 0
      | .inr (.inl jj) => if jj=j then bit xx t.val i.val * bit zz t.val k.val else 0
      | .inr (.inr kk) => if kk=k then bit xx t.val i.val * bit yy t.val j.val else 0
def A : Matrix (Fin 567) (Fin 625) ℤ := fun i j =>
    tangent (E.symm i) (F.symm j)

theorem entry (w : Fin 625 → ZMod 2) (i : Fin 7) (j k : Fin 9) :
    (A.map (Int.castRingHom (ZMod 2))).mulVec w (E (i, j, k)) =
      ∑ t : Fin 25, ((((bit yy t.val j.val * bit zz t.val k.val : ℤ)) : ZMod 2) * w (F (t, .inl i)) +
        (((bit xx t.val i.val * bit zz t.val k.val : ℤ)) : ZMod 2) * w (F (t, .inr (.inl j))) +
        (((bit xx t.val i.val * bit yy t.val j.val : ℤ)) : ZMod 2) * w (F (t, .inr (.inr k)))) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, A, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp F]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, tangent]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', add_assoc]

/-- Factor-bit masks, indexed by the term `t`. -/
def XL : List ℕ := [16781626, 12593296, 3280962, 1049229, 3202312, 4997281, 8880148]
/-- Factor-bit masks of the second factor. -/
def YL : List ℕ := [918146, 144386, 2134425, 26480640, 2498736, 18891080, 4264465, 25231685, 12716288]
/-- Factor-bit masks of the third factor. -/
def ZL : List ℕ := [16778260, 17039874, 8519745, 721056, 157697, 2103872, 5247232, 4767748, 5224]

/-- Mask of the first factor. -/
def Xm (i : Fin 7) : ℕ := XL.getD i.val 0
/-- Mask of the second factor. -/
def Ym (j : Fin 9) : ℕ := YL.getD j.val 0
/-- Mask of the third factor. -/
def Zm (j : Fin 9) : ℕ := ZL.getD j.val 0

theorem bit_x : ∀ t : Fin 25, ∀ i : Fin 7, bit xx t.val i.val = if (Xm i).testBit t.val then 1 else 0 := by
  decide +kernel
theorem bit_y : ∀ t : Fin 25, ∀ j : Fin 9, bit yy t.val j.val = if (Ym j).testBit t.val then 1 else 0 := by
  decide +kernel
theorem bit_z : ∀ t : Fin 25, ∀ j : Fin 9, bit zz t.val j.val = if (Zm j).testBit t.val then 1 else 0 := by
  decide +kernel
/-- Witness masks of row 486. -/
def d486 : List ℕ := [0, 0, 0, 0, 0, 0, 524292, 65540, 0, 0, 0, 0, 0, 4, 0, 0, 66048, 0, 0, 0, 0, 0, 0, 66048, 0]
/-- Witness masks of row 487. -/
def d487 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262144, 262144, 0, 0, 0, 0, 0, 786432, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 488. -/
def d488 : List ℕ := [4424197, 1250392, 16853163, 16879882, 3414378, 17943185, 24642632, 8396869, 26411800, 14235334, 4574256, 23785666, 11839791, 26147624, 15044048, 5256240, 27083601, 3737166, 609055, 23978722, 15115103, 24721682, 32585761, 12667709, 14603360]
/-- Witness masks of row 489. -/
def d489 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 490. -/
def d490 : List ℕ := [12676804, 1820448, 8390827, 610674, 11280574, 28361125, 17309713, 8429668, 17957640, 21371938, 6562307, 446110, 22323982, 9448545, 22341537, 8056896, 909864, 20513950, 22159629, 4366880, 33354073, 17323650, 17830976, 12946357, 20459811]
/-- Witness masks of row 491. -/
def d491 : List ℕ := [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 262144, 262144, 0, 0, 512, 0, 0, 851972, 0, 0, 0, 65540, 0, 0, 0]
/-- Witness masks of row 492. -/
def d492 : List ℕ := [2359296, 3720480, 262152, 2162720, 6826666, 3197844, 4227092, 4220928, 2048, 5046918, 2097666, 3151898, 4196610, 19206, 327938, 33024, 8229, 18387015, 0, 33412, 4745216, 5271176, 13405077, 5, 2105344]
/-- Witness masks of row 493. -/
def d493 : List ℕ := [0, 0, 0, 0, 0, 0, 524288, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 494. -/
def d494 : List ℕ := [7634948, 1250392, 16781953, 20025602, 594830, 23088036, 19960445, 11622508, 11535176, 6227586, 4199578, 32248272, 10795790, 16912420, 13762842, 13747312, 27091828, 18190851, 131072, 32849862, 550912, 13792898, 13627210, 12864312, 15401774]
/-- Witness masks of row 495. -/
def d495 : List ℕ := [263808, 3326208, 8655368, 1019930, 6037934, 7520264, 557060, 14764129, 9439961, 591526, 4194368, 33032789, 7342600, 3178510, 7443522, 12624257, 106496, 19924040, 131072, 557732, 540672, 18379466, 3164041, 8650885, 20467714]
/-- Witness masks of row 496. -/
def d496 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 262144, 262144, 0, 0, 0, 0, 0, 786432, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 497. -/
def d497 : List ℕ := [4686981, 2217304, 25246369, 19792144, 4985540, 21201037, 24642649, 14721061, 8587729, 5519460, 380016, 9630342, 12886311, 29274401, 9443729, 9475505, 27050868, 2201163, 682910, 23420998, 10973150, 2163032, 29458344, 5065661, 31884386]
/-- Witness masks of row 498. -/
def d498 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 499. -/
def d499 : List ℕ := [15101509, 3785472, 25434154, 17760536, 10566214, 11684188, 40981, 125024, 27462017, 30620870, 6301321, 19324999, 22548234, 2540139, 24454986, 7991489, 1114217, 1609877, 22637074, 30769060, 27162114, 22034475, 16782400, 13420976, 18351427]
/-- Witness masks of row 500. -/
def d500 : List ℕ := [7504901, 3199340, 8392712, 288, 2103664, 22055597, 24653389, 65605, 2163024, 10100804, 4311160, 13431960, 32810287, 10757132, 27237418, 10114352, 26075944, 262208, 609055, 19316834, 10931039, 4958528, 14777632, 12665656, 31371337]
/-- Witness masks of row 501. -/
def d501 : List ℕ := [1311232, 131072, 8655360, 131328, 7864488, 1179648, 5767168, 11645001, 8388801, 1114240, 66, 8388931, 1048832, 3182602, 320, 9478529, 0, 0, 131072, 32896, 8192, 2097216, 3086118, 0, 2097728]
/-- Witness masks of row 502. -/
def d502 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0]
/-- Witness masks of row 503. -/
def d503 : List ℕ := [263808, 3326208, 8655368, 1019930, 6037934, 7520264, 558084, 14764129, 9439961, 591526, 4194368, 33032789, 7342600, 3178510, 7443522, 12624257, 106496, 19924040, 131072, 557732, 540672, 18379466, 3164041, 8650885, 20467714]
/-- Witness masks of row 504. -/
def d504 : List ℕ := [1664, 3326208, 8655370, 397338, 6037934, 7553032, 557072, 14764129, 26217161, 591526, 4194368, 16255557, 7342602, 3702798, 7902272, 12624257, 32768, 3146762, 131072, 557216, 540672, 18379466, 3164041, 8651392, 20467714]
/-- Witness masks of row 505. -/
def d505 : List ℕ := [4489220, 2623008, 512, 557104, 4721314, 18893348, 16810000, 2129924, 0, 17105538, 2359808, 262684, 17082374, 2392832, 17072130, 16640, 909864, 1086162, 0, 557184, 16384, 5261952, 0, 4737981, 8224]
/-- Witness masks of row 506. -/
def d506 : List ℕ := [263808, 3326208, 8393226, 3117082, 7867310, 5392924, 17, 14721121, 26217161, 863906, 4194368, 33038917, 7342088, 3164680, 7705664, 12624257, 98341, 1609733, 196608, 557732, 4312064, 22558794, 3164041, 9175168, 20467714]
/-- Witness masks of row 507. -/
def d507 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 508. -/
def d508 : List ℕ := [263808, 3326208, 8393226, 3117082, 7867310, 5392924, 16, 14721121, 26217161, 863906, 4194368, 33038917, 7342088, 3164680, 7705664, 12624257, 98341, 1609733, 131072, 557732, 4246528, 22558794, 3164041, 9175168, 20467714]
/-- Witness masks of row 509. -/
def d509 : List ℕ := [4489220, 639764, 25432072, 20091154, 3156486, 17009424, 16810004, 59397, 3148425, 20975746, 267336, 17041927, 5547532, 19923726, 7406800, 5788097, 1917521, 1151187, 0, 4202628, 532480, 22587648, 16778560, 4211133, 16781640]
/-- Witness masks of row 510. -/
def d510 : List ℕ := [1310720, 3196192, 262152, 3768376, 6826914, 7359156, 524292, 5335296, 2048, 1905154, 6291970, 7866526, 5249282, 1067778, 5570818, 4227328, 8229, 18387015, 0, 557572, 4745216, 7368328, 3200459, 8650880, 8232]
/-- Witness masks of row 511. -/
def d511 : List ℕ := [0, 0, 0, 0, 0, 0, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 512. -/
def d512 : List ℕ := [1664, 3326208, 8655370, 397338, 6037934, 7553032, 557072, 14764129, 26217161, 590502, 4194368, 16255557, 7342602, 3702798, 7902272, 12624257, 0, 3146762, 131072, 557216, 540672, 18379466, 3164041, 8651392, 20500482]
/-- Witness masks of row 513. -/
def d513 : List ℕ := [4490884, 1753856, 25427978, 17268744, 1325852, 5442076, 17039360, 12634209, 27265217, 1835556, 4457546, 31198401, 5546502, 2884870, 24712256, 12640385, 1146977, 19682548, 131072, 548, 524288, 23607370, 2115465, 13388093, 20464650]
/-- Witness masks of row 514. -/
def d514 : List ℕ := [1664, 3327264, 8655370, 1019962, 5513486, 7520296, 294916, 14731361, 26217161, 525990, 4456512, 33032925, 7342602, 3178510, 7443520, 12624257, 106496, 3933226, 131072, 524964, 540672, 18379466, 3164041, 8650885, 20475938]
/-- Witness masks of row 515. -/
def d515 : List ℕ := [4227588, 70268, 25428619, 19353722, 2424862, 215156, 14312469, 12591136, 26280857, 25440326, 118514, 20378716, 28555299, 18533931, 30595360, 6325489, 26255737, 20514526, 8385, 13729606, 15499397, 23625443, 30490537, 5063613, 32908614]
/-- Witness masks of row 516. -/
def d516 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 517. -/
def d517 : List ℕ := [6783621, 2299484, 8393226, 2162704, 539342, 16875661, 22078481, 12601381, 27330832, 26423522, 387704, 1374916, 28775463, 28057632, 32520586, 6464624, 25969464, 1610453, 740191, 23487106, 3064607, 17829898, 29441961, 4456888, 32903526]
/-- Witness masks of row 518. -/
def d518 : List ℕ := [1441921, 180500, 16777857, 19726464, 5321566, 68481, 567312, 10559489, 8456192, 12920390, 2150018, 16903744, 21505793, 27421696, 21336016, 4915200, 1081436, 18387527, 740127, 31358896, 15125343, 16261188, 16778240, 788997, 2098240]
/-- Witness masks of row 519. -/
def d519 : List ℕ := [0, 0, 0, 0, 0, 0, 1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 520. -/
def d520 : List ℕ := [0, 3196720, 0, 32, 526496, 3263412, 557060, 32768, 0, 21824004, 4784128, 17105560, 4196352, 17564164, 4718592, 4243456, 8245, 656, 0, 294912, 16384, 4213376, 0, 8454149, 8224]
/-- Witness masks of row 521. -/
def d521 : List ℕ := [6653572, 2102876, 8389259, 2228624, 5321262, 18025104, 19927629, 7403533, 18876801, 18022534, 66288, 1121045, 29131814, 18503724, 29556938, 5318129, 25977629, 1872597, 0, 15777110, 4726784, 14287944, 15706243, 4735421, 13587300]
/-- Witness masks of row 522. -/
def d522 : List ℕ := [1664, 3326208, 8655370, 1019930, 6037934, 7520264, 557060, 14764129, 26217161, 591526, 4194368, 16255557, 7342602, 3178510, 7443520, 12624257, 98304, 3146762, 131072, 557732, 540672, 18379466, 3164041, 8650885, 20467714]
/-- Witness masks of row 523. -/
def d523 : List ℕ := [1664, 3327264, 8655370, 1019962, 5513486, 7520296, 32772, 14731361, 26217161, 525990, 4194368, 33295069, 7342602, 3178510, 7443520, 12624257, 106496, 3146794, 131072, 524964, 540672, 18379466, 3164041, 8650885, 20475938]
/-- Witness masks of row 524. -/
def d524 : List ℕ := [4686981, 2217304, 25246369, 19792144, 4985540, 21201037, 24642649, 14721061, 199121, 5519460, 380016, 1241734, 12886311, 29274401, 9443729, 9475505, 27050868, 2201163, 674718, 23420998, 10973150, 2163032, 29458344, 5065661, 31884386]
/-- Witness masks of row 525. -/
def d525 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 526. -/
def d526 : List ℕ := [15101509, 3785472, 25434154, 17760536, 10566214, 11684188, 32789, 125024, 27462017, 30620870, 6301321, 19324999, 22548234, 2540139, 24454986, 7991489, 1114217, 1609877, 22637074, 30769060, 27162114, 22034475, 16782400, 13420976, 18351427]
/-- Witness masks of row 527. -/
def d527 : List ℕ := [11791041, 643432, 17042083, 17547376, 8913364, 12814888, 7513160, 32800, 27396305, 8928480, 2223729, 21705887, 29362731, 2933863, 25393563, 124401, 26288460, 589830, 22768146, 23356098, 18512390, 24681798, 31549792, 376973, 15119682]
/-- Witness masks of row 528. -/
def d528 : List ℕ := [263808, 655360, 8393226, 3051546, 1584046, 5409564, 5242896, 10526817, 26217161, 6096418, 4194368, 31984325, 2097416, 3197704, 7640128, 12591489, 98341, 1609733, 131072, 32800, 4196352, 22558794, 13684020, 8650880, 20467714]
/-- Witness masks of row 529. -/
def d529 : List ℕ := [0, 3196720, 0, 32, 526496, 3263412, 32772, 32768, 0, 21824004, 4194304, 17564312, 4196352, 17564164, 4718592, 4243456, 8245, 656, 0, 557056, 16384, 4213376, 0, 9240581, 8224]
/-- Witness masks of row 530. -/
def d530 : List ℕ := [0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 531. -/
def d531 : List ℕ := [1664, 3326208, 8655370, 397338, 6037926, 24297496, 16777220, 14698597, 26217161, 590498, 4456512, 16255557, 7605770, 3178510, 7640128, 12624257, 868869, 3146762, 131072, 557216, 540672, 18379466, 3164041, 8650885, 20467714]
/-- Witness masks of row 532. -/
def d532 : List ℕ := [263808, 1180164, 8654858, 1019930, 5778350, 5475100, 524308, 12666977, 26217161, 5047458, 4194370, 33294407, 3408392, 1868298, 20550736, 8446337, 98341, 17846936, 131072, 557732, 524288, 22558794, 3164041, 8718464, 20467714]
/-- Witness masks of row 533. -/
def d533 : List ℕ := [10611392, 3675736, 336523, 2162696, 15542442, 32623057, 24691789, 14764101, 27263056, 25504994, 6679289, 20396673, 26674733, 26768202, 31800987, 15295856, 26067741, 3737310, 22159820, 9494498, 18356700, 22100275, 12676072, 8503821, 14582113]
/-- Witness masks of row 534. -/
def d534 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 535. -/
def d535 : List ℕ := [263808, 1229056, 8393226, 3117082, 5778350, 5376540, 16400, 14721121, 26217161, 853666, 4194368, 33032773, 7381000, 3164680, 7705664, 12624257, 98341, 1609733, 131072, 557732, 4196352, 22558794, 3164041, 9191552, 20467714]
/-- Witness masks of row 536. -/
def d536 : List ℕ := [16214725, 4732, 8395435, 3756386, 12069842, 29360440, 22160476, 26661, 26346072, 29895778, 2488889, 5193368, 26520615, 18663273, 32669003, 5878832, 25977629, 1609941, 22768146, 19153478, 17979910, 2110534, 14773280, 4555056, 31892490]
/-- Witness masks of row 537. -/
def d537 : List ℕ := [1050240, 198192, 8655362, 1871906, 3147788, 35496, 4718852, 11651424, 26214984, 18093728, 2097730, 8650842, 2101514, 19661578, 2725314, 8970240, 106512, 16777938, 131072, 4726948, 532480, 23600194, 102978, 590341, 20475946]
/-- Witness masks of row 538. -/
def d538 : List ℕ := [263808, 1229056, 8393226, 3117082, 5778350, 5376540, 16, 14721121, 26217161, 853666, 4194368, 33032773, 7381000, 3164680, 7705664, 12624257, 98341, 1609733, 131072, 557732, 4196352, 22558794, 3164041, 9191552, 20467714]
/-- Witness masks of row 539. -/
def d539 : List ℕ := [1664, 3326208, 8655370, 397338, 6037934, 7553032, 557080, 14764129, 26217161, 590502, 4194368, 16255557, 7342602, 3702798, 7902272, 12624257, 0, 3146762, 131072, 557216, 540672, 18379466, 3164041, 8651392, 20500482]
/-- Witness masks of row 540. -/
def d540 : List ℕ := [0, 0, 0, 622592, 0, 98304, 4, 0, 0, 0, 0, 0, 0, 524288, 589824, 0, 65536, 0, 0, 516, 0, 0, 0, 517, 0]
/-- Witness masks of row 541. -/
def d541 : List ℕ := [4227076, 574756, 16781312, 17305650, 4460570, 16843056, 17334288, 65540, 3146248, 5243522, 263176, 18875422, 6595598, 3704588, 5013520, 4194560, 1892929, 3212876, 0, 524416, 0, 3145728, 1048576, 4801464, 13352]
/-- Witness masks of row 542. -/
def d542 : List ℕ := [196609, 1050148, 8727072, 2408816, 1120628, 17859301, 19030109, 12591204, 131072, 22873600, 4457154, 6030495, 17240332, 9712899, 20403440, 11571264, 909864, 16777360, 543710, 29138212, 656346, 1132529, 2099080, 9177216, 19460390]
/-- Witness masks of row 543. -/
def d543 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0]
/-- Witness masks of row 544. -/
def d544 : List ℕ := [10939457, 3854716, 6817, 2773346, 10754672, 11747624, 5956608, 12699712, 3279513, 13970496, 6416507, 9647195, 14923561, 20712513, 10812971, 10048689, 25272592, 18978379, 22637138, 19185698, 22221382, 1590920, 13708265, 8489485, 13508677]
/-- Witness masks of row 545. -/
def d545 : List ℕ := [4227076, 574756, 16781312, 17305650, 4460570, 16843056, 17334288, 65540, 3146248, 5243522, 263176, 18875422, 6595598, 3704588, 5014032, 4194560, 1892929, 3147336, 0, 524416, 0, 3211268, 1048576, 4801464, 13352]
/-- Witness masks of row 546. -/
def d546 : List ℕ := [1312384, 3392272, 8393226, 3477530, 1581742, 7389212, 0, 15769952, 26217032, 18416802, 4194368, 16517316, 6293768, 19712264, 7115968, 13164800, 98357, 1610389, 131072, 4235936, 4212736, 18379466, 2183623, 9241221, 20467714]
/-- Witness masks of row 547. -/
def d547 : List ℕ := [0, 0, 0, 622592, 0, 98304, 0, 0, 0, 0, 0, 0, 0, 524288, 589824, 0, 0, 0, 0, 516, 0, 0, 0, 66053, 0]
/-- Witness masks of row 548. -/
def d548 : List ℕ := [1377920, 1181220, 25432074, 20090930, 6040504, 5442356, 557060, 12666977, 26217161, 21563044, 4200010, 16518877, 17831170, 1082914, 18088304, 8446337, 1089641, 18978009, 131072, 557216, 524288, 4733002, 2115529, 8718981, 19476583]
/-- Witness masks of row 549. -/
def d549 : List ℕ := [0, 0, 0, 622592, 0, 98304, 4, 0, 0, 0, 0, 0, 0, 524288, 589824, 0, 0, 0, 0, 516, 0, 0, 0, 517, 0]
/-- Witness masks of row 550. -/
def d550 : List ℕ := [4227076, 574756, 16781312, 17305650, 4460570, 16843056, 17334288, 65540, 3146248, 5243522, 263176, 18875422, 6595598, 3704588, 5013520, 4194560, 1892929, 3147340, 0, 524416, 0, 3145728, 1048576, 4801464, 13352]
/-- Witness masks of row 551. -/
def d551 : List ℕ := [196609, 1050148, 8727072, 2408816, 1120628, 17859301, 19030109, 12591204, 131072, 22873600, 4457154, 6030495, 17240332, 9712899, 20403440, 11571264, 909864, 16777360, 609246, 29138212, 656346, 1132529, 2099080, 9177216, 19460390]
/-- Witness masks of row 552. -/
def d552 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 553. -/
def d553 : List ℕ := [10939457, 3854716, 6817, 2773346, 10754672, 11747624, 5956608, 12699712, 3279513, 13970496, 6416507, 9647195, 14923561, 20712513, 10812971, 10048689, 25272592, 18978379, 22637138, 19185698, 22155846, 1590920, 13708265, 8489485, 13508677]
/-- Witness masks of row 554. -/
def d554 : List ℕ := [4227076, 574756, 16781312, 17305650, 4460570, 16843056, 17334288, 65540, 3146248, 5243522, 263176, 18875422, 6595598, 3704588, 5014032, 4194560, 1892929, 3147336, 0, 524416, 0, 3145732, 1048576, 4801464, 13352]
/-- Witness masks of row 555. -/
def d555 : List ℕ := [1312384, 3392272, 8393226, 3477530, 1581742, 7389212, 0, 15769952, 26217032, 18416802, 4194368, 16517316, 6293768, 19712264, 7115968, 13164800, 98357, 1610389, 131072, 4235936, 4212736, 18379466, 2118087, 9241221, 20467714]
/-- Witness masks of row 556. -/
def d556 : List ℕ := [0, 0, 0, 622592, 0, 98304, 0, 0, 0, 0, 0, 0, 0, 524288, 589824, 0, 0, 0, 0, 516, 0, 0, 0, 517, 0]
/-- Witness masks of row 557. -/
def d557 : List ℕ := [1377920, 1181220, 25432074, 20090930, 6040504, 5442356, 557060, 12666977, 26217161, 21563044, 4200010, 16518877, 17831170, 1082914, 18088304, 8446337, 1089641, 18978009, 131072, 557216, 524288, 4733002, 2115529, 8718981, 19411047]
/-- Witness masks of row 558. -/
def d558 : List ℕ := [4227076, 2623024, 0, 65584, 4720812, 18991652, 16809984, 32772, 0, 17106560, 262144, 17039900, 306180, 17597184, 851968, 16656, 912184, 656, 0, 557700, 16384, 4213376, 0, 4737464, 8224]
/-- Witness masks of row 559. -/
def d559 : List ℕ := [0, 2148148, 2, 32, 526496, 2181940, 557058, 98304, 0, 21299716, 16, 16777882, 20973570, 17564164, 21495810, 20987922, 25174069, 131824, 0, 32768, 16384, 4213376, 0, 67589, 8224]
/-- Witness masks of row 560. -/
def d560 : List ℕ := [4424197, 1119320, 16853163, 17010954, 3414378, 18074257, 24642632, 68, 26411929, 14235206, 4574256, 23785667, 11839791, 26147624, 15044048, 13636785, 27083601, 3737166, 617247, 23978594, 15106911, 24721682, 32585761, 12667709, 14603360]
/-- Witness masks of row 561. -/
def d561 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Witness masks of row 562. -/
def d562 : List ℕ := [12676804, 1689376, 8390827, 741746, 11280574, 28492197, 17432593, 98405, 26411913, 21372066, 6562307, 8900255, 22323982, 9448545, 22341537, 16502977, 909864, 20513950, 22159629, 4367008, 33345881, 17323650, 17830976, 12946357, 20459811]
/-- Witness masks of row 563. -/
def d563 : List ℕ := [12676804, 1689376, 8390827, 741746, 11280574, 28492197, 17434641, 98405, 26411913, 21372066, 6562307, 8900255, 22323982, 9448545, 22341537, 16502977, 909864, 20513950, 22159629, 4367008, 33345881, 17323650, 17830976, 12946357, 20459811]
/-- Witness masks of row 564. -/
def d564 : List ℕ := [1048576, 0, 0, 1048576, 4194560, 0, 4194304, 1048832, 0, 1048576, 0, 0, 1048832, 1081600, 1048576, 32768, 0, 0, 0, 0, 0, 0, 1119822, 0, 0]
/-- Witness masks of row 565. -/
def d565 : List ℕ := [263808, 3392272, 8393226, 2920474, 5776302, 7421980, 0, 14721120, 26217032, 17368226, 4194368, 16517316, 7342088, 20203528, 7705792, 13132032, 98357, 1610389, 131072, 4235428, 4212736, 18379466, 3164041, 9175168, 20467714]
/-- Witness masks of row 566. -/
def d566 : List ℕ := [7374468, 201340, 8393353, 3969338, 5311034, 20007564, 20485709, 13643852, 11535192, 16908450, 4304, 26285404, 28622092, 19553312, 32216392, 15803696, 26075960, 18649751, 131072, 33406434, 4220928, 32663240, 15706307, 4277181, 30500612]

/-- Witness masks of row `r`. -/
def Dn (r : ℕ) : List ℕ := (if r < 526 then (if r < 506 then (if r < 496 then (if r < 491 then (if r < 488 then (if r < 487 then d486 else d487) else (if r < 489 then d488 else (if r < 490 then d489 else d490))) else (if r < 493 then (if r < 492 then d491 else d492) else (if r < 494 then d493 else (if r < 495 then d494 else d495)))) else (if r < 501 then (if r < 498 then (if r < 497 then d496 else d497) else (if r < 499 then d498 else (if r < 500 then d499 else d500))) else (if r < 503 then (if r < 502 then d501 else d502) else (if r < 504 then d503 else (if r < 505 then d504 else d505))))) else (if r < 516 then (if r < 511 then (if r < 508 then (if r < 507 then d506 else d507) else (if r < 509 then d508 else (if r < 510 then d509 else d510))) else (if r < 513 then (if r < 512 then d511 else d512) else (if r < 514 then d513 else (if r < 515 then d514 else d515)))) else (if r < 521 then (if r < 518 then (if r < 517 then d516 else d517) else (if r < 519 then d518 else (if r < 520 then d519 else d520))) else (if r < 523 then (if r < 522 then d521 else d522) else (if r < 524 then d523 else (if r < 525 then d524 else d525)))))) else (if r < 546 then (if r < 536 then (if r < 531 then (if r < 528 then (if r < 527 then d526 else d527) else (if r < 529 then d528 else (if r < 530 then d529 else d530))) else (if r < 533 then (if r < 532 then d531 else d532) else (if r < 534 then d533 else (if r < 535 then d534 else d535)))) else (if r < 541 then (if r < 538 then (if r < 537 then d536 else d537) else (if r < 539 then d538 else (if r < 540 then d539 else d540))) else (if r < 543 then (if r < 542 then d541 else d542) else (if r < 544 then d543 else (if r < 545 then d544 else d545))))) else (if r < 556 then (if r < 551 then (if r < 548 then (if r < 547 then d546 else d547) else (if r < 549 then d548 else (if r < 550 then d549 else d550))) else (if r < 553 then (if r < 552 then d551 else d552) else (if r < 554 then d553 else (if r < 555 then d554 else d555)))) else (if r < 561 then (if r < 558 then (if r < 557 then d556 else d557) else (if r < 559 then d558 else (if r < 560 then d559 else d560))) else (if r < 564 then (if r < 562 then d561 else (if r < 563 then d562 else d563)) else (if r < 565 then d564 else (if r < 566 then d565 else d566)))))))

/-- The witness vector of row `r`. -/
def wv (r : ℕ) (c : Fin 625) : ℤ :=
  match F.symm c with
  | (t, s) => if ((Dn r).getD (e s).val 0).testBit t.val then 1 else 0

theorem wv_F (r : ℕ) (t : Fin 25) (s : Fin 7 ⊕ (Fin 9 ⊕ Fin 9)) :
    wv r (F (t, s)) = if ((Dn r).getD (e s).val 0).testBit t.val then 1 else 0 := by
  simp [wv]

/-- Combined mask whose parity is the entry `(i,j,k)` of `A * wv r`. -/
def cmb (r : ℕ) (i : Fin 7) (j k : Fin 9) : ℕ :=
  (Ym j &&& Zm k &&& (Dn r).getD (e (.inl i)).val 0) ^^^
    (Xm i &&& Zm k &&& (Dn r).getD (e (.inr (.inl j))).val 0) ^^^
    (Xm i &&& Ym j &&& (Dn r).getD (e (.inr (.inr k))).val 0)

theorem bool6 : ∀ a b c d f g : Bool,
    ((((if a then 1 else 0 : ℤ) * (if b then 1 else 0 : ℤ) : ℤ) : ZMod 2) * (((if c then 1 else 0 : ℤ)) : ZMod 2) +
      (((if d then 1 else 0 : ℤ) * (if b then 1 else 0 : ℤ) : ℤ) : ZMod 2) * (((if f then 1 else 0 : ℤ)) : ZMod 2) +
      (((if d then 1 else 0 : ℤ) * (if a then 1 else 0 : ℤ) : ℤ) : ZMod 2) * (((if g then 1 else 0 : ℤ)) : ZMod 2)) =
    (if ((a && b && c) ^^ (d && b && f) ^^ (d && a && g)) then 1 else 0 : ZMod 2) := by
  decide

theorem entry2 (r : ℕ) (i : Fin 7) (j k : Fin 9) :
    (A.map (Int.castRingHom (ZMod 2))).mulVec (fun c => ((wv r c : ℤ) : ZMod 2)) (E (i, j, k)) =
      ∑ t : Fin 25, (if (cmb r i j k).testBit t.val then 1 else 0 : ZMod 2) := by
  rw [entry]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [wv_F, bit_x, bit_y, bit_z]
  have := bool6 ((Ym j).testBit t.val) ((Zm k).testBit t.val) (((Dn r).getD (e (.inl i)).val 0).testBit t.val)
    ((Xm i).testBit t.val) (((Dn r).getD (e (.inr (.inl j))).val 0).testBit t.val)
    (((Dn r).getD (e (.inr (.inr k))).val 0).testBit t.val)
  rw [cmb, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_land, Nat.testBit_land,
    Nat.testBit_land, Nat.testBit_land, Nat.testBit_land]
  convert this using 2

/-- Parity of the low `k` bits of `n`. -/
def par : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, n => xor (par k n) (n.testBit k)

theorem sum_par (n : ℕ) : ∀ m : ℕ,
    (∑ t : Fin m, (if n.testBit t.val then 1 else 0 : ZMod 2)) = if par m n then 1 else 0
  | 0 => by simp [par]
  | m+1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_par n m]
    simp only [par]
    rcases Bool.eq_false_or_eq_true (par m n) with h | h <;>
      rcases Bool.eq_false_or_eq_true (n.testBit m) with h' | h' <;> simp [h, h'] <;> decide

/-- The entry mask on natural-number indices. -/
def cmbN (d : List ℕ) (i j k : ℕ) : ℕ :=
  (YL.getD j 0 &&& ZL.getD k 0 &&& d.getD i 0) ^^^ (XL.getD i 0 &&& ZL.getD k 0 &&& d.getD (7+j) 0) ^^^
    (XL.getD i 0 &&& YL.getD j 0 &&& d.getD (16+k) 0)

/-- The row check: `A * wv r` is the `r`-th unit vector. -/
def chk (d : List ℕ) (r : ℕ) : Prop :=
  ∀ i < 7, ∀ j < 9, ∀ k < 9, par 25 (cmbN d i j k) = (i*81+j*9+k == r)

instance (d : List ℕ) (r : ℕ) : Decidable (chk d r) := by unfold chk; infer_instance

theorem good_of_chk (r : Fin 567) (h : chk (Dn r.val) r.val) (i : Fin 7) (j k : Fin 9) :
    (∑ t : Fin 25, (if (cmb r.val i j k).testBit t.val then 1 else 0 : ZMod 2)) =
      if E (i, j, k) = r then 1 else 0 := by
  rw [sum_par]
  have h' := h i.val i.isLt j.val j.isLt k.val k.isLt
  have hc : cmb r.val i j k = cmbN (Dn r.val) i.val j.val k.val := by
    have h16 : 7 + (k.val + 9) = 16 + k.val := by omega
    simp [cmb, cmbN, Xm, Ym, Zm, e, finSumFinEquiv, h16]
  rw [hc, h']
  have hE : (E (i, j, k) = r) ↔ (i.val*81+j.val*9+k.val = r.val) := by
    rw [Fin.ext_iff]
    simp [E, finProdFinEquiv]
    constructor <;> intro hh <;> omega
  by_cases hh : i.val*81+j.val*9+k.val = r.val
  · simp [hh, hE.mpr hh]
  · have : ¬ E (i, j, k) = r := fun h2 => hh (hE.mp h2)
    simp [hh, this]

theorem row486 : chk d486 486 := by decide +kernel
theorem row487 : chk d487 487 := by decide +kernel
theorem row488 : chk d488 488 := by decide +kernel
theorem row489 : chk d489 489 := by decide +kernel
theorem row490 : chk d490 490 := by decide +kernel
theorem row491 : chk d491 491 := by decide +kernel
theorem row492 : chk d492 492 := by decide +kernel
theorem row493 : chk d493 493 := by decide +kernel
theorem row494 : chk d494 494 := by decide +kernel
theorem row495 : chk d495 495 := by decide +kernel
theorem row496 : chk d496 496 := by decide +kernel
theorem row497 : chk d497 497 := by decide +kernel
theorem row498 : chk d498 498 := by decide +kernel
theorem row499 : chk d499 499 := by decide +kernel
theorem row500 : chk d500 500 := by decide +kernel
theorem row501 : chk d501 501 := by decide +kernel
theorem row502 : chk d502 502 := by decide +kernel
theorem row503 : chk d503 503 := by decide +kernel
theorem row504 : chk d504 504 := by decide +kernel
theorem row505 : chk d505 505 := by decide +kernel
theorem row506 : chk d506 506 := by decide +kernel
theorem row507 : chk d507 507 := by decide +kernel
theorem row508 : chk d508 508 := by decide +kernel
theorem row509 : chk d509 509 := by decide +kernel
theorem row510 : chk d510 510 := by decide +kernel
theorem row511 : chk d511 511 := by decide +kernel
theorem row512 : chk d512 512 := by decide +kernel
theorem row513 : chk d513 513 := by decide +kernel
theorem row514 : chk d514 514 := by decide +kernel
theorem row515 : chk d515 515 := by decide +kernel
theorem row516 : chk d516 516 := by decide +kernel
theorem row517 : chk d517 517 := by decide +kernel
theorem row518 : chk d518 518 := by decide +kernel
theorem row519 : chk d519 519 := by decide +kernel
theorem row520 : chk d520 520 := by decide +kernel
theorem row521 : chk d521 521 := by decide +kernel
theorem row522 : chk d522 522 := by decide +kernel
theorem row523 : chk d523 523 := by decide +kernel
theorem row524 : chk d524 524 := by decide +kernel
theorem row525 : chk d525 525 := by decide +kernel
theorem row526 : chk d526 526 := by decide +kernel
theorem row527 : chk d527 527 := by decide +kernel
theorem row528 : chk d528 528 := by decide +kernel
theorem row529 : chk d529 529 := by decide +kernel
theorem row530 : chk d530 530 := by decide +kernel
theorem row531 : chk d531 531 := by decide +kernel
theorem row532 : chk d532 532 := by decide +kernel
theorem row533 : chk d533 533 := by decide +kernel
theorem row534 : chk d534 534 := by decide +kernel
theorem row535 : chk d535 535 := by decide +kernel
theorem row536 : chk d536 536 := by decide +kernel
theorem row537 : chk d537 537 := by decide +kernel
theorem row538 : chk d538 538 := by decide +kernel
theorem row539 : chk d539 539 := by decide +kernel
theorem row540 : chk d540 540 := by decide +kernel
theorem row541 : chk d541 541 := by decide +kernel
theorem row542 : chk d542 542 := by decide +kernel
theorem row543 : chk d543 543 := by decide +kernel
theorem row544 : chk d544 544 := by decide +kernel
theorem row545 : chk d545 545 := by decide +kernel
theorem row546 : chk d546 546 := by decide +kernel
theorem row547 : chk d547 547 := by decide +kernel
theorem row548 : chk d548 548 := by decide +kernel
theorem row549 : chk d549 549 := by decide +kernel
theorem row550 : chk d550 550 := by decide +kernel
theorem row551 : chk d551 551 := by decide +kernel
theorem row552 : chk d552 552 := by decide +kernel
theorem row553 : chk d553 553 := by decide +kernel
theorem row554 : chk d554 554 := by decide +kernel
theorem row555 : chk d555 555 := by decide +kernel
theorem row556 : chk d556 556 := by decide +kernel
theorem row557 : chk d557 557 := by decide +kernel
theorem row558 : chk d558 558 := by decide +kernel
theorem row559 : chk d559 559 := by decide +kernel
theorem row560 : chk d560 560 := by decide +kernel
theorem row561 : chk d561 561 := by decide +kernel
theorem row562 : chk d562 562 := by decide +kernel
theorem row563 : chk d563 563 := by decide +kernel
theorem row564 : chk d564 564 := by decide +kernel
theorem row565 : chk d565 565 := by decide +kernel
theorem row566 : chk d566 566 := by decide +kernel

theorem allrows (r : ℕ) (h1 : 486 ≤ r) (h2 : r < 567) : chk (Dn r) r := by
  interval_cases r
  · exact row486
  · exact row487
  · exact row488
  · exact row489
  · exact row490
  · exact row491
  · exact row492
  · exact row493
  · exact row494
  · exact row495
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511
  · exact row512
  · exact row513
  · exact row514
  · exact row515
  · exact row516
  · exact row517
  · exact row518
  · exact row519
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535
  · exact row536
  · exact row537
  · exact row538
  · exact row539
  · exact row540
  · exact row541
  · exact row542
  · exact row543
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559
  · exact row560
  · exact row561
  · exact row562
  · exact row563
  · exact row564
  · exact row565
  · exact row566

end OMA.S0805H4

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H4 := by
  show ∀ row : Fin 567, _ → ∃ v : Fin 625 → ℤ,
    ((OMA.S0805H4.A).map (Int.castRingHom (ZMod 2))).mulVec (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0
  intro row hrow
  refine ⟨OMA.S0805H4.wv row.val, ?_⟩
  funext r
  obtain ⟨⟨i, j, k⟩, rfl⟩ := OMA.S0805H4.E.surjective r
  rw [OMA.S0805H4.entry2]
  exact OMA.S0805H4.good_of_chk row (OMA.S0805H4.allrows row.val (by omega) (by omega)) i j k
