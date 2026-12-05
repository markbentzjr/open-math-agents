import OMAStatements.S_mo_447278
import Mathlib.Tactic

open Finset
namespace Mo447278

theorem b0 : bernoulli' 0 = 1 := bernoulli'_zero
theorem b1 : bernoulli' 1 = (1 : ℚ) / 2 := bernoulli'_one
theorem b2 : bernoulli' 2 = (1 : ℚ) / 6 := bernoulli'_two
theorem b3 : bernoulli' 3 = 0 := bernoulli'_three
theorem b4 : bernoulli' 4 = (-1 : ℚ) / 30 := bernoulli'_four

theorem b5 : bernoulli' 5 = 0 := by
  have c5_2 : Nat.choose 5 2 = 10 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, c5_2]

theorem b6 : bernoulli' 6 = (1 : ℚ) / 42 := by
  have c6_2 : Nat.choose 6 2 = 15 := by decide +kernel
  have c6_4 : Nat.choose 6 4 = 15 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, c6_2, c6_4]

theorem b7 : bernoulli' 7 = 0 := by
  have c7_2 : Nat.choose 7 2 = 21 := by decide +kernel
  have c7_4 : Nat.choose 7 4 = 35 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, c7_2, c7_4]

theorem b8 : bernoulli' 8 = (-1 : ℚ) / 30 := by
  have c8_2 : Nat.choose 8 2 = 28 := by decide +kernel
  have c8_4 : Nat.choose 8 4 = 70 := by decide +kernel
  have c8_6 : Nat.choose 8 6 = 28 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, c8_2, c8_4, c8_6]

theorem b9 : bernoulli' 9 = 0 := by
  have c9_2 : Nat.choose 9 2 = 36 := by decide +kernel
  have c9_4 : Nat.choose 9 4 = 126 := by decide +kernel
  have c9_6 : Nat.choose 9 6 = 84 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, c9_2, c9_4, c9_6]

theorem b10 : bernoulli' 10 = (5 : ℚ) / 66 := by
  have c10_2 : Nat.choose 10 2 = 45 := by decide +kernel
  have c10_4 : Nat.choose 10 4 = 210 := by decide +kernel
  have c10_6 : Nat.choose 10 6 = 210 := by decide +kernel
  have c10_8 : Nat.choose 10 8 = 45 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, c10_2, c10_4, c10_6, c10_8]

theorem b11 : bernoulli' 11 = 0 := by
  have c11_2 : Nat.choose 11 2 = 55 := by decide +kernel
  have c11_4 : Nat.choose 11 4 = 330 := by decide +kernel
  have c11_6 : Nat.choose 11 6 = 462 := by decide +kernel
  have c11_8 : Nat.choose 11 8 = 165 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, c11_2, c11_4, c11_6, c11_8]

theorem b12 : bernoulli' 12 = (-691 : ℚ) / 2730 := by
  have c12_2 : Nat.choose 12 2 = 66 := by decide +kernel
  have c12_4 : Nat.choose 12 4 = 495 := by decide +kernel
  have c12_6 : Nat.choose 12 6 = 924 := by decide +kernel
  have c12_8 : Nat.choose 12 8 = 495 := by decide +kernel
  have c12_10 : Nat.choose 12 10 = 66 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, c12_2, c12_4, c12_6, c12_8, c12_10]

theorem b13 : bernoulli' 13 = 0 := by
  have c13_2 : Nat.choose 13 2 = 78 := by decide +kernel
  have c13_4 : Nat.choose 13 4 = 715 := by decide +kernel
  have c13_6 : Nat.choose 13 6 = 1716 := by decide +kernel
  have c13_8 : Nat.choose 13 8 = 1287 := by decide +kernel
  have c13_10 : Nat.choose 13 10 = 286 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, c13_2, c13_4, c13_6, c13_8, c13_10]

theorem b14 : bernoulli' 14 = (7 : ℚ) / 6 := by
  have c14_2 : Nat.choose 14 2 = 91 := by decide +kernel
  have c14_4 : Nat.choose 14 4 = 1001 := by decide +kernel
  have c14_6 : Nat.choose 14 6 = 3003 := by decide +kernel
  have c14_8 : Nat.choose 14 8 = 3003 := by decide +kernel
  have c14_10 : Nat.choose 14 10 = 1001 := by decide +kernel
  have c14_12 : Nat.choose 14 12 = 91 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, c14_2, c14_4, c14_6, c14_8, c14_10, c14_12]

theorem b15 : bernoulli' 15 = 0 := by
  have c15_2 : Nat.choose 15 2 = 105 := by decide +kernel
  have c15_4 : Nat.choose 15 4 = 1365 := by decide +kernel
  have c15_6 : Nat.choose 15 6 = 5005 := by decide +kernel
  have c15_8 : Nat.choose 15 8 = 6435 := by decide +kernel
  have c15_10 : Nat.choose 15 10 = 3003 := by decide +kernel
  have c15_12 : Nat.choose 15 12 = 455 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, c15_2, c15_4, c15_6, c15_8, c15_10, c15_12]

theorem b16 : bernoulli' 16 = (-3617 : ℚ) / 510 := by
  have c16_2 : Nat.choose 16 2 = 120 := by decide +kernel
  have c16_4 : Nat.choose 16 4 = 1820 := by decide +kernel
  have c16_6 : Nat.choose 16 6 = 8008 := by decide +kernel
  have c16_8 : Nat.choose 16 8 = 12870 := by decide +kernel
  have c16_10 : Nat.choose 16 10 = 8008 := by decide +kernel
  have c16_12 : Nat.choose 16 12 = 1820 := by decide +kernel
  have c16_14 : Nat.choose 16 14 = 120 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, c16_2, c16_4, c16_6, c16_8, c16_10, c16_12, c16_14]

theorem b17 : bernoulli' 17 = 0 := by
  have c17_2 : Nat.choose 17 2 = 136 := by decide +kernel
  have c17_4 : Nat.choose 17 4 = 2380 := by decide +kernel
  have c17_6 : Nat.choose 17 6 = 12376 := by decide +kernel
  have c17_8 : Nat.choose 17 8 = 24310 := by decide +kernel
  have c17_10 : Nat.choose 17 10 = 19448 := by decide +kernel
  have c17_12 : Nat.choose 17 12 = 6188 := by decide +kernel
  have c17_14 : Nat.choose 17 14 = 680 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, c17_2, c17_4, c17_6, c17_8, c17_10, c17_12, c17_14]

theorem b18 : bernoulli' 18 = (43867 : ℚ) / 798 := by
  have c18_2 : Nat.choose 18 2 = 153 := by decide +kernel
  have c18_4 : Nat.choose 18 4 = 3060 := by decide +kernel
  have c18_6 : Nat.choose 18 6 = 18564 := by decide +kernel
  have c18_8 : Nat.choose 18 8 = 43758 := by decide +kernel
  have c18_10 : Nat.choose 18 10 = 43758 := by decide +kernel
  have c18_12 : Nat.choose 18 12 = 18564 := by decide +kernel
  have c18_14 : Nat.choose 18 14 = 3060 := by decide +kernel
  have c18_16 : Nat.choose 18 16 = 153 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, c18_2, c18_4, c18_6, c18_8, c18_10, c18_12, c18_14, c18_16]

theorem b19 : bernoulli' 19 = 0 := by
  have c19_2 : Nat.choose 19 2 = 171 := by decide +kernel
  have c19_4 : Nat.choose 19 4 = 3876 := by decide +kernel
  have c19_6 : Nat.choose 19 6 = 27132 := by decide +kernel
  have c19_8 : Nat.choose 19 8 = 75582 := by decide +kernel
  have c19_10 : Nat.choose 19 10 = 92378 := by decide +kernel
  have c19_12 : Nat.choose 19 12 = 50388 := by decide +kernel
  have c19_14 : Nat.choose 19 14 = 11628 := by decide +kernel
  have c19_16 : Nat.choose 19 16 = 969 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, c19_2, c19_4, c19_6, c19_8, c19_10, c19_12, c19_14, c19_16]

theorem b20 : bernoulli' 20 = (-174611 : ℚ) / 330 := by
  have c20_2 : Nat.choose 20 2 = 190 := by decide +kernel
  have c20_4 : Nat.choose 20 4 = 4845 := by decide +kernel
  have c20_6 : Nat.choose 20 6 = 38760 := by decide +kernel
  have c20_8 : Nat.choose 20 8 = 125970 := by decide +kernel
  have c20_10 : Nat.choose 20 10 = 184756 := by decide +kernel
  have c20_12 : Nat.choose 20 12 = 125970 := by decide +kernel
  have c20_14 : Nat.choose 20 14 = 38760 := by decide +kernel
  have c20_16 : Nat.choose 20 16 = 4845 := by decide +kernel
  have c20_18 : Nat.choose 20 18 = 190 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, c20_2, c20_4, c20_6, c20_8, c20_10, c20_12, c20_14, c20_16, c20_18]

theorem b21 : bernoulli' 21 = 0 := by
  have c21_2 : Nat.choose 21 2 = 210 := by decide +kernel
  have c21_4 : Nat.choose 21 4 = 5985 := by decide +kernel
  have c21_6 : Nat.choose 21 6 = 54264 := by decide +kernel
  have c21_8 : Nat.choose 21 8 = 203490 := by decide +kernel
  have c21_10 : Nat.choose 21 10 = 352716 := by decide +kernel
  have c21_12 : Nat.choose 21 12 = 293930 := by decide +kernel
  have c21_14 : Nat.choose 21 14 = 116280 := by decide +kernel
  have c21_16 : Nat.choose 21 16 = 20349 := by decide +kernel
  have c21_18 : Nat.choose 21 18 = 1330 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, c21_2, c21_4, c21_6, c21_8, c21_10, c21_12, c21_14, c21_16, c21_18]

theorem b22 : bernoulli' 22 = (854513 : ℚ) / 138 := by
  have c22_2 : Nat.choose 22 2 = 231 := by decide +kernel
  have c22_4 : Nat.choose 22 4 = 7315 := by decide +kernel
  have c22_6 : Nat.choose 22 6 = 74613 := by decide +kernel
  have c22_8 : Nat.choose 22 8 = 319770 := by decide +kernel
  have c22_10 : Nat.choose 22 10 = 646646 := by decide +kernel
  have c22_12 : Nat.choose 22 12 = 646646 := by decide +kernel
  have c22_14 : Nat.choose 22 14 = 319770 := by decide +kernel
  have c22_16 : Nat.choose 22 16 = 74613 := by decide +kernel
  have c22_18 : Nat.choose 22 18 = 7315 := by decide +kernel
  have c22_20 : Nat.choose 22 20 = 231 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, c22_2, c22_4, c22_6, c22_8, c22_10, c22_12, c22_14, c22_16, c22_18, c22_20]

theorem b23 : bernoulli' 23 = 0 := by
  have c23_2 : Nat.choose 23 2 = 253 := by decide +kernel
  have c23_4 : Nat.choose 23 4 = 8855 := by decide +kernel
  have c23_6 : Nat.choose 23 6 = 100947 := by decide +kernel
  have c23_8 : Nat.choose 23 8 = 490314 := by decide +kernel
  have c23_10 : Nat.choose 23 10 = 1144066 := by decide +kernel
  have c23_12 : Nat.choose 23 12 = 1352078 := by decide +kernel
  have c23_14 : Nat.choose 23 14 = 817190 := by decide +kernel
  have c23_16 : Nat.choose 23 16 = 245157 := by decide +kernel
  have c23_18 : Nat.choose 23 18 = 33649 := by decide +kernel
  have c23_20 : Nat.choose 23 20 = 1771 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, c23_2, c23_4, c23_6, c23_8, c23_10, c23_12, c23_14, c23_16, c23_18, c23_20]

theorem b24 : bernoulli' 24 = (-236364091 : ℚ) / 2730 := by
  have c24_2 : Nat.choose 24 2 = 276 := by decide +kernel
  have c24_4 : Nat.choose 24 4 = 10626 := by decide +kernel
  have c24_6 : Nat.choose 24 6 = 134596 := by decide +kernel
  have c24_8 : Nat.choose 24 8 = 735471 := by decide +kernel
  have c24_10 : Nat.choose 24 10 = 1961256 := by decide +kernel
  have c24_12 : Nat.choose 24 12 = 2704156 := by decide +kernel
  have c24_14 : Nat.choose 24 14 = 1961256 := by decide +kernel
  have c24_16 : Nat.choose 24 16 = 735471 := by decide +kernel
  have c24_18 : Nat.choose 24 18 = 134596 := by decide +kernel
  have c24_20 : Nat.choose 24 20 = 10626 := by decide +kernel
  have c24_22 : Nat.choose 24 22 = 276 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, c24_2, c24_4, c24_6, c24_8, c24_10, c24_12, c24_14, c24_16, c24_18, c24_20, c24_22]

theorem b25 : bernoulli' 25 = 0 := by
  have c25_2 : Nat.choose 25 2 = 300 := by decide +kernel
  have c25_4 : Nat.choose 25 4 = 12650 := by decide +kernel
  have c25_6 : Nat.choose 25 6 = 177100 := by decide +kernel
  have c25_8 : Nat.choose 25 8 = 1081575 := by decide +kernel
  have c25_10 : Nat.choose 25 10 = 3268760 := by decide +kernel
  have c25_12 : Nat.choose 25 12 = 5200300 := by decide +kernel
  have c25_14 : Nat.choose 25 14 = 4457400 := by decide +kernel
  have c25_16 : Nat.choose 25 16 = 2042975 := by decide +kernel
  have c25_18 : Nat.choose 25 18 = 480700 := by decide +kernel
  have c25_20 : Nat.choose 25 20 = 53130 := by decide +kernel
  have c25_22 : Nat.choose 25 22 = 2300 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, c25_2, c25_4, c25_6, c25_8, c25_10, c25_12, c25_14, c25_16, c25_18, c25_20, c25_22]

theorem b26 : bernoulli' 26 = (8553103 : ℚ) / 6 := by
  have c26_2 : Nat.choose 26 2 = 325 := by decide +kernel
  have c26_4 : Nat.choose 26 4 = 14950 := by decide +kernel
  have c26_6 : Nat.choose 26 6 = 230230 := by decide +kernel
  have c26_8 : Nat.choose 26 8 = 1562275 := by decide +kernel
  have c26_10 : Nat.choose 26 10 = 5311735 := by decide +kernel
  have c26_12 : Nat.choose 26 12 = 9657700 := by decide +kernel
  have c26_14 : Nat.choose 26 14 = 9657700 := by decide +kernel
  have c26_16 : Nat.choose 26 16 = 5311735 := by decide +kernel
  have c26_18 : Nat.choose 26 18 = 1562275 := by decide +kernel
  have c26_20 : Nat.choose 26 20 = 230230 := by decide +kernel
  have c26_22 : Nat.choose 26 22 = 14950 := by decide +kernel
  have c26_24 : Nat.choose 26 24 = 325 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, c26_2, c26_4, c26_6, c26_8, c26_10, c26_12, c26_14, c26_16, c26_18, c26_20, c26_22, c26_24]

theorem b27 : bernoulli' 27 = 0 := by
  have c27_2 : Nat.choose 27 2 = 351 := by decide +kernel
  have c27_4 : Nat.choose 27 4 = 17550 := by decide +kernel
  have c27_6 : Nat.choose 27 6 = 296010 := by decide +kernel
  have c27_8 : Nat.choose 27 8 = 2220075 := by decide +kernel
  have c27_10 : Nat.choose 27 10 = 8436285 := by decide +kernel
  have c27_12 : Nat.choose 27 12 = 17383860 := by decide +kernel
  have c27_14 : Nat.choose 27 14 = 20058300 := by decide +kernel
  have c27_16 : Nat.choose 27 16 = 13037895 := by decide +kernel
  have c27_18 : Nat.choose 27 18 = 4686825 := by decide +kernel
  have c27_20 : Nat.choose 27 20 = 888030 := by decide +kernel
  have c27_22 : Nat.choose 27 22 = 80730 := by decide +kernel
  have c27_24 : Nat.choose 27 24 = 2925 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, c27_2, c27_4, c27_6, c27_8, c27_10, c27_12, c27_14, c27_16, c27_18, c27_20, c27_22, c27_24]

theorem b28 : bernoulli' 28 = (-23749461029 : ℚ) / 870 := by
  have c28_2 : Nat.choose 28 2 = 378 := by decide +kernel
  have c28_4 : Nat.choose 28 4 = 20475 := by decide +kernel
  have c28_6 : Nat.choose 28 6 = 376740 := by decide +kernel
  have c28_8 : Nat.choose 28 8 = 3108105 := by decide +kernel
  have c28_10 : Nat.choose 28 10 = 13123110 := by decide +kernel
  have c28_12 : Nat.choose 28 12 = 30421755 := by decide +kernel
  have c28_14 : Nat.choose 28 14 = 40116600 := by decide +kernel
  have c28_16 : Nat.choose 28 16 = 30421755 := by decide +kernel
  have c28_18 : Nat.choose 28 18 = 13123110 := by decide +kernel
  have c28_20 : Nat.choose 28 20 = 3108105 := by decide +kernel
  have c28_22 : Nat.choose 28 22 = 376740 := by decide +kernel
  have c28_24 : Nat.choose 28 24 = 20475 := by decide +kernel
  have c28_26 : Nat.choose 28 26 = 378 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, c28_2, c28_4, c28_6, c28_8, c28_10, c28_12, c28_14, c28_16, c28_18, c28_20, c28_22, c28_24, c28_26]

theorem b29 : bernoulli' 29 = 0 := by
  have c29_2 : Nat.choose 29 2 = 406 := by decide +kernel
  have c29_4 : Nat.choose 29 4 = 23751 := by decide +kernel
  have c29_6 : Nat.choose 29 6 = 475020 := by decide +kernel
  have c29_8 : Nat.choose 29 8 = 4292145 := by decide +kernel
  have c29_10 : Nat.choose 29 10 = 20030010 := by decide +kernel
  have c29_12 : Nat.choose 29 12 = 51895935 := by decide +kernel
  have c29_14 : Nat.choose 29 14 = 77558760 := by decide +kernel
  have c29_16 : Nat.choose 29 16 = 67863915 := by decide +kernel
  have c29_18 : Nat.choose 29 18 = 34597290 := by decide +kernel
  have c29_20 : Nat.choose 29 20 = 10015005 := by decide +kernel
  have c29_22 : Nat.choose 29 22 = 1560780 := by decide +kernel
  have c29_24 : Nat.choose 29 24 = 118755 := by decide +kernel
  have c29_26 : Nat.choose 29 26 = 3654 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, c29_2, c29_4, c29_6, c29_8, c29_10, c29_12, c29_14, c29_16, c29_18, c29_20, c29_22, c29_24, c29_26]

theorem b30 : bernoulli' 30 = (8615841276005 : ℚ) / 14322 := by
  have c30_2 : Nat.choose 30 2 = 435 := by decide +kernel
  have c30_4 : Nat.choose 30 4 = 27405 := by decide +kernel
  have c30_6 : Nat.choose 30 6 = 593775 := by decide +kernel
  have c30_8 : Nat.choose 30 8 = 5852925 := by decide +kernel
  have c30_10 : Nat.choose 30 10 = 30045015 := by decide +kernel
  have c30_12 : Nat.choose 30 12 = 86493225 := by decide +kernel
  have c30_14 : Nat.choose 30 14 = 145422675 := by decide +kernel
  have c30_16 : Nat.choose 30 16 = 145422675 := by decide +kernel
  have c30_18 : Nat.choose 30 18 = 86493225 := by decide +kernel
  have c30_20 : Nat.choose 30 20 = 30045015 := by decide +kernel
  have c30_22 : Nat.choose 30 22 = 5852925 := by decide +kernel
  have c30_24 : Nat.choose 30 24 = 593775 := by decide +kernel
  have c30_26 : Nat.choose 30 26 = 27405 := by decide +kernel
  have c30_28 : Nat.choose 30 28 = 435 := by decide +kernel
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, c30_2, c30_4, c30_6, c30_8, c30_10, c30_12, c30_14, c30_16, c30_18, c30_20, c30_22, c30_24, c30_26, c30_28]

end Mo447278

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  interval_cases n <;> simp only [Mo447278.b0, Mo447278.b1, Mo447278.b2, Mo447278.b3, Mo447278.b4, Mo447278.b5, Mo447278.b6, Mo447278.b7, Mo447278.b8, Mo447278.b9, Mo447278.b10, Mo447278.b11, Mo447278.b12, Mo447278.b13, Mo447278.b14, Mo447278.b15, Mo447278.b16, Mo447278.b17, Mo447278.b18, Mo447278.b19, Mo447278.b20, Mo447278.b21, Mo447278.b22, Mo447278.b23, Mo447278.b24, Mo447278.b25, Mo447278.b26, Mo447278.b27, Mo447278.b28, Mo447278.b29, Mo447278.b30] <;> decide +kernel
