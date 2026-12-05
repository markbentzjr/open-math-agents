import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1
import Mathlib

/-! Each `p ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1.H1 := by
  intro p h0 h1 hN
  interval_cases p
  · exfalso; norm_num at h0
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨509, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨821, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨937, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨1657, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2179, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨3671, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨4441, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨4973, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨5261, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨6173, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨6823, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨7841, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨9319, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨10103, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨10513, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨11351, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨11777, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨12659, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨16007, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨17033, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨18637, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨19207, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨22063, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨22669, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨24499, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨26417, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨27733, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨29759, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨31873, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨32587, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨36293, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨37061, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨38629, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨39409, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨44351, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨49523, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨51307, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨52223, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨54059, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨56891, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨57847, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨62753, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨65809, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨68909, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨72101, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨73181, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨76463, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨78691, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨79811, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨85571, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨93949, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨96419, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨97673, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨100183, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨109253, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨113279, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨120067, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨121469, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨124277, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨128549, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨134327, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨138763, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨143281, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨146309, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨150959, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨157217, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨160403, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨166909, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨175211, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨176849, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨185359, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨187067, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨192307, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨195809, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨201163, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨208409, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨212081, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨213919, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨217643, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨228983, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨236699, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨240599, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨248509, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨252509, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨258581, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨270923, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨273029, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨292147, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨298667, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨309707, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨316423, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨323201, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨325477, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨332393, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨343997, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨351059, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨358213, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨360611, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨367849, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨375163, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨380117, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨382549, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨397541, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨410243, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨412831, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨417983, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨425779, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨433627, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨436273, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨452269, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨457661, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨465809, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨476803, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨490733, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨501997, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨516247, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨527809, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨536561, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨545387, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨551311, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨563263, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨572303, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨578363, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨590599, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨596767, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨618587, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨634421, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨653687, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨656917, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨673223, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨676523, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨683119, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨686417, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨703117, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨726779, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨733619, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨737039, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨743917, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨768259, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨775309, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exact ⟨778819, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨785903, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨821747, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨829013, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨843649, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨862117, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨877043, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨884573, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨895879, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨907259, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨934127, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨941879, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨953567, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨965317, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨981133, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exact ⟨993037, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
