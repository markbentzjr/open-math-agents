import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Finset.mem_sub.2 ⟨a + a, Finset.add_mem_add ha ha, a + a, Finset.add_mem_add ha ha, by ring⟩
  · exact Finset.mem_sub.2 ⟨a + a, Finset.add_mem_add ha ha, a + b, Finset.add_mem_add ha hb, by ring⟩
  · exact Finset.mem_sub.2 ⟨c + c, Finset.add_mem_add hc hc, c + d, Finset.add_mem_add hc hd, by ring⟩
  · exact Finset.mem_sub.2 ⟨a + c, Finset.add_mem_add ha hc, b + d, Finset.add_mem_add hb hd, by ring⟩
