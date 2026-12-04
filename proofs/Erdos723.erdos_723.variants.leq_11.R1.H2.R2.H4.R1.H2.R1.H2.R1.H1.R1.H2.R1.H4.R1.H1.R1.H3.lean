import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

/-! Enumerate the pairwise disjoint supports among the first eleven selected points. -/

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private theorem main : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3
  decide

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  have checked := main
  exact checked
