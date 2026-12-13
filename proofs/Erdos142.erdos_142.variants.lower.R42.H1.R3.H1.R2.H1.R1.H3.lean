import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R1.H3 := by
  intro f hnonneg hanti hsum
  exact (summable_condensed_iff_of_nonneg hnonneg fun _ _ _ hmn => hanti hmn).mpr hsum
