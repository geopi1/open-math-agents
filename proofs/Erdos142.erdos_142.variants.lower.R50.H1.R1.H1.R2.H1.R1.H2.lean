import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1.H2 := by
  intro r hr A c
  by_contra h
  push Not at h
  have hsum : A.card = ∑ j : Fin r, (A.filter fun x => c x = j).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (s := A) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hlt : ∑ j : Fin r, r * (A.filter fun x => c x = j).card < ∑ _j : Fin r, A.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  have hmul : ∑ j : Fin r, r * (A.filter fun x => c x = j).card = r * A.card := by
    rw [← Finset.mul_sum, ← hsum]
  have hconst : ∑ _j : Fin r, A.card = r * A.card := by simp
  rw [hmul, hconst] at hlt
  omega
