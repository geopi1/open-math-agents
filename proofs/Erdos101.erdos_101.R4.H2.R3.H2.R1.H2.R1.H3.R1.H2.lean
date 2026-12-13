import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro ε hε
  refine ⟨ε / 2, by linarith, ?_⟩
  intro α B f n hn hBcard hbound hsum
  let H := B.filter (fun e => ε / 2 * (n : ℝ) ≤ (f e : ℝ))
  let L := B.filter (fun e => ¬ ε / 2 * (n : ℝ) ≤ (f e : ℝ))
  have hsplit : ∑ e ∈ H, (f e : ℝ) + ∑ e ∈ L, (f e : ℝ) = ∑ e ∈ B, (f e : ℝ) :=
    Finset.sum_filter_add_sum_filter_not B (fun e => ε / 2 * (n : ℝ) ≤ (f e : ℝ))
      (fun e => (f e : ℝ))
  have hH : ∑ e ∈ H, (f e : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    calc
      ∑ e ∈ H, (f e : ℝ) ≤ ∑ _e ∈ H, (n : ℝ) :=
        Finset.sum_le_sum fun e he => Nat.cast_le.mpr (hbound e (Finset.mem_filter.mp he).1)
      _ = (H.card : ℝ) * (n : ℝ) := by simp
  have hL_sum : ∑ e ∈ L, (f e : ℝ) ≤ (L.card : ℝ) * (ε / 2 * (n : ℝ)) := by
    calc
      ∑ e ∈ L, (f e : ℝ) ≤ ∑ _e ∈ L, (ε / 2 * (n : ℝ)) :=
        Finset.sum_le_sum fun e he => le_of_lt (not_le.mp (Finset.mem_filter.mp he).2)
      _ = (L.card : ℝ) * (ε / 2 * (n : ℝ)) := by simp
  have hLcard : (L.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans hBcard
  have hnonneg : 0 ≤ ε / 2 * (n : ℝ) := by positivity
  have hL : ∑ e ∈ L, (f e : ℝ) ≤ ε / 2 * (n : ℝ) ^ 3 := by
    calc
      ∑ e ∈ L, (f e : ℝ) ≤ (L.card : ℝ) * (ε / 2 * (n : ℝ)) := hL_sum
      _ ≤ (n : ℝ) ^ 2 * (ε / 2 * (n : ℝ)) := mul_le_mul_of_nonneg_right hLcard hnonneg
      _ = ε / 2 * (n : ℝ) ^ 3 := by ring
  have hneed : ε / 2 * (n : ℝ) ^ 2 * (n : ℝ) ≤ (H.card : ℝ) * (n : ℝ) := by
    have hr : ε / 2 * (n : ℝ) ^ 2 * (n : ℝ) = ε * (n : ℝ) ^ 3 - ε / 2 * (n : ℝ) ^ 3 := by ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact le_of_mul_le_mul_right hneed hn_pos
