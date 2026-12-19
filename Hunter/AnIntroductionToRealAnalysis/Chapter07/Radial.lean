import Hunter.AnIntroductionToRealAnalysis.Chapter07.Metrics

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set

def spoke (x y : E 2) : Prop := ∃ k : ℝ, x = k • y

open Classical in
def rail (x y : E 2) : ℝ :=
  if spoke x y then dist x y else ‖x‖ + ‖y‖

lemma rail_direct {x y : E 2} (h : spoke x y) : rail x y = dist x y :=
  if_pos h

lemma rail_detour {x y : E 2} (h : ¬ spoke x y) : rail x y = ‖x‖ + ‖y‖ :=
  if_neg h

lemma rail_zero (x : E 2) : rail x 0 = ‖x‖ ∧ rail 0 x = ‖x‖ := by
  unfold rail
  simp

lemma rail_lower (x y : E 2) : dist x y ≤ rail x y := by
  unfold rail
  split
  · exact le_rfl
  · simpa using dist_triangle x (0 : E 2) y

lemma spoke_reverse {x y : E 2} (hx : x ≠ 0) (h : spoke x y) : spoke y x := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by rintro rfl; exact hx (zero_smul ℝ y)
  exact ⟨k⁻¹, (inv_smul_smul₀ hk y).symm⟩

lemma rail_symm (x y : E 2) : rail x y = rail y x := by
  by_cases hx : x = 0
  · subst x; rw [(rail_zero y).2, (rail_zero y).1]
  by_cases hy : y = 0
  · subst y; rw [(rail_zero x).2, (rail_zero x).1]
  by_cases h : spoke x y
  · rw [rail_direct h, rail_direct (spoke_reverse hx h), dist_comm]
  · rw [rail_detour h, rail_detour (fun h' => h (spoke_reverse hy h')), add_comm]

theorem example_7_8 : definition_7_1_corrected rail := by
  have diag (x : E 2) : rail x x = 0 := by
    rw [rail_direct (show spoke x x from ⟨1, (one_smul _ x).symm⟩), dist_self]
  refine ⟨fun x y => ⟨dist_nonneg.trans (rail_lower x y), ?_⟩, rail_symm, ?_⟩
  · exact ⟨fun h => dist_eq_zero.mp (le_antisymm ((rail_lower x y).trans h.le) dist_nonneg),
      fun h => h ▸ diag x⟩
  intro x z y
  by_cases h : spoke x y
  · rw [rail_direct h]
    exact (dist_triangle x z y).trans (add_le_add (rail_lower x z) (rail_lower z y))
  rw [rail_detour h]
  by_cases hz : spoke x z
  · have hy : ¬ spoke z y := by
      rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hz
      exact h ⟨a * b, by rw [ha, hb, mul_smul]⟩
    rw [rail_detour hy]
    have hx : ‖x‖ ≤ dist x z + ‖z‖ := by simpa using dist_triangle x z 0
    linarith [rail_lower x z]
  · rw [rail_detour hz]
    have hy : ‖y‖ ≤ ‖z‖ + dist z y := by simpa using dist_triangle (0 : E 2) z y
    linarith [rail_lower z y]

abbrev RadialRouteMetric := example_7_8

theorem p098_l53 (x y : E 2) :
    ((spoke x y ∨ spoke y x) → rail x y = dist x y) ∧
    (¬ (spoke x y ∨ spoke y x) → rail x y = dist x 0 + dist 0 y) := by
  constructor
  · rintro (h | h)
    · exact rail_direct h
    · rw [rail_symm, rail_direct h, dist_comm]
  · intro h
    rw [rail_detour (fun h' => h (.inl h')), dist_zero_right, dist_zero_left]

abbrev RouteThroughTheOrigin := p098_l53

theorem p102_l16 (x : E 2) (r : ℝ) :
    {y | rail x y < r} =
      ({y | spoke y x} ∩ Metric.ball x r) ∪ Metric.ball (0 : E 2) (r - ‖x‖) := by
  ext y
  simp only [mem_setOf_eq, mem_union, mem_inter_iff, Metric.mem_ball, dist_zero_right,
    rail_symm x y]
  by_cases h : spoke y x
  · rw [rail_direct h, and_iff_right h]
    refine ⟨Or.inl, fun hh => hh.elim id fun h' => ?_⟩
    have hd : dist y x ≤ ‖y‖ + ‖x‖ := by simpa using dist_triangle y (0 : E 2) x
    linarith
  · rw [rail_detour h]
    simp only [h, false_and, false_or, lt_sub_iff_add_lt]

abbrev RadialBallDecomposition := p102_l16

end Hunter.AnIntroductionToRealAnalysis.Chapter07
