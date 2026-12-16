import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Torus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real
variable {a b w : ℝ}
local notation "P" => ℝ × ℝ × ℝ
local notation "T" => exercise_9_12_map

def exercise_9_12_stationary (f : ℝ → ℝ → ℝ) (s t : ℝ) :=
  deriv (fun u => f u t) s = 0 ∧ deriv (f s) t = 0
noncomputable abbrev ZeroCoordinateGradient := @exercise_9_12_stationary

theorem exercise_9_12_first (ha : 0 < a) (hb : a < b) (s t : ℝ) :
    exercise_9_12_stationary (fun u v => (T a b u v).1) s t ↔ sin s = 0 ∧ sin t = 0 := by
  have h := (((Real.hasDerivAt_cos s).const_mul a).const_add b).mul_const (cos t)
  have k := (Real.hasDerivAt_cos t).const_mul (b+a*cos s)
  simp only [exercise_9_12_stationary, exercise_9_12_map, h.deriv, k.deriv, mul_eq_zero,
    ha.ne', (helper_radius ha hb s).ne', false_or, neg_eq_zero]
  constructor
  · rintro ⟨h',ht⟩
    exact ⟨h'.resolve_right (by
      rcases sin_eq_zero_iff_cos_eq.mp ht with H|H <;> simp [H]),ht⟩
  exact fun ⟨hs,ht⟩ => ⟨.inl hs, ht⟩
noncomputable abbrev FirstCriticalAngles := @exercise_9_12_first

theorem exercise_9_12_points (ha : 0 < a) (hb : a < b) :
    {p : P | ∃ s t, T a b s t = p ∧
      exercise_9_12_stationary (fun u v => (T a b u v).1) s t} =
      {(b+a,0,0), (-(b+a),0,0), (b-a,0,0), (-(b-a),0,0)} := by
  simp only [exercise_9_12_first ha hb]
  ext p
  constructor
  · rintro ⟨s,t,rfl,hs,ht⟩
    rcases sin_eq_zero_iff_cos_eq.mp hs with H|H <;>
      rcases sin_eq_zero_iff_cos_eq.mp ht with K|K <;>
      simp [exercise_9_12_map, H, K, hs, ht, sub_eq_add_neg]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl|rfl|rfl|h)
    · exact ⟨0,0,by simp [exercise_9_12_map]⟩
    · exact ⟨0,π,by simp [exercise_9_12_map]⟩
    · exact ⟨π,0,by simp [exercise_9_12_map, sub_eq_add_neg]⟩
    · change p = _ at h
      subst p
      exact ⟨π,π,by simp [exercise_9_12_map, sub_eq_add_neg]⟩
noncomputable abbrev FourTorusPoints := @exercise_9_12_points

theorem exercise_9_12_height (ha : 0 < a) (b s t : ℝ) :
    exercise_9_12_stationary (fun u v => (T a b u v).2.2) s t ↔
      sin s = 1 ∨ sin s = -1 := by
  simp [exercise_9_12_stationary, exercise_9_12_map,
    ((Real.hasDerivAt_sin s).const_mul a).deriv, ha.ne', cos_eq_zero_iff_sin_eq]
noncomputable abbrev HeightCriticalAngles := @exercise_9_12_height

theorem exercise_9_12_extrema (ha : 0 < a) (hb : a < b) (s t : ℝ) :
    (T a b s t).1 ∈ Icc (-(b+a)) (b+a) ∧ (T a b s t).2.2 ∈ Icc (-a) a := by
  have h := helper_radius ha hb s
  have k := mul_le_mul_of_nonneg_left (cos_le_one s) ha.le
  simp only [exercise_9_12_map, mem_Icc]
  exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) h.le],
    by nlinarith [mul_le_mul_of_nonneg_left (cos_le_one t) h.le]⟩,
    by nlinarith [neg_one_le_sin s], by nlinarith [sin_le_one s]⟩
noncomputable abbrev TorusExtremaBounds := @exercise_9_12_extrema

theorem exercise_9_12_saddle (ha : 0 < a) (hb : a < b) {s t : ℝ}
    (hs : cos s = -1) (ht : sin t = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ Ioo (0:ℝ) ε,
      ((T a b (s+u) t).1 - (T a b s t).1) *
      ((T a b s (t+u)).1 - (T a b s t).1) < 0 := by
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hε Real.pi_pos)
  have hc : cos u < 1 := lt_of_le_of_ne (cos_le_one u) (by
    rw [ne_eq, cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [(lt_min_iff.mp hu').2, Real.pi_pos])]
    exact hu.ne')
  have hsin := sin_eq_zero_iff_cos_eq.mpr (.inr hs)
  refine ⟨u, ⟨hu,(lt_min_iff.mp hu').1⟩, ?_⟩
  have h := mul_neg_of_pos_of_neg (mul_pos ha (sub_pos.mpr hc))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hc))
  rcases sin_eq_zero_iff_cos_eq.mp ht with e|e <;>
    simp only [exercise_9_12_map, cos_add, hsin, ht, hs, e] <;> linarith
noncomputable abbrev InnerEquatorSaddles := @exercise_9_12_saddle

theorem exercise_9_12_classify (ha : 0 < a) (hb : a < b) {s t : ℝ}
    (hs : cos s = 1) (ht : sin t = 0) :
    ((T a b s t).1 = b+a ∧ ∀ u v, (T a b u v).1 ≤ (T a b s t).1) ∨
    ((T a b s t).1 = -(b+a) ∧ ∀ u v, (T a b s t).1 ≤ (T a b u v).1) := by
  rcases sin_eq_zero_iff_cos_eq.mp ht with e|e
  · have H : (T a b s t).1 = b+a := by simp [exercise_9_12_map, hs, e]
    exact .inl ⟨H, fun u v => H ▸ (exercise_9_12_extrema ha hb u v).1.2⟩
  · have H : (T a b s t).1 = -(b+a) := by simp [exercise_9_12_map, hs, e]
    exact .inr ⟨H, fun u v => H ▸ (exercise_9_12_extrema ha hb u v).1.1⟩
noncomputable abbrev OuterEquatorExtrema := @exercise_9_12_classify

theorem exercise_9_12_circles (ha : 0 < a) (hb : a < b) {s t : ℝ}
    (h : exercise_9_12_stationary (fun u v => (T a b u v).2.2) s t) :
    ((T a b s t) = (b*cos t,b*sin t,a) ∧ ∀ u v, (T a b u v).2.2 ≤ a) ∨
    ((T a b s t) = (b*cos t,b*sin t,-a) ∧ ∀ u v, -a ≤ (T a b u v).2.2) := by
  have H := (exercise_9_12_height ha b s t).mp h
  have hc := cos_eq_zero_iff_sin_eq.mpr H
  rcases H with e|e
  · exact .inl ⟨by simp [exercise_9_12_map, hc,e], fun u v => (exercise_9_12_extrema ha hb u v).2.2⟩
  · exact .inr ⟨by simp [exercise_9_12_map, hc,e], fun u v => (exercise_9_12_extrema ha hb u v).2.1⟩
noncomputable abbrev HeightExtremalCircles := @exercise_9_12_circles

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
