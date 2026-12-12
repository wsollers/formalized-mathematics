import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesClosure

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

omit [MetricSpace X] [MetricSpace Y] in
theorem exercise_4_7_restriction (E : Set X) (f : X → Y) (x : E) :
    E.restrict f x = f x := rfl
abbrev RestrictionToSubset := @exercise_4_7_restriction

noncomputable def exercise_4_7 (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ (4 + 2*n))
noncomputable abbrev RationalPlaneExample := @exercise_4_7

theorem exercise_4_7_values (x y : ℝ) :
    exercise_4_7 0 (x,y) = x*y^2 / (x^2 + y^4) ∧
    exercise_4_7 1 (x,y) = x*y^2 / (x^2 + y^6) ∧
    exercise_4_7 0 (0,0) = 0 ∧ exercise_4_7 1 (0,0) = 0 := by
  norm_num [exercise_4_7]
abbrev TwoPlaneFormulasIncludingOrigin := @exercise_4_7_values

theorem exercise_4_7_bounded (x y : ℝ) : |exercise_4_7 0 (x,y)| ≤ 1/2 := by
  rw [(exercise_4_7_values x y).1]
  by_cases hx : x = 0
  · simp [hx]
  rw [abs_div, abs_of_pos (by positivity : 0 < x^2+y^4), div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y^2), sq_nonneg (x+y^2)]
abbrev FirstPlaneExampleBounded := @exercise_4_7_bounded

theorem exercise_4_7_discontinuous : ¬ContinuousAt (exercise_4_7 0) (0,0) := by
  intro h
  have ht : Tendsto (fun t : ℝ => (t^2,t)) (𝓝[≠] 0) (𝓝 (0,0)) := by
    simpa using! (show Continuous (fun t : ℝ => (t^2,t)) by fun_prop).continuousWithinAt
      (s := {0}ᶜ) (x := 0) |>.tendsto
  have he : Tendsto (fun t : ℝ => exercise_4_7 0 (t^2,t)) (𝓝[≠] 0) (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [(exercise_4_7_values _ _).1, eq_div_iff (by positivity)]
    ring
  have H := tendsto_nhds_unique he (h.tendsto.comp ht)
  norm_num [exercise_4_7] at H
abbrev ParabolicApproachDisprovesContinuity := @exercise_4_7_discontinuous

theorem exercise_4_7_unbounded (U : Set (ℝ × ℝ)) (hu : U ∈ 𝓝 (0,0)) (M : ℝ) :
    ∃ p ∈ U, M < exercise_4_7 1 p := by
  have ht : Tendsto (fun t : ℝ => (t^3,t)) (𝓝[>] 0) (𝓝 (0,0)) := by
    simpa using! (show Continuous (fun t : ℝ => (t^3,t)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hn : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun t h => show (0 : ℝ) < 2*t from mul_pos two_pos (show 0 < t from h)⟩
    simpa using! (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have H := (tendsto_inv_nhdsGT_zero.comp hn).eventually (eventually_gt_atTop M)
  obtain ⟨t, htU, hm, hp⟩ := ((ht.eventually (eventually_mem_set.mpr hu)).and
    (H.and eventually_mem_nhdsWithin)).exists
  have hpos : 0 < t := hp
  refine ⟨_, htU, ?_⟩
  rw [(exercise_4_7_values _ _).2.1]
  apply lt_of_lt_of_eq hm
  change (2*t)⁻¹ = _
  field_simp
  ring
abbrev CubicApproachUnboundedInEveryNeighborhood := @exercise_4_7_unbounded

theorem helper_origin_line (n : ℕ) (a b : ℝ) :
    Continuous (fun t : ℝ => exercise_4_7 n (a*t,b*t)) := by
  by_cases ha : a = 0
  · simp [exercise_4_7, ha, continuous_const]
  have he : (fun t : ℝ => exercise_4_7 n (a*t,b*t)) =
      fun t => a*b^2*t / (a^2 + b^2 * (b*t)^(2+2*n)) := by
    funext t
    by_cases ht : t = 0
    · simp [ht, exercise_4_7]
    change a*t*(b*t)^2 / ((a*t)^2 + (b*t)^(4+2*n)) = _
    rw [show 4+2*n = 2+(2+2*n) by omega, pow_add (b*t) 2, ← mul_div_mul_right
      (a*b^2*t) (a^2+b^2*(b*t)^(2+2*n)) (pow_ne_zero 2 ht)]
    congr 1 <;> ring
  rw [he]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  rw [pow_add, pow_mul]
  positivity
abbrev CancellationOnLinesThroughOrigin := @helper_origin_line

theorem exercise_4_7_lines (n : ℕ) (u v a b : ℝ) :
    Continuous (fun t : ℝ => exercise_4_7 n (u+a*t,v+b*t)) := by
  by_cases h : ∃ t, u+a*t = 0 ∧ v+b*t = 0
  · obtain ⟨t, hu, hv⟩ := h
    have he : (fun s : ℝ => exercise_4_7 n (u+a*s,v+b*s)) =
        (fun r => exercise_4_7 n (a*r,b*r)) ∘ (fun s => s-t) := by
      funext s
      simp only [Function.comp_apply, mul_sub]
      rw [show u+a*s = a*s-a*t by linarith, show v+b*s = b*s-b*t by linarith]
    rw [he]
    exact (helper_origin_line n a b).comp (continuous_id.sub continuous_const)
  unfold exercise_4_7
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t
  dsimp
  rw [show 4+2*n = 2*(2+n) by omega, pow_mul]
  by_cases hu : u+a*t = 0
  · have hv : v+b*t ≠ 0 := fun e => h ⟨t,hu,e⟩
    positivity
  positivity
abbrev BothRestrictionsContinuousOnEveryAffineLine := @exercise_4_7_lines

theorem exercise_4_8 {E : Set ℝ} (hb : Bornology.IsBounded E) {f : E → ℝ}
    (hf : UniformContinuous f) : definition_4_13 f := helper_uniform_bounded hb hf
abbrev UniformBoundOnBoundedDomain := @exercise_4_8

theorem exercise_4_8_failure : UniformContinuous (id : ℝ → ℝ) ∧ ¬definition_4_13 (id : ℝ → ℝ) := by
  refine ⟨uniformContinuous_id, ?_⟩
  rintro ⟨M,hM⟩
  have h := hM (M+1)
  simp only [id_eq, Real.norm_eq_abs] at h
  linarith [le_abs_self (M+1)]
abbrev UnboundedUniformIdentity := @exercise_4_8_failure

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
