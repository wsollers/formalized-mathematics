import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesSums

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open scoped Classical

theorem definition_4_1_distance {V : Type*} [NormedAddCommGroup V] (x y : V) :
    dist x y = ‖x-y‖ := dist_eq_norm x y
abbrev NormedDistanceIsNormOfDifference := @definition_4_1_distance

theorem definition_4_1_examples :
    (0 : ℝ) ∉ Ioi 0 ∧ definition_4_1 (Ioi (0 : ℝ)) (fun _ => (0 : ℝ)) 0 0 ∧
    ∃ f : ℝ → ℝ, definition_4_1 univ f 0 0 ∧ f 0 ≠ 0 := by
  have ha : definition_2_18b (Ioi (0 : ℝ)) 0 := by
    intro r hr
    exact ⟨r/2, half_pos hr, (half_pos hr).ne', by
      simpa [Real.dist_eq, abs_of_pos (half_pos hr)] using half_lt_self hr⟩
  refine ⟨lt_irrefl (0 : ℝ), helper_punctured_iff.mpr ⟨ha, tendsto_const_nhds⟩,
    fun x => if x = 0 then 1 else 0, ⟨?_,?_⟩, by simp⟩
  · intro r hr
    obtain ⟨x,_,hx,h⟩ := ha r hr
    exact ⟨x,mem_univ _,hx,h⟩
  intro ε he
  refine ⟨1,one_pos,fun x _ hx _ => ?_⟩
  simpa [dist_pos.mp hx] using he
abbrev LimitOutsideDomainAndUnequalAtPoint := @definition_4_1_examples

theorem theorem_4_2_failure {E : Set X} {p : X} {q : Y} {f : X → Y}
    (hp : definition_2_18b E p) (hn : ¬definition_4_1 E f p q) :
    ∃ u : ℕ → X, (∀ n, u n ∈ E ∧ u n ≠ p ∧ dist (u n) p < 1 / (n+1 : ℝ)) ∧
      definition_3_1 u p ∧ ¬definition_3_1 (f ∘ u) q := by
  rw [definition_4_1, and_iff_right hp] at hn
  push Not at hn
  obtain ⟨ε,hε,h⟩ := hn
  choose u hu using fun n : ℕ => h (1 / (n+1 : ℝ)) (by positivity)
  refine ⟨u, fun n => ⟨(hu n).1, dist_pos.mp (hu n).2.1, (hu n).2.2.1⟩,
    (helper_limit_iff _ _).mpr ?_, fun ht => ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hu n).2.2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,k⟩ := ht ε hε
  exact (hu n).2.2.2.not_gt (k n le_rfl)
abbrev ShrinkingRadiusWitnessToLimitFailure := @theorem_4_2_failure

omit [MetricSpace X] in
theorem definition_4_3_scalar (a : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (x : X) : (a • f) x = a • f x := rfl
abbrev ConstantScalarMultiplicationOfVectorFunction := @definition_4_3_scalar

theorem theorem_4_16_given_bounds [CompactSpace X] {f : X → ℝ} (hf : Continuous f)
    {M m : ℝ} (hM : IsLUB (range f) M) (hm : IsGLB (range f) m) :
    ∃ p q, f p = M ∧ f q = m := by
  haveI : Nonempty X := by
    by_contra hn
    have h : M - 1 ∈ upperBounds (range f) := by
      rintro _ ⟨x,rfl⟩
      exact (hn ⟨x⟩).elim
    linarith [hM.2 h]
  obtain ⟨p,q,hp,hq,_⟩ := theorem_4_16 hf
  exact ⟨p,q,hp.trans (hM.csSup_eq (range_nonempty f)), hq.trans (hm.csInf_eq (range_nonempty f))⟩
abbrev AttainmentFromGivenRealExtrema := @theorem_4_16_given_bounds

theorem remark_4_31_empty {E : Set ℝ} (c : E → ℝ) (x : ℝ) (h : ∀ i : E, x ≤ i) :
    remark_4_31 c (· < ·) x = 0 := by
  unfold remark_4_31
  simp [fun i : E => (h i).not_gt]
abbrev EmptyStrictJumpSumIsZero := @remark_4_31_empty

theorem remark_4_31_absolute {E : Set ℝ} {c : E → ℝ} (hp : ∀ i, 0 < c i)
    (hs : Summable c) (x : ℝ) {ι : Type*} (e : ι ≃ E) :
    Summable (fun i : E => |if (i : ℝ) < x then c i else 0|) ∧
    (∑' i : ι, if (e i : ℝ) < x then c (e i) else 0) = remark_4_31 c (· < ·) x :=
  ⟨(helper_selected_sum hp hs (fun i => (i : ℝ) < x)).abs,
    e.tsum_eq (fun i : E => if (i : ℝ) < x then c i else 0)⟩
abbrev AbsoluteJumpSumIndependentOfEnumeration := @remark_4_31_absolute

theorem exercise_4_11_cauchy_proof [CompleteSpace Y] {E : Set X} (hd : Dense E)
    {f : E → Y} (hf : UniformContinuous f) :
    ∃ g : X → Y, UniformContinuous g ∧ ∀ x : E, g x = f x := by
  have approx (x : X) : ∃ u : ℕ → E, Tendsto (fun n => (u n : X)) atTop (𝓝 x) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
    exact ⟨fun n => ⟨v n,hv n⟩,ht⟩
  choose u hu using approx
  choose g hg hk using fun x => exercise_4_11_extension hf x (u x) (hu x)
  refine ⟨g, Metric.uniformContinuous_iff.mpr ?_, fun x => ?_⟩
  · intro ε he
    obtain ⟨δ,hd',H⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos he)
    refine ⟨δ,hd',fun x y hxy => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply le_of_tendsto ((hg x).dist (hg y))
    filter_upwards [((hu x).dist (hu y)).eventually (gt_mem_nhds hxy)] with n hn
    exact (H (a := u x n) (b := u y n) hn).le
  exact tendsto_nhds_unique (hk x (fun _ => x) tendsto_const_nhds) tendsto_const_nhds
abbrev ConstructExtensionByLimitsOfCauchyImages := @exercise_4_11_cauchy_proof

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
