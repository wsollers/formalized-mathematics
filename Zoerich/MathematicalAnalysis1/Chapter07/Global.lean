import Zoerich.MathematicalAnalysis1.Chapter07.Local
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace Zoerich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Metric
variable {m n : ℕ} {E : Set (Point m)} {f : Point m → Point n}
  {g : Point m → ℝ} {r : ℝ}

-- 443:33-37 definition UniformVectorContinuity | One source tolerance works for all pairs in the domain.
theorem definition_7_2_8 : UniformContinuousOn f E ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff

-- 443:38-39 claim UniformScalarReduction | In dimension one both distances reduce to absolute differences.
theorem p443_l38 (E : Set (Point 1)) (f : Point 1 → Point 1) : UniformContinuousOn f E ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, ∀ y ∈ E, |x 0-y 0| < δ → |f x 0-f y 0| < ε := by
  simp only [definition_7_2_8,p430_l62.2]

-- 443:40-46 definition PairwisePaths | The pairwise formulation also holds for the empty set.
def definition_7_2_9 {X : Type*} [TopologicalSpace X] (S : Set X) :=
  ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y

-- 443:40-46 claim PathConnectedBridge | Mathlib path connectedness requires nonemptiness in addition to the pairwise condition.
theorem p443_l40 {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsPathConnected S ↔ S.Nonempty ∧ definition_7_2_9 S := isPathConnected_iff

-- 443:41-43 claim UnitIntervalPaths | The path test is equivalent to a real parametrization on the unit segment with its entire support in the set.
theorem p443_l41 {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X} :
    JoinedIn S x y ↔ ∃ u : ℝ → X, ContinuousOn u (Icc 0 1) ∧ u 0 = x ∧ u 1 = y ∧
      MapsTo u (Icc 0 1) S := by
  constructor
  · rintro ⟨γ,h⟩
    refine ⟨γ.extend,γ.continuous_extend.continuousOn,γ.extend_zero,γ.extend_one,fun t ht => ?_⟩
    rw [γ.extend_apply ht]
    exact h _
  rintro ⟨u,h,a,b,s⟩
  exact JoinedIn.ofLine h a b s.image_subset

-- 443:47-47 definition EuclideanDomain | A domain is open and pairwise path connected; no simple-connectivity requirement.
def definition_7_2_10 (E : Set (Point m)) := IsOpen E ∧ definition_7_2_9 E

-- 444:5-91 construction StraightBallPath | Linear interpolation has the stated coordinate formula and the weighted-distance bound, also at the two endpoints.
theorem p444_l05 (a x y : Point m) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∀ i, (t • y + (1-t) • x) i = t * y i + (1-t) * x i) ∧
    dist (t • y + (1-t) • x) a ≤ t * dist y a + (1-t) * dist x a := by
  refine ⟨fun _ => rfl,?_⟩
  simp only [dist_eq_norm]
  rw [show t • y + (1-t) • x - a = t • (y-a) + (1-t) • (x-a) by module]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul_of_nonneg ht.1,norm_smul_of_nonneg (sub_nonneg.mpr ht.2)])

-- 444:4-91 example BallIsDomain | The straight path stays in the open ball.
theorem example_7_2_10 (a : Point m) (_ : 0 < r) : definition_7_2_10 (ball a r) := by
  refine ⟨isOpen_ball,fun x hx y hy => p443_l41.mpr
    ⟨fun t => t • y + (1-t) • x,by fun_prop,by simp,by simp,?_⟩⟩
  intro t ht
  apply mem_ball.mpr
  refine (p444_l05 a x y ht).2.trans_lt ?_
  have H := mem_ball.mp hx
  have J := mem_ball.mp hy
  rcases ht.1.eq_or_lt with e|p
  · simp [← e,H]
  have h := mul_lt_mul_of_pos_left J p
  have j := mul_le_mul_of_nonneg_left H.le (sub_nonneg.mpr ht.2)
  linarith

def circlePoint (r t : ℝ) : Point 2 := WithLp.toLp 2 ![r * Real.cos t,r * Real.sin t]

lemma sphereEquation (hr : 0 ≤ r) (x : Point m) :
    x ∈ sphere (0 : Point m) r ↔ ∑ i, (x i)^2 = r^2 := by
  rw [mem_sphere,dist_zero_right,← EuclideanSpace.real_norm_sq_eq]
  exact ⟨fun e => by rw [e],fun e => by nlinarith [norm_nonneg x]⟩

-- 444:92-94 construction PolarCircle | The continuous sine-cosine parametrization covers exactly the positive-radius circle.
theorem p444_l92 (hr : 0 < r) : Continuous (circlePoint r) ∧
    range (circlePoint r) = sphere (0 : Point 2) r := by
  constructor
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun t => ![r * Real.cos t,r * Real.sin t]) ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  ext x
  rw [sphereEquation hr.le,Fin.sum_univ_two]
  constructor
  · rintro ⟨t,rfl⟩
    change (r * Real.cos t)^2 + (r * Real.sin t)^2 = r^2
    linear_combination r^2 * Real.sin_sq_add_cos_sq t
  intro h
  let z : ℂ := ⟨x 0,x 1⟩
  have n : ‖z‖ = r := by
    rw [Complex.norm_def,show Complex.normSq z = r^2 by simpa [Complex.normSq_apply,z,pow_two] using h,
      Real.sqrt_sq hr.le]
  refine ⟨z.arg,?_⟩
  ext i
  fin_cases i
  · change r * Real.cos z.arg = x 0
    simpa only [n] using Complex.norm_mul_cos_arg z
  · change r * Real.sin z.arg = x 1
    simpa only [n] using Complex.norm_mul_sin_arg z

-- 444:92-96 example CircleNotDomain | The circle has connecting paths along itself, but it is not open in the plane.
theorem example_7_2_11 (hr : 0 < r) :
    definition_7_2_9 (sphere (0 : Point 2) r) ∧ ¬ IsOpen (sphere (0 : Point 2) r) ∧
    ¬ definition_7_2_10 (sphere (0 : Point 2) r) := by
  obtain ⟨c,e⟩ := p444_l92 hr
  have h := isPathConnected_range c
  rw [e,p443_l40] at h
  have k : ¬ IsOpen (sphere (0 : Point 2) r) := fun o =>
    h.1.ne_empty (o.interior_eq.symm.trans (interior_sphere _ hr.ne'))
  exact ⟨h.2,k,fun d => k d.1⟩

-- 444:99-100 property EuclideanCompactUniformity | A continuous vector map is uniformly continuous on its compact domain.
theorem global_7_2_a (h : IsCompact E) (c : ContinuousOn f E) : UniformContinuousOn f E :=
  h.uniformContinuousOn_of_continuous c

-- 444:101-102 property CompactImageBound | The full continuous image of a compact domain is bounded.
theorem global_7_2_b (h : IsCompact E) (c : ContinuousOn f E) :
    Bornology.IsBounded (f '' E) := (h.image_of_continuousOn c).isBounded

-- 444:103-104 counterexample EmptyDomainExtrema | A constant on the empty compact set has no attaining point.
theorem global_7_2_c_obstruction :
    IsCompact (∅ : Set (Point 1)) ∧ ContinuousOn (fun _ : Point 1 => (0 : ℝ)) ∅ ∧
      ¬∃ x ∈ (∅ : Set (Point 1)), IsMinOn (fun _ => (0 : ℝ)) ∅ x :=
  ⟨isCompact_empty,continuousOn_const,by simp⟩

-- 444:103-104 correction CompactScalarExtrema | On a nonempty compact set the scalar function attains both extrema.
theorem global_7_2_c_corrected (h : IsCompact E) (ne : E.Nonempty) (c : ContinuousOn g E) :
    (∃ x ∈ E, IsMinOn g E x) ∧ (∃ x ∈ E, IsMaxOn g E x) :=
  ⟨h.exists_isMinOn ne c,h.exists_isMaxOn ne c⟩

-- 444:105-445:8 property IntermediateValueAlongPath | Compose with a connecting path and take an intermediate parameter; either order of the endpoint values is allowed.
theorem global_7_2_d (h : definition_7_2_9 E) (c : ContinuousOn g E)
    {x y : Point m} (hx : x ∈ E) (hy : y ∈ E) : uIcc (g x) (g y) ⊆ g '' E := by
  obtain ⟨u,t,a,b,s⟩ := p443_l41.mp (h x hx y hy)
  have H : ContinuousOn (g ∘ u) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact c.comp t s
  have v := intermediate_value_uIcc H
  rw [uIcc_of_le zero_le_one,Function.comp_apply,Function.comp_apply,a,b] at v
  rintro z hz
  obtain ⟨w,hw,e⟩ := v hz
  exact ⟨u w,s hw,e⟩

abbrev UniformVectorContinuity := @definition_7_2_8
abbrev UniformScalarReduction := @p443_l38
abbrev PairwisePaths := @definition_7_2_9
abbrev PathConnectedBridge := @p443_l40
abbrev UnitIntervalPaths := @p443_l41
abbrev EuclideanDomain := @definition_7_2_10
abbrev StraightBallPath := @p444_l05
abbrev BallIsDomain := @example_7_2_10
abbrev PolarCircle := @p444_l92
abbrev CircleNotDomain := @example_7_2_11
abbrev EuclideanCompactUniformity := @global_7_2_a
abbrev CompactImageBound := @global_7_2_b
abbrev EmptyDomainExtrema := @global_7_2_c_obstruction
abbrev CompactScalarExtrema := @global_7_2_c_corrected
abbrev IntermediateValueAlongPath := @global_7_2_d

end
end Zoerich.MathematicalAnalysis1.Chapter07
