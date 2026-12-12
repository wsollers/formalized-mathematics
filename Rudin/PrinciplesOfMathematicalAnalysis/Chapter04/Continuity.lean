import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.Limits
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

variable {k : ℕ}

theorem theorem_4_10 (f : X → EuclideanSpace ℝ (Fin k)) :
    Continuous f ↔ ∀ i, Continuous (fun x => f x i) := by
  constructor
  · intro h i
    exact (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp h
  intro h
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi h)
abbrev ContinuousVectorComponents := @theorem_4_10

theorem theorem_4_10_operations {f g : X → EuclideanSpace ℝ (Fin k)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (f + g) ∧ Continuous (definition_4_3_dot f g) :=
  ⟨hf.add hg, hf.inner hg⟩
abbrev ContinuousVectorSumAndScalarProduct := @theorem_4_10_operations

theorem example_4_11 (i : Fin k) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) => x i) ∧
    ∀ x y : EuclideanSpace ℝ (Fin k), dist (x i) (y i) ≤ dist x y :=
  ⟨(theorem_4_10 id).mp continuous_id i, fun x y => PiLp.dist_apply_le x y i⟩
abbrev ContinuousCoordinateProjections := @example_4_11

theorem example_4_11_monomial (a : ℂ) (e : Fin k → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) => a * ∏ i, (x i : ℂ) ^ e i) := by
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (Complex.continuous_ofReal.comp (example_4_11 i).1).pow _)
abbrev ContinuousScaledCoordinateMonomial := @example_4_11_monomial

theorem example_4_11_polynomial {ι : Type*} (s : Finset ι) (a : ι → ℂ) (e : ι → Fin k → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) => ∑ j ∈ s, a j * ∏ i, (x i : ℂ) ^ e j i) :=
  continuous_finsetSum _ fun j _ => example_4_11_monomial (a j) (e j)
abbrev ContinuousComplexCoordinatePolynomial := @example_4_11_polynomial

theorem example_4_11_rational {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (f / g) {x | g x ≠ 0} :=
  hf.continuousOn.div hg.continuousOn (fun _ hx => hx)
abbrev RationalContinuityAwayFromPoles := @example_4_11_rational

theorem example_4_11_norm {V : Type*} [NormedAddCommGroup V] {f : X → V}
    (hf : Continuous f) : (∀ x y : V, |‖x‖ - ‖y‖| ≤ ‖x - y‖) ∧
    Continuous (fun x : V => ‖x‖) ∧ Continuous (fun x => ‖f x‖) :=
  ⟨abs_norm_sub_norm_le, continuous_norm, hf.norm⟩
abbrev ReverseTriangleAndNormContinuity := @example_4_11_norm

theorem remark_4_12 (E : Set X) (f : X → Y) :
    ContinuousOn f E ↔ Continuous (E.restrict f) := continuousOn_iff_continuous_restrict
abbrev ContinuousRestrictionCriterion := @remark_4_12

omit [MetricSpace X] in
def definition_4_13 {V : Type*} [NormedAddCommGroup V] (f : X → V) : Prop :=
  ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
abbrev BoundedVectorFunction := @definition_4_13

theorem theorem_4_14 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    IsCompact (range f) := isCompact_range hf
abbrev CompactContinuousImage := @theorem_4_14

omit [MetricSpace X] [MetricSpace Y] in
theorem image_preimage (f : X → Y) (s : Set X) (t : Set Y) :
    f '' (f ⁻¹' t) ⊆ t ∧ s ⊆ f ⁻¹' (f '' s) :=
  ⟨image_preimage_subset _ _, subset_preimage_image _ _⟩
abbrev ImagePreimageInclusions := @image_preimage

theorem theorem_4_14_strict :
    ∃ (f : ℕ → ℕ) (s t : Set ℕ), f '' (f ⁻¹' t) ⊂ t ∧ s ⊂ f ⁻¹' (f '' s) := by
  refine ⟨fun _ => 0, {0}, {1}, ⟨image_preimage_subset _ _, ?_⟩,
    ⟨subset_preimage_image _ _, ?_⟩⟩
  · intro h
    obtain ⟨x, _, hx⟩ := h (show 1 ∈ ({1} : Set ℕ) from rfl)
    exact Nat.zero_ne_one hx
  · intro h
    exact Nat.one_ne_zero (h (show 1 ∈ (fun _ : ℕ => (0 : ℕ)) ⁻¹'
      ((fun _ : ℕ => (0 : ℕ)) '' {0}) from ⟨0, rfl, rfl⟩))
abbrev StrictImagePreimageExamples := @theorem_4_14_strict

theorem theorem_4_15 [CompactSpace X] {V : Type*} [NormedAddCommGroup V]
    {f : X → V} (hf : Continuous f) :
    IsClosed (range f) ∧ Bornology.IsBounded (range f) ∧ definition_4_13 f := by
  have h := theorem_4_14 hf
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp h.isBounded
  exact ⟨h.isClosed, h.isBounded, M, fun x => hM _ (mem_range_self x)⟩
abbrev CompactVectorImageClosedBounded := @theorem_4_15

theorem theorem_4_16 [CompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ p q, f p = sSup (range f) ∧ f q = sInf (range f) ∧ ∀ x, f q ≤ f x ∧ f x ≤ f p := by
  have h := theorem_4_14 hf
  obtain ⟨p, hp⟩ := h.sSup_mem (range_nonempty f)
  obtain ⟨q, hq⟩ := h.sInf_mem (range_nonempty f)
  refine ⟨p, q, hp, hq, fun x => ?_⟩
  rw [hp, hq]
  exact ⟨csInf_le h.bddBelow (mem_range_self x), le_csSup h.bddAbove (mem_range_self x)⟩
abbrev CompactExtrema := @theorem_4_16

theorem theorem_4_17 [CompactSpace X] (f : X ≃ Y) (hf : Continuous f) :
    Continuous f.symm ∧ IsOpenMap f := by
  have hc : IsClosedMap f := fun _ hs => (hs.isCompact.image hf).isClosed
  let e := f.toHomeomorphOfContinuousClosed hf hc
  exact ⟨e.symm.continuous, e.isOpenMap⟩
abbrev ContinuousCompactInverse := @theorem_4_17

def definition_4_18 (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → dist (f x) (f y) < ε
abbrev UniformMetricContinuity := @definition_4_18

theorem helper_uniform_iff (f : X → Y) :
    definition_4_18 f ↔ UniformContinuous f := Metric.uniformContinuous_iff.symm
abbrev UniformMetricCriterion := @helper_uniform_iff

theorem definition_4_18_continuous {f : X → Y} (h : definition_4_18 f) :
    Continuous f := ((helper_uniform_iff f).mp h).continuous
abbrev UniformContinuityImpliesContinuity := @definition_4_18_continuous

theorem theorem_4_19 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    definition_4_18 f :=
  (helper_uniform_iff f).mpr (CompactSpace.uniformContinuous_of_continuous hf)
abbrev CompactUniformContinuity := @theorem_4_19

theorem theorem_4_19_min {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) : 0 < s.inf' hs r :=
  (Finset.lt_inf'_iff hs).mpr hr
abbrev PositiveFiniteRadiusMinimum := @theorem_4_19_min

theorem theorem_4_19_half {x y z : X} {r : ℝ}
    (h : dist x y < r / 2) (k : dist y z < r / 2) : dist x z < r := by
  linarith [dist_triangle x y z]
abbrev HalfRadiusTriangleEstimate := @theorem_4_19_half

theorem theorem_4_19_infinite : (∀ x ∈ Ioi (0 : ℝ), 0 < x) ∧ sInf (Ioi (0 : ℝ)) = 0 :=
  ⟨fun _ h => h, csInf_Ioi⟩
abbrev PositiveRadiiWithZeroInfimum := @theorem_4_19_infinite

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
