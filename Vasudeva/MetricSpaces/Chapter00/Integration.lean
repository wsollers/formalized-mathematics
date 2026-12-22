import Vasudeva.MetricSpaces.Chapter00.Limits
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Filter Set Topology MeasureTheory
open scoped Interval

variable {a b c : ℝ} {f : ℝ → ℝ}

theorem p018_l04 (f : ℝ → ℝ) (point : c ∈ Icc a b) (derivative : ℝ) :
    HasDerivWithinAt f derivative (Icc a b) c ↔
      Tendsto (fun x => (f x - f c) / (x - c)) (𝓝[Icc a b \ {c}] c) (𝓝 derivative) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [funext (slope_def_field f c)]
abbrev IntervalDifferenceQuotient := @p018_l04

def segmentBox (order : a < b) : BoxIntegral.Box Unit :=
  ⟨fun _ => a, fun _ => b, fun _ => order⟩

def p018_l11 (f : ℝ → ℝ) (a b value : ℝ) : Prop :=
  (a = b ∧ value = 0) ∨ ∃ order : a < b,
    BoxIntegral.HasIntegral (segmentBox order) BoxIntegral.IntegrationParams.Riemann
      (fun x => f (x ())) (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul value
abbrev TaggedIntegral := p018_l11

theorem p018_l16 (f : ℝ → ℝ) (order : a < b) (value : ℝ) :
    TaggedIntegral f a b value ↔
      Tendsto (fun π : BoxIntegral.TaggedPrepartition (segmentBox order) =>
        ∑ J ∈ π.boxes, f (π.tag J ()) * (J.upper () - J.lower ()))
        (BoxIntegral.IntegrationParams.Riemann.toFilteriUnion (segmentBox order) ⊤)
        (𝓝 value) := by
  have formula (π : BoxIntegral.TaggedPrepartition (segmentBox order)) :
      BoxIntegral.integralSum (fun x : Unit → ℝ => f (x ()))
        (volume : Measure (Unit → ℝ)).toBoxAdditive.toSMul π =
        ∑ J ∈ π.boxes, f (π.tag J ()) * (J.upper () - J.lower ()) := by
    unfold BoxIntegral.integralSum
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [BoxIntegral.BoxAdditiveMap.toSMul_apply, BoxIntegral.Box.volume_apply,
      Fintype.prod_unique, smul_eq_mul, mul_comm]
  simp_rw [← formula]
  constructor
  · rintro (⟨equal, _⟩ | ⟨_, integral⟩)
    · exact (order.ne equal).elim
    · exact integral
  · exact fun tends => Or.inr ⟨order, tends⟩
abbrev TaggedSumBridge := @p018_l16

-- Lebesgue's criterion, with the ordinary integral witness kept explicitly.
structure RiemannData (f : ℝ → ℝ) (a b : ℝ) : Prop where
  integrable : IntervalIntegrable f volume a b
  bounded : ∃ M : ℝ, ∀ x ∈ Icc a b, ‖f x‖ ≤ M
  regular : ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x

private theorem taggedOfRegularData (order : a ≤ b) (data : RiemannData f a b) :
    TaggedIntegral f a b (∫ x in a..b, f x) := by
  rcases order.eq_or_lt with rfl | strict
  · exact Or.inl ⟨rfl, by simp⟩
  right
  refine ⟨strict, ?_⟩
  let box := segmentBox strict
  let coord := MeasurableEquiv.piUnique (fun _ : Unit => ℝ)
  have preserves : MeasurePreserving coord volume volume :=
    volume_preserving_piUnique (fun _ : Unit => ℝ)
  have closedBox : BoxIntegral.Box.Icc box = coord ⁻¹' Icc a b := by
    ext point
    change ((∀ i, a ≤ point i) ∧ (∀ i, point i ≤ b)) ↔ a ≤ point () ∧ point () ≤ b
    exact ⟨fun bounds => ⟨bounds.1 (), bounds.2 ()⟩,
      fun bounds => ⟨fun () => bounds.1, fun () => bounds.2⟩⟩
  have halfBox : (box : Set (Unit → ℝ)) = coord ⁻¹' Ioc a b := by
    ext point
    change (∀ i, point i ∈ Ioc a b) ↔ point () ∈ Ioc a b
    exact ⟨fun inside => inside (), fun inside => fun () => inside⟩
  have interval : IntegrableOn (f ∘ coord) box volume := by
    rw [halfBox]
    exact (preserves.integrableOn_comp_preimage coord.measurableEmbedding).mpr data.integrable.1
  have regular : ∀ᵐ x ∂volume.restrict (BoxIntegral.Box.Icc box),
      ContinuousWithinAt (f ∘ coord) (BoxIntegral.Box.Icc box) x := by
    rw [closedBox]
    have transfer := preserves.restrict_preimage_emb coord.measurableEmbedding (Icc a b)
    filter_upwards [transfer.quasiMeasurePreserving.tendsto_ae.eventually data.regular]
      with x continuous
    have projection : Continuous coord := continuous_apply ()
    exact continuous.comp projection.continuousWithinAt (fun _ member => member)
  obtain ⟨M, bound⟩ := data.bounded
  have tagged := BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
    (I := box) (f := f ∘ coord)
    BoxIntegral.IntegrationParams.Riemann
    ⟨M, fun x member => bound (coord x) (show x ∈ coord ⁻¹' Icc a b by rwa [← closedBox])⟩
    volume regular
  have agrees := (interval.hasBoxIntegral ⊥ rfl).unique (tagged.hasIntegral.mono bot_le)
  rw [intervalIntegral.integral_of_le strict.le,
    ← preserves.setIntegral_preimage_emb coord.measurableEmbedding f (Ioc a b),
    ← halfBox]
  have result := tagged.hasIntegral
  rw [← agrees] at result
  exact result

theorem p018_l23 (order : a ≤ b) (continuous : ContinuousOn f (Icc a b)) :
    TaggedIntegral f a b (∫ x in a..b, f x) := by
  apply taggedOfRegularData order
  obtain ⟨high, _, upper⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order) continuous.norm
  exact ⟨continuous.intervalIntegrable_of_Icc order, ⟨‖f high‖, fun _ member => upper member⟩,
    (ae_restrict_mem measurableSet_Icc).mono fun x member => continuous x member⟩
abbrev ContinuousIntegrability := @p018_l23

theorem p018_l24 (order : a ≤ b) (monotone : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    TaggedIntegral f a b (∫ x in a..b, f x) := by
  apply taggedOfRegularData order
  have countable : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Countable :=
    monotone.elim (fun h => h.countable_not_continuousWithinAt)
      (fun h => h.countable_not_continuousWithinAt)
  constructor
  · rw [← uIcc_of_le order] at monotone
    exact monotone.elim (fun h => h.intervalIntegrable) (fun h => h.intervalIntegrable)
  · refine ⟨max |f a| |f b|, ?_⟩
    intro x member
    rw [Real.norm_eq_abs, abs_le]
    have first := left_mem_Icc.mpr order
    have last := right_mem_Icc.mpr order
    rcases monotone with increasing | decreasing
    · exact ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans
        (increasing first member member.1),
        (increasing member last member.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    · exact ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_right _ _))).trans
        (decreasing member last member.2),
        (decreasing first member member.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    have away : ∀ᵐ x : ℝ, x ∉ {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} :=
      compl_mem_ae_iff.mpr (countable.measure_zero volume)
    exact away.mono fun x good member => Classical.byContradiction fun bad => good ⟨member, bad⟩
abbrev MonotoneIntegrability := @p018_l24

theorem proposition_0_8_2 {φ velocity : ℝ → ℝ} (order : a ≤ b)
    (differentiable : ∀ x ∈ Icc a b, HasDerivWithinAt φ (velocity x) (Icc a b) x)
    (smooth : ContinuousOn velocity (Icc a b)) (continuous : ContinuousOn f (φ '' Icc a b)) :
    (∫ t in φ a..φ b, f t) = ∫ x in a..b, f (φ x) * velocity x := by
  have curve : ContinuousOn φ (Icc a b) := fun x member =>
    (differentiable x member).continuousWithinAt
  symm
  apply intervalIntegral.integral_comp_mul_deriv'' (f := φ) (g := f) (f' := velocity)
  · rwa [uIcc_of_le order]
  · rw [min_eq_left order, max_eq_right order]
    intro x interior
    exact ((differentiable x (Ioo_subset_Icc_self interior)).hasDerivAt
      (Icc_mem_nhds interior.1 interior.2)).hasDerivWithinAt
  · rwa [uIcc_of_le order]
  · rwa [uIcc_of_le order]
abbrev OrientedSubstitution := @proposition_0_8_2

end Vasudeva.MetricSpaces.Chapter00
