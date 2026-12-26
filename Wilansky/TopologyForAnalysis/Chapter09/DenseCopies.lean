import Wilansky.TopologyForAnalysis.Chapter09.Homeomorphic
import Wilansky.TopologyForAnalysis.Chapter09.AlmostOpen
import Wilansky.TopologyForAnalysis.Chapter09.Countable
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace Filter Chapter06 Chapter08

private abbrev Qpart := range ((↑) : ℚ → ℝ)
private abbrev Jpart := (Qpartᶜ : Set ℝ)
private abbrev SplitLine := (↥Qpart ⊕ ↥Jpart)
private def join : SplitLine → ℝ := Sum.elim Subtype.val Subtype.val

theorem problem_9_1_119 :
    letI := metrizableSpaceMetric SplitLine
    Function.Injective join ∧ Continuous join ∧ Chapter04.AlmostOpen join ∧
      ¬ IsEmbedding join ∧ ¬ CompleteSpace SplitLine := by
  have one : Function.Injective join := by
    rintro (x | x) (y | y) equation
    · exact congrArg Sum.inl (Subtype.ext equation)
    · exact (y.property ((show x.val = y.val from equation) ▸ x.property)).elim
    · exact (x.property ((show y.val = x.val from equation.symm) ▸ y.property)).elim
    · exact congrArg Sum.inr (Subtype.ext equation)
  have regular : Continuous join := continuous_subtype_val.sumElim continuous_subtype_val
  have almost : Chapter04.AlmostOpen join := by
    rintro (x | x) U near
    · have around := (show Dense Qpart from Rat.denseRange_cast).isDenseInducing_val.closure_image_mem_nhds
        (continuous_inl.continuousAt.preimage_mem_nhds near)
      exact mem_of_superset around (closure_mono fun _ ⟨y, member, eq⟩ => ⟨.inl y, member, eq⟩)
    · have around := (show Dense Jpart from dense_irrational).isDenseInducing_val.closure_image_mem_nhds
        (continuous_inr.continuousAt.preimage_mem_nhds near)
      exact mem_of_superset around (closure_mono fun _ ⟨y, member, eq⟩ => ⟨.inr y, member, eq⟩)
  have failure : ¬ IsEmbedding join := by
    intro embedding
    obtain ⟨U, opened, trace⟩ := embedding.isInducing.isOpen_iff.mp
      (show IsOpen (range (Sum.inl : Qpart → SplitLine)) from isOpenMap_inl.isOpen_range)
    have zero : (0:ℝ) ∈ U := by
      change (Sum.inl (⟨0, ⟨0, by simp⟩⟩ : Qpart) : SplitLine) ∈ join ⁻¹' U
      rw [trace]; exact mem_range_self _
    obtain ⟨x, inside, irrational⟩ := dense_iff_inter_open.mp (show Dense Jpart from dense_irrational)
      U opened ⟨0, zero⟩
    have wrong : (Sum.inr (⟨x, irrational⟩ : Jpart) : SplitLine) ∈ join ⁻¹' U := inside
    rw [trace] at wrong
    obtain ⟨_, impossible⟩ := wrong
    cases impossible
  refine ⟨one, regular, almost, failure, ?_⟩
  intro complete
  exact failure (@problem_9_1_118 SplitLine ℝ (UniformSpace.metricSpace SplitLine)
    complete _ _ join one regular almost)
abbrev IncompleteAlmostOpenInjectionFailsEmbedding := problem_9_1_119

private theorem denseCrowded {X : Type*} [TopologicalSpace X] [T1Space X] {D : Set X}
    (dense : Dense D) (crowded : ∀ x : X, ¬ IsOpen {x}) (x : D) : ¬ IsOpen {x} := by
  intro isolated
  obtain ⟨U, opened, trace⟩ := isOpen_induced_iff.mp isolated
  have inside : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U by rw [trace]; exact rfl
  obtain ⟨y, belongs, different⟩ := dense_iff_inter_open.mp
    (dense_compl_singleton_iff_not_open.mpr (crowded x.val)) U opened ⟨_, inside⟩
  obtain ⟨z, ⟨member, apart⟩, hit⟩ := dense_iff_inter_open.mp dense _
    (opened.inter isClosed_singleton.isOpen_compl) ⟨y, belongs, different⟩
  exact apart (congrArg Subtype.val (show (⟨z, hit⟩ : D) ∈ ({x} : Set D) by
    rw [← trace]; exact member))

private theorem rationalModel {X : Type*} [TopologicalSpace X] [Nonempty X]
    [SeparableSpace X] [T1Space X] [TopologicallyComplete X]
    (crowded : ∀ x : X, ¬ IsOpen {x}) :
    ∃ d : MetricSpace X, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› ∧ (letI := d.toPseudoMetricSpace; ∃ f : ℚ → X, HCompletion f) := by
  haveI := IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace (X := X)
  letI := completelyMetrizableMetric X
  obtain ⟨D, small, dense⟩ := exists_countable_dense X
  haveI := small.to_subtype
  haveI := dense.nonempty.to_subtype
  obtain ⟨change⟩ := problem_6_6_206_corrected (fun q : ℚ => not_isOpen_singleton q)
    (denseCrowded dense crowded)
  exact ⟨completelyMetrizableMetric X, rfl, Subtype.val ∘ change, complete_completelyMetrizableMetric X,
    IsEmbedding.subtypeVal.comp change.isEmbedding, (denseRange_subtype_val.mpr dense).comp
      change.surjective.denseRange continuous_subtype_val⟩

theorem problem_9_2_202_open :
    ∃ d : MetricSpace (↥interiorSegment), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧
      (letI := d.toPseudoMetricSpace; ∃ f : ℚ → interiorSegment, HCompletion f) := by
  haveI : TopologicallyComplete (↥interiorSegment) := problem_9_1_203 isOpen_Ioo
  haveI := (nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)).to_subtype
  apply rationalModel
  intro x opened
  exact not_isOpen_singleton x.val (by simpa using isOpen_Ioo.isOpenMap_subtype_val _ opened)
abbrev OpenIntervalHCompletesRationals := problem_9_2_202_open

theorem problem_9_2_202_half :
    ∃ d : MetricSpace (↥(Ico (0:ℝ) 1)), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧
      (letI := d.toPseudoMetricSpace; ∃ f : ℚ → Ico (0:ℝ) 1, HCompletion f) := by
  haveI : TopologicallyComplete (↥(Ico (0:ℝ) 1)) := problem_9_1_204
    (by rw [← Ici_inter_Iio]; exact isClosed_Ici.isGδ.inter isOpen_Iio.isGδ)
  haveI := (nonempty_Ico.mpr (zero_lt_one : (0:ℝ) < 1)).to_subtype
  apply rationalModel
  intro x opened
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened x rfl
  obtain ⟨y, above, below⟩ := exists_between
    (lt_min x.property.2 (lt_add_of_pos_right x.val positive))
  have other : (⟨y, x.property.1.trans above.le, (lt_min_iff.mp below).1⟩ : Ico (0:ℝ) 1) = x := by
    apply inside
    change dist y x.val < r
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr above)]
    linarith [(lt_min_iff.mp below).2]
  exact above.ne (congrArg Subtype.val other.symm)
abbrev HalfOpenIntervalHCompletesRationals := problem_9_2_202_half

theorem problem_9_2_202_irrational :
    ∃ d : MetricSpace (↥Jpart), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧
      (letI := d.toPseudoMetricSpace; ∃ f : ℚ → Jpart, HCompletion f) := by
  haveI := problem_9_1_205
  have dense : Dense Jpart := dense_irrational
  haveI := dense.nonempty.to_subtype
  exact rationalModel (denseCrowded dense (fun x => not_isOpen_singleton x))
abbrev IrrationalsHCompleteRationals := problem_9_2_202_irrational

private abbrev Ray := ↥(Ici (0:ℝ))
private abbrev Side := ↥(Ioi (0:ℝ))
private def quadrantMap : Side × Ray → Ray × Ray :=
  Prod.map (inclusion Ioi_subset_Ici_self) id

private def foldPlane : ℝ × Ray ≃ₜ Ray × Ray where
  toFun p := (⟨max p.1 0 + p.2.val,
    mem_Ici.mpr (add_nonneg (le_max_right _ _) (mem_Ici.mp p.2.property))⟩,
    ⟨max (-p.1) 0 + p.2.val,
      mem_Ici.mpr (add_nonneg (le_max_right _ _) (mem_Ici.mp p.2.property))⟩)
  invFun p := (p.1.val - p.2.val, ⟨min p.1.val p.2.val,
    mem_Ici.mpr (le_min (mem_Ici.mp p.1.property) (mem_Ici.mp p.2.property))⟩)
  left_inv p := by
    rcases le_total p.1 0 with negative | positive
    · apply Prod.ext
      · simp [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
      · apply Subtype.ext
        simp [negative, max_eq_right negative, max_eq_left (neg_nonneg.mpr negative),
          min_eq_left (show p.2.val ≤ -p.1 + p.2.val by linarith)]
    · apply Prod.ext
      · simp [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
      · apply Subtype.ext
        simp [positive, max_eq_left positive, max_eq_right (neg_nonpos.mpr positive),
          min_eq_right (show p.2.val ≤ p.1 + p.2.val by linarith)]
  right_inv p := by
    rcases le_total p.1.val p.2.val with first | second
    · apply Prod.ext <;> apply Subtype.ext <;>
        simp only [neg_sub, min_eq_left first, max_eq_right (sub_nonpos.mpr first),
          max_eq_left (sub_nonneg.mpr first), zero_add, sub_add_cancel]
    · apply Prod.ext <;> apply Subtype.ext <;>
        simp only [neg_sub, min_eq_right second, max_eq_left (sub_nonneg.mpr second),
          max_eq_right (sub_nonpos.mpr second), zero_add, sub_add_cancel]
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      fun_prop

theorem problem_9_2_103 : MetricCompletion quadrantMap ∧ ¬ CompleteSpace (Side × Ray) ∧
    Nonempty (Side × Ray ≃ₜ Ray × Ray) := by
  haveI : CompleteSpace Ray := isClosed_Ici.isComplete.completeSpace_coe
  have preserves : Isometry quadrantMap := fun _ _ => rfl
  have dense : DenseRange quadrantMap :=
    ((denseRange_inclusion_iff _).mpr (closure_Ioi (0:ℝ)).ge).prodMap denseRange_id
  refine ⟨⟨inferInstance, ⟨preserves.injective, preserves⟩, dense⟩, ?_,
    ⟨(Real.expOrderIso.toHomeomorph.symm.prodCongr (Homeomorph.refl Ray)).trans foldPlane⟩⟩
  intro complete
  let origin : Ray := ⟨0, mem_Ici.mpr le_rfl⟩
  obtain ⟨p, same⟩ := preserves.isClosedEmbedding.isClosed_range.closure_subset
    (dense (origin, origin))
  exact p.1.property.ne' (congrArg (fun q : Ray × Ray => q.1.val) same)
abbrev HalfOpenQuadrantHomeomorphicToCompletion := problem_9_2_103

end Wilansky.TopologyForAnalysis.Chapter09
