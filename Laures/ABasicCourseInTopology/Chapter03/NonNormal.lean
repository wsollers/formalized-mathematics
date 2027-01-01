import Laures.ABasicCourseInTopology.Chapter03.Regularity
import Mathlib.Topology.Separation.NotNormal
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology TopologicalSpace Cardinal

-- At height zero each profile vanishes precisely at its own label.
private def profile (x t : ℝ) : ℝ × (ℝ → ℝ) :=
  (t,fun r => |x-r| / (|x-r| + |t|))
private def sheet := range (fun p : ℝ × ℝ => profile p.1 p.2)
private def point (x t : ℝ) : sheet := ⟨profile x t,(x,t),rfl⟩
private def base : Set sheet := {p | p.val.1 = 0}
private def label (x : ℝ) : base := ⟨point x 0,rfl⟩

private theorem vertical (x : ℝ) : Continuous (point x) := by
  apply Continuous.subtype_mk
  refine continuous_id.prodMk (continuous_pi fun r => ?_)
  by_cases h : x = r
  · simp [h]
    exact continuous_const
  · exact continuous_const.div (continuous_const.add continuous_id.abs)
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h)) (abs_nonneg t)))

private theorem sheetSeparable : SeparableSpace sheet := by
  let j : ℝ × ↥({0}ᶜ : Set ℝ) → sheet := fun p => point p.1 p.2.val
  have hc : Continuous j := by
    apply Continuous.subtype_mk
    refine continuous_snd.subtype_val.prodMk (continuous_pi fun r => ?_)
    exact (continuous_fst.sub continuous_const).abs.div
      (((continuous_fst.sub continuous_const).abs).add continuous_snd.subtype_val.abs)
      (fun p => ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr p.2.property)))
  have hd : DenseRange j := by
    rintro ⟨_,⟨x,t⟩,rfl⟩
    have H : ({0}ᶜ : Set ℝ) ⊆ point x ⁻¹' closure (range j) :=
      fun r hr => subset_closure ⟨(x,⟨r,hr⟩),rfl⟩
    have hd' : Dense ({0}ᶜ : Set ℝ) := by
      exact (dense_univ.sdiff_singleton (0 : ℝ)).mono fun _ hx => hx.2
    exact closure_minimal H (isClosed_closure.preimage (vertical x)) (hd' t)
  exact hd.separableSpace hc

private theorem readLabel (x y : ℝ) : (label y).val.val.2 x < 1 ↔ y = x := by
  change |y-x| / (|y-x| + |(0 : ℝ)|) < 1 ↔ _
  by_cases h : y = x
  · simp [h]
  · simp [h,div_self (abs_ne_zero.mpr (sub_ne_zero.mpr h))]

private theorem baseDiscrete : DiscreteTopology base := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  have hs : Function.Surjective label := by
    rintro ⟨⟨_,⟨x,t⟩,rfl⟩,h⟩
    change t = 0 at h
    subst t
    exact ⟨x,rfl⟩
  intro p
  obtain ⟨x,rfl⟩ := hs p
  have e : {label x} = {z : base | z.val.val.2 x < 1} := by
    ext q
    obtain ⟨y,rfl⟩ := hs q
    constructor
    · intro h
      rw [show label y = label x from h]
      exact (readLabel x x).mpr rfl
    · exact fun h => congrArg label ((readLabel x y).mp h)
  rw [e]
  exact isOpen_lt ((continuous_apply x).comp continuous_subtype_val.subtype_val.snd) continuous_const

-- The separation axiom only concerns points outside the closed set because of Errata Laures-006.
theorem p062_l04_nonnormal_corrected :
    ∃ (Z : Type) (t : TopologicalSpace Z), @T35Space Z t ∧ ¬ @T4Space Z t := by
  haveI := sheetSeparable
  haveI := baseDiscrete
  have hc : IsClosed base := isClosed_eq continuous_subtype_val.fst continuous_const
  have hi : Function.Injective label := by
    intro x y h
    apply (readLabel y x).mp
    rw [h]
    exact (readLabel y y).mpr rfl
  have hmk : 𝔠 ≤ #base := mk_real ▸ mk_le_of_injective hi
  exact ⟨sheet,inferInstance,inferInstance,fun _ => hc.not_normal_of_continuum_le_mk hmk inferInstance⟩
abbrev CompletelyRegularNotNormal := p062_l04_nonnormal_corrected

end Laures.ABasicCourseInTopology.Chapter03
