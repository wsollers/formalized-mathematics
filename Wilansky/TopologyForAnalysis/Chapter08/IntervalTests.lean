import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Chapter03 Chapter04
variable {X : Type*} [TopologicalSpace X]

def splitInterval := Ioo (0 : ℝ) 1 ∪ Ioo 1 2

theorem problem_8_3_4 (F : C(Beta (↥splitInterval),ℝ))
    (extendsIndicator : ∀ x : ↥splitInterval, F (eta x) = if x.val < 1 then 1 else 0) :
    range F = {0,1} := by
  have values : range (F ∘ eta) = {0,1} := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      rw [Function.comp_apply,extendsIndicator]; split <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨3/2,Or.inr (by constructor <;> norm_num)⟩,by
          rw [Function.comp_apply,extendsIndicator]; norm_num⟩
      · exact ⟨⟨1/2,Or.inl (by constructor <;> norm_num)⟩,by
          rw [Function.comp_apply,extendsIndicator]; norm_num⟩
  rw [extensionRange F (f := F ∘ eta) rfl,values,
    ((finite_singleton _).insert _).isClosed.closure_eq]
abbrev SplitIntervalIndicatorExtensionRange := problem_8_3_4

theorem problem_8_5_4 :
    ¬ CStarEmbedded (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)) := by
  let e := Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
  have compactification : HausdorffCompactification e :=
    ⟨⟨inferInstance,IsEmbedding.inclusion Ioc_subset_Icc_self,
      (denseRange_inclusion_iff Ioc_subset_Icc_self).mpr (closure_Ioc zero_ne_one).ge⟩,inferInstance⟩
  intro bounded
  obtain ⟨h,agrees⟩ := theorem_8_5_2 compactification bounded
  have outside : h 0 ∉ range eta := by
    rintro ⟨x,equal⟩
    exact x.property.1.ne' (congrArg Subtype.val
      (h.injective ((congrFun agrees x).trans equal)))
  haveI := h.symm.isEmbedding.metrizableSpace
  exact theorem_8_3_2_a outside inferInstance
abbrev HalfOpenSegmentNotBoundedlyEmbedded := problem_8_5_4

theorem problem_8_5_102 (extension : ∀ D : Set X, IsClosed D →
    CEmbedded (Subtype.val : D → X)) : NormalSpace X := by
  classical
  constructor
  intro A B left right apart
  let D := A ∪ B
  let U := (Subtype.val : D → X) ⁻¹' B
  have clopen : IsClopen U := by
    refine ⟨right.preimage continuous_subtype_val,isClosed_compl_iff.mp ?_⟩
    have equality : Uᶜ = (Subtype.val : D → X) ⁻¹' A := by
      ext x
      exact ⟨fun missing => x.property.resolve_right missing,
        fun member => disjoint_left.mp apart member⟩
    rw [equality]; exact left.preimage continuous_subtype_val
  let test : C(D,ℝ) := ⟨U.indicator (fun _ => 1),clopen.continuous_indicator continuous_const⟩
  obtain ⟨F,agrees⟩ := extension D (left.union right) test
  refine ⟨F ⁻¹' Iio (1/2),F ⁻¹' Ioi (1/2),isOpen_Iio.preimage F.continuous,
    isOpen_Ioi.preimage F.continuous,?_,?_,disjoint_left.mpr fun x low high =>
      lt_asymm (show F x < 1/2 from low) (show 1/2 < F x from high)⟩
  · intro x hit
    let p : D := ⟨x,.inl hit⟩
    have missing : p ∉ U := disjoint_left.mp apart hit
    have zero : F x = 0 := (congrFun agrees p).trans
      (indicator_of_notMem missing (fun _ => (1 : ℝ)))
    change F x < 1/2; rw [zero]; norm_num
  · intro x hit
    let p : D := ⟨x,.inr hit⟩
    have member : p ∈ U := hit
    have one : F x = 1 := (congrFun agrees p).trans
      (indicator_of_mem member (fun _ => (1 : ℝ)))
    change 1/2 < F x; rw [one]; norm_num
abbrev TietzeConverse := @problem_8_5_102

theorem problem_8_5_107_a (D : Set X) (f : D → ℝ) (a b : ℝ) (order : a ≤ b)
    (bounds : ∀ x, f x ∈ Icc a b) :
    ∃ F : X → ℝ, (∀ x, F x ∈ Icc a b) ∧ F ∘ Subtype.val = f := by
  classical
  refine ⟨fun x => if hit : x ∈ D then f ⟨x,hit⟩ else a,fun x => ?_,?_⟩
  · dsimp only
    split
    · exact bounds _
    · exact left_mem_Icc.mpr order
  · funext x; simp [x.property]
abbrev EverySubsetExtendsBoundedFunctions := @problem_8_5_107_a

theorem problem_8_5_107_b (D : Set X) :
    (∀ f : D → ℝ, BddAbove (range f) → BddBelow (range f) →
      ∃ F : C(X,ℝ), F ∈ BoundedContinuousFunctions X ∧ F ∘ Subtype.val = f) ↔
      DiscreteTopology D ∧ CStarEmbedded (Subtype.val : D → X) := by
  classical
  constructor
  · intro extension
    constructor
    · apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      let test : D → ℝ := fun y => if y = x then 1 else 0
      obtain ⟨F,_,agrees⟩ := extension test
        ⟨1,by rintro _ ⟨y,rfl⟩; unfold test; split <;> norm_num⟩
        ⟨0,by rintro _ ⟨y,rfl⟩; unfold test; split <;> norm_num⟩
      have continuous : Continuous test := agrees ▸ F.continuous.comp continuous_subtype_val
      have single : test ⁻¹' Ioi 0 = {x} := by
        ext y; by_cases equal : y = x <;> simp [test,equal]
      exact single ▸ isOpen_Ioi.preimage continuous
    · rintro f ⟨upper,lower⟩
      obtain ⟨F,_,agrees⟩ := extension f upper lower
      exact ⟨F,agrees⟩
  · rintro ⟨discrete,extension⟩ f upper lower
    exact problem_8_5_3 extension ⟨f,continuous_of_discreteTopology⟩ ⟨upper,lower⟩
abbrev DiscreteAndBoundedlyEmbeddedCharacterization := @problem_8_5_107_b

theorem problem_8_5_107_c (D : Set X) :
    (∀ f : C(D,ℝ), ∃ F : C(X,ℝ), F ∈ BoundedContinuousFunctions X ∧ F ∘ Subtype.val = f) ↔
      Pseudocompact D ∧ CStarEmbedded (Subtype.val : D → X) := by
  constructor
  · intro extension
    constructor
    · intro f
      obtain ⟨F,⟨upper,lower⟩,agrees⟩ := extension f
      have inside : range f ⊆ range F := by rw [← agrees]; exact range_comp_subset_range _ _
      exact ⟨upper.mono inside,lower.mono inside⟩
    · intro f _
      obtain ⟨F,_,agrees⟩ := extension f
      exact ⟨F,agrees⟩
  · exact fun ⟨bounded,extension⟩ f => problem_8_5_3 extension f (bounded f)
abbrev UniformlyBoundedExtensionsOfRealTests := @problem_8_5_107_c

theorem problem_8_5_108_interval {D : Set X} (bounded : CStarEmbedded (Subtype.val : D → X))
    (separates : ∀ A : Set X, IsClosed A → Disjoint A D → CompletelySeparated A D)
    (f : C(D,ℝ)) (values : ∀ x, f x ∈ Ioo (-1 : ℝ) 1) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ Ioo (-1 : ℝ) 1) ∧ F ∘ Subtype.val = f := by
  obtain ⟨G,agrees⟩ := bounded f
    ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact (values x).2.le⟩,
      ⟨-1,by rintro _ ⟨x,rfl⟩; exact (values x).1.le⟩⟩
  let A := {x | 1 ≤ |G x|}
  have apart : Disjoint A D := by
    apply disjoint_left.mpr
    intro x large member
    have inside := abs_lt.mpr (values ⟨x,member⟩)
    rw [← show G x = f ⟨x,member⟩ from congrFun agrees ⟨x,member⟩] at inside
    exact inside.not_ge large
  obtain ⟨h,zero,one,rangeH⟩ := separates A (isClosed_le continuous_const G.continuous.abs) apart
  refine ⟨h * G,fun x => abs_lt.mp ?_,funext fun x => ?_⟩
  · change |h x * G x| < 1
    by_cases member : x ∈ A
    · rw [show h x = 0 from zero member]; norm_num
    rw [abs_mul,abs_of_nonneg (rangeH x).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (rangeH x).2) (not_le.mp member)
  · change h x.val * G x.val = f x
    rw [show h x.val = 1 from one x.property,one_mul]; exact congrFun agrees x
abbrev SeparationKeepsExtensionStrictlyInsideInterval := @problem_8_5_108_interval

theorem problem_8_5_108 {D : Set X} (bounded : CStarEmbedded (Subtype.val : D → X))
    (separates : ∀ A : Set X, IsClosed A → Disjoint A D → CompletelySeparated A D) :
    CEmbedded (Subtype.val : D → X) := by
  let chart : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := by
    rw [Real.Ioo_eq_ball]; exact spaceToBall _ _ (by norm_num)
  intro f
  let test : C(D,ℝ) := ⟨fun x => (chart (f x)).val,continuous_subtype_val.comp
    (chart.continuous.comp f.continuous)⟩
  obtain ⟨G,inside,agrees⟩ := problem_8_5_108_interval bounded separates test
    (fun x => (chart (f x)).property)
  exact ⟨⟨fun x => chart.symm ⟨G x,inside x⟩,
    chart.symm.continuous.comp (G.continuous.subtype_mk _)⟩,funext fun x =>
      (congrArg chart.symm (Subtype.ext (congrFun agrees x))).trans (chart.symm_apply_apply _)⟩
abbrev ClosedSetSeparationUpgradesBoundedExtension := @problem_8_5_108

end Wilansky.TopologyForAnalysis.Chapter08
