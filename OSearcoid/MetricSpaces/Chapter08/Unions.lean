import OSearcoid.MetricSpaces.Chapter08.Criteria
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Filter Metric
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {C : Set (Set X)}

theorem p155_l32 {A : Set X} (piece : A ∈ C) (others : (C \ {A}).Nonempty)
    (inhabited : ∀ U ∈ C, U.Nonempty) (separated : A ∩ closure (⋃₀ (C \ {A})) = ∅)
    {x : X} (inside : x ∈ A) :
    0 < infDist x (⋃₀ (C \ {A})) ∧
      ball x (infDist x (⋃₀ (C \ {A}))) ∩ (⋃₀ C) ⊆ A := by
  obtain ⟨B, other⟩ := others
  have hasPoint : (⋃₀ (C \ {A})).Nonempty :=
    (inhabited B other.1).mono (subset_sUnion_of_mem other)
  have outside : x ∉ closure (⋃₀ (C \ {A})) := fun adherent =>
    (show x ∉ A ∩ closure (⋃₀ (C \ {A})) by simp [separated]) ⟨inside, adherent⟩
  refine ⟨lt_of_le_of_ne infDist_nonneg (Ne.symm (mt (mem_closure_iff_infDist_zero hasPoint).mpr
    outside)), ?_⟩
  rintro y ⟨near, U, member, contains⟩
  by_cases equal : U = A
  · exact equal ▸ contains
  have included : y ∈ ⋃₀ (C \ {A}) := ⟨U, ⟨member, equal⟩, contains⟩
  exact ((mem_ball.mp near).not_ge ((infDist_le_dist_of_mem included).trans_eq
    (dist_comm x y))).elim
abbrev APositiveClearanceExcludesAllOtherPieces := @p155_l32

theorem theorem_8_7_1 (nonempty : C.Nonempty) (inhabited : ∀ A ∈ C, A.Nonempty)
    (disjoint : C.PairwiseDisjoint id) (f : (⋃₀ C) → Y)
    (separated : ∀ A ∈ C, A ∩ closure (⋃₀ (C \ {A})) = ∅)
    (pieces : ∀ A ∈ C, ContinuousOn f (Subtype.val ⁻¹' A)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨A, member, inside⟩ := x.property
  apply (pieces A member x inside).continuousAt
  have outside : x.val ∉ closure (⋃₀ (C \ {A})) := fun adherent =>
    (show x.val ∉ A ∩ closure (⋃₀ (C \ {A})) by rw [separated A member]; simp)
      ⟨inside, adherent⟩
  refine mem_of_superset ((isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds
    (show x ∈ Subtype.val ⁻¹' (closure (⋃₀ (C \ {A})))ᶜ from outside)) ?_
  intro y avoids
  obtain ⟨B, belongs, contains⟩ := y.property
  by_cases equal : B = A
  · exact equal ▸ contains
  exact (avoids (subset_closure ⟨B, ⟨belongs, equal⟩, contains⟩)).elim
abbrev SeparatedDisjointPiecesGlueContinuouslyOnTheirUnion := @theorem_8_7_1

def upperHalf := {z : ℂ | 0 ≤ z.im}
def remainingPlanes := {z : ℂ | 0 ≤ z.re ∨ z.im < 0}
def quadrantValue (z : ℂ) := if 0 ≤ z.im then max 0 (-z.re) else |z.im|

theorem p156_l07 (z : ℂ) :
    quadrantValue z = if 0 ≤ z.im then (if 0 ≤ z.re then 0 else |z.re|) else |z.im| := by
  unfold quadrantValue
  split_ifs with upper right
  · exact max_eq_left (neg_nonpos.mpr right)
  · rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge right)), abs_of_neg (lt_of_not_ge right)]
  rfl
abbrev ExplicitValuesAcrossTheThreePlanarRegions := p156_l07

theorem p156_l21 : ContinuousOn quadrantValue upperHalf ∧
    ContinuousOn quadrantValue remainingPlanes := by
  constructor
  · exact (continuous_const.max Complex.continuous_re.neg).continuousOn.congr
      fun z member => if_pos member
  have lowerFormula : Continuous (fun z : ℂ => max 0 (-z.im)) :=
    continuous_const.max Complex.continuous_im.neg
  apply lowerFormula.continuousOn.congr
  intro z member
  change quadrantValue z = max 0 (-z.im)
  unfold quadrantValue
  split
  · next upper =>
    have right := Or.resolve_right member (not_lt.mpr upper)
    rw [max_eq_left (neg_nonpos.mpr right), max_eq_left (neg_nonpos.mpr upper)]
  next lower =>
    rw [abs_of_neg (lt_of_not_ge lower), max_eq_right (neg_nonneg.mpr (le_of_not_ge lower))]
abbrev OverlappingRestrictionsAreContinuousMaxima := p156_l21

theorem p156_l24 (x : ℝ) (negative : x < 0) : ¬ ContinuousAt quadrantValue (x : ℂ) := by
  intro continuous
  let path := fun t : ℝ => (x : ℂ) - t * Complex.I
  have approach : Tendsto path (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have smooth : Continuous path := by unfold path; fun_prop
    simpa [path] using (smooth.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have fromBelow : Tendsto (quadrantValue ∘ path) (𝓝[>] 0) (𝓝 0) := by
    refine (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (positive : 0 < t)
    simp [path, quadrantValue, positive.not_ge, abs_of_pos positive]
  have contradiction := tendsto_nhds_unique (continuous.tendsto.comp approach) fromBelow
  simp [quadrantValue, negative.not_ge] at contradiction
abbrev ApproachingFromBelowExposesEveryNegativeRealJump := p156_l24

theorem question_8_7_2 : (upperHalf ∩ remainingPlanes).Nonempty ∧
    upperHalf ∪ remainingPlanes = univ ∧ ContinuousOn quadrantValue upperHalf ∧
    ContinuousOn quadrantValue remainingPlanes ∧ ¬ Continuous quadrantValue := by
  refine ⟨⟨0, by simp [upperHalf, remainingPlanes]⟩, eq_univ_of_forall fun z => ?_,
    p156_l21.1, p156_l21.2, fun continuous =>
      p156_l24 (-1) (by norm_num) continuous.continuousAt⟩
  exact (le_or_gt 0 z.im).imp_right Or.inr
abbrev TwoOverlappingContinuousRestrictionsNeedNotGlue := question_8_7_2

end OSearcoid.MetricSpaces.Chapter08
