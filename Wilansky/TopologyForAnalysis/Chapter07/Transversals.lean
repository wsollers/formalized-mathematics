import Wilansky.TopologyForAnalysis.Chapter07.Maximality
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology MeasureTheory
open scoped Pointwise

def problem_7_3_205_def (x y : ℝ) := ∃ q : ℚ, x - y = q
abbrev RationalDifference := problem_7_3_205_def

theorem problem_7_3_205_relation : Equivalence RationalDifference := by
  refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
  · rintro x y ⟨q, equal⟩
    exact ⟨-q, by push_cast; linarith⟩
  · rintro x y z ⟨p, left⟩ ⟨q, right⟩
    exact ⟨p+q, by push_cast; linarith⟩
abbrev RationalCosetsEquivalence := problem_7_3_205_relation

def RepresentsRationalCosets (A : Set ℝ) :=
  ∀ x : ℝ, ∃! y : ℝ, y ∈ A ∧ RationalDifference x y

theorem problem_7_3_205_a {region : Set ℝ}
    (meets : ∀ x, ∃ y ∈ region, RationalDifference x y) :
    ∃ A ⊆ region, RepresentsRationalCosets A := by
  let classes : Setoid ℝ := ⟨RationalDifference, problem_7_3_205_relation⟩
  let project := Quotient.mk classes
  let fiber := fun c : Quotient classes => {y : ℝ // y ∈ region ∧ project y = c}
  have inhabited : ∀ c, Nonempty (fiber c) := by
    intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      obtain ⟨y, member, same⟩ := meets x
      exact ⟨⟨y, member, Quotient.sound (problem_7_3_205_relation.symm same)⟩⟩
  obtain ⟨select⟩ := problem_7_3_204 fiber inhabited
  refine ⟨range (fun c => (select c).val), range_subset_iff.2 (fun c => (select c).property.1),
    fun x => ⟨(select (project x)).val, ⟨mem_range_self _, ?_⟩, ?_⟩⟩
  · exact Quotient.exact (select (project x)).property.2.symm
  rintro _ ⟨⟨c, rfl⟩, same⟩
  have equal : project x = c := (Quotient.sound same).trans (select c).property.2
  rw [equal]
abbrev ChooseRationalCosetRepresentatives := @problem_7_3_205_a

theorem problem_7_3_205_interval : ∃ A ⊆ Icc (0 : ℝ) 1, RepresentsRationalCosets A := by
  apply problem_7_3_205_a
  intro x
  obtain ⟨q, lower, upper⟩ := exists_rat_btwn (show x - 1 < x by linarith)
  exact ⟨x - q, ⟨by linarith, by linarith⟩, q, by ring⟩
abbrev UnitIntervalTransversal := problem_7_3_205_interval

theorem problem_7_3_205_b {A : Set ℝ} (represents : RepresentsRationalCosets A) {q : ℚ}
    (nonzero : q ≠ 0) : Disjoint ((fun x : ℝ => x + q) '' A) A := by
  apply disjoint_left.2
  rintro _ ⟨x, member, rfl⟩ translated
  have equal : x + (q : ℝ) = x := (represents (x+q)).unique
    ⟨translated, problem_7_3_205_relation.refl _⟩ ⟨member, q, by ring⟩
  exact nonzero (by exact_mod_cast (show (q : ℝ) = 0 by linarith))
abbrev RationalTranslateMissesTransversal := @problem_7_3_205_b

theorem problem_7_3_205_modulo {A : Set ℝ} (represents : RepresentsRationalCosets A) :
    (Ico (0 : ℚ) 1).Infinite ∧
      (Ico (0 : ℚ) 1).PairwiseDisjoint (fun q =>
        (fun x : ℝ => Int.fract (x + q)) '' (A ∩ Icc 0 1)) := by
  refine ⟨Ico_infinite zero_lt_one, ?_⟩
  intro q inQ r inR different
  apply disjoint_left.2
  rintro _ ⟨x, left, rfl⟩ ⟨y, right, same⟩
  obtain ⟨integer, difference⟩ := Int.fract_eq_fract.1 same
  have equal : y = x := (represents y).unique
    ⟨right.1, problem_7_3_205_relation.refl _⟩
    ⟨left.1, (integer : ℚ) - r + q, by push_cast; linarith⟩
  have sameShift : Int.fract (r : ℝ) = Int.fract (q : ℝ) :=
    Int.fract_eq_fract.2 ⟨integer, by linarith⟩
  have unchanged (shift : ℚ) (bounds : shift ∈ Ico (0 : ℚ) 1) :
      Int.fract (shift : ℝ) = shift :=
    Int.fract_eq_self.2 ⟨by exact_mod_cast bounds.1, by exact_mod_cast bounds.2⟩
  rw [unchanged r inR, unchanged q inQ] at sameShift
  exact different (by exact_mod_cast sameShift.symm)
abbrev DisjointModuloOneRationalTranslations := @problem_7_3_205_modulo

theorem problem_7_3_205_measure_counterexample :
    ∃ A, RepresentsRationalCosets A ∧ A ∩ Icc (0 : ℝ) 1 = ∅ := by
  obtain ⟨A, high, represents⟩ := problem_7_3_205_a (region := Ioi 1) (by
    intro x
    obtain ⟨q, _, upper⟩ := exists_rat_btwn (show x - 2 < x - 1 by linarith)
    exact ⟨x - q, show 1 < x - q by linarith, q, by ring⟩)
  exact ⟨A, represents, eq_empty_iff_forall_notMem.2 fun x pair =>
    (show 1 < x from high pair.1).not_ge pair.2.2⟩
abbrev TransversalAvoidingUnitInterval := problem_7_3_205_measure_counterexample

-- The conclusion is about the whole set `A` because of Errata Wilansky-035.
theorem problem_7_3_205_measure_corrected {A : Set ℝ} (represents : RepresentsRationalCosets A) :
    ¬ NullMeasurableSet A volume := by
  intro measurable
  have positive : 0 < volume A := by
    by_contra! null
    have covers : (⋃ q : ℚ, (fun x : ℝ => (q:ℝ) + x) ⁻¹' A) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y, ⟨member, q, equal⟩, _⟩ := represents x
      exact mem_iUnion.2 ⟨-q, show ((-q : ℚ) : ℝ) + x ∈ A by
        rw [show ((-q : ℚ) : ℝ) + x = y by push_cast; linarith]; exact member⟩
    have zero := measure_iUnion_null (μ := volume)
      (s := fun q : ℚ => (fun x : ℝ => (q:ℝ) + x) ⁻¹' A)
      (fun q => (measure_preimage_add volume _ A).trans (nonpos_iff_eq_zero.1 null))
    rw [covers] at zero
    exact (NeZero.ne (volume (univ : Set ℝ))) zero
  obtain ⟨core, subset, borel, agrees⟩ := measurable.exists_measurable_subset_ae_eq
  have corePositive : 0 < volume core := by rwa [measure_congr agrees]
  have near : core - core ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume core borel corePositive
  obtain ⟨radius, strictlyPositive, inside⟩ := Metric.mem_nhds_iff.1 near
  obtain ⟨q, nonzero, small⟩ := exists_rat_btwn strictlyPositive
  have difference : (q : ℝ) ∈ core - core := inside (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos nonzero] using small)
  obtain ⟨x, left, y, right, equal⟩ := Set.mem_sub.mp difference
  have apart := problem_7_3_205_b represents (q := q) (by exact_mod_cast nonzero.ne')
  have translated : x ∈ (fun z : ℝ => z + q) '' A :=
    ⟨y, subset right, (sub_eq_iff_eq_add'.mp equal).symm⟩
  exact disjoint_left.1 apart translated (subset left)
abbrev TransversalNotMeasurable := @problem_7_3_205_measure_corrected

end Wilansky.TopologyForAnalysis.Chapter07
