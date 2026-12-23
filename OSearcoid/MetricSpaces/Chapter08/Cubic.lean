import OSearcoid.MetricSpaces.Chapter08.Maps
import OSearcoid.MetricSpaces.Chapter07.Nearest
import OSearcoid.MetricSpaces.Chapter03.Graphs

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Function Filter Metric Bornology Chapter03 Chapter07
open scoped Topology

def cubic (x : ℝ) := x^3 - x^2

theorem p153_l03 : cubic '' Ioo 0 1 = Ico (-4/27) 0 := by
  ext y
  constructor
  · rintro ⟨x, ⟨positive, small⟩, rfl⟩
    unfold cubic
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg (x-2/3)) (show 0 ≤ x+1/3 by linarith)],
      by nlinarith [mul_pos (sq_pos_of_pos positive) (sub_pos.mpr small)]⟩
  rintro ⟨lo, hi⟩
  obtain ⟨x, inside, value⟩ := intermediate_value_Icc (show (2:ℝ)/3 ≤ 1 by norm_num)
    (show ContinuousOn cubic _ by unfold cubic; fun_prop)
    (show y ∈ Icc (cubic (2/3)) (cubic 1) by norm_num [cubic]; constructor <;> linarith)
  refine ⟨x, ⟨by linarith [inside.1], inside.2.lt_of_ne ?_⟩, value⟩
  rintro rfl
  norm_num [cubic] at value
  linarith
abbrev ExactHalfOpenImageOfTheUnitIntervalUnderTheCubic := p153_l03

theorem question_8_4_2_cubic : Continuous cubic ∧ ¬ IsOpenMap cubic := by
  refine ⟨by unfold cubic; fun_prop, fun opened => ?_⟩
  have openImage := opened _ (isOpen_Ioo (a := 0) (b := 1))
  rw [p153_l03] at openImage
  obtain ⟨a, b, inside, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (openImage.mem_nhds (show (-4:ℝ)/27 ∈ Ico (-4/27) 0 by norm_num))
  obtain ⟨x, above, below⟩ := exists_between inside.1
  exact below.not_ge (subset ⟨above, below.trans inside.2⟩).1
abbrev ContinuousCubicFailsOpenness := question_8_4_2_cubic

theorem cubicGrowth (x : ℝ) : (2 ≤ x → x ≤ cubic x) ∧ (x ≤ -2 → cubic x ≤ x) := by
  unfold cubic
  constructor
  · intro large; nlinarith [mul_nonneg (sub_nonneg.mpr large) (sq_nonneg x)]
  intro small
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith)
    (show 0 ≤ x^2-1 by nlinarith)]

theorem p153_l05 : Surjective cubic := by
  intro y
  let radius := |y| + 2
  have large : 2 ≤ radius := by unfold radius; linarith [abs_nonneg y]
  have left := (cubicGrowth (-radius)).2 (by linarith)
  have right := (cubicGrowth radius).1 large
  obtain ⟨x, _, value⟩ := intermediate_value_Icc (show -radius ≤ radius by linarith)
    question_8_4_2_cubic.1.continuousOn
    (show y ∈ Icc (cubic (-radius)) (cubic radius) from
      ⟨left.trans (by unfold radius; linarith [neg_le_abs y]),
        le_trans (by unfold radius; linarith [le_abs_self y]) right⟩)
  exact ⟨x, value⟩
abbrev CubicMinusSquareTakesEveryRealValue := p153_l05

theorem p303_l11 (S : Set ℝ) {y : ℝ} (member : y ∈ closure (cubic '' S)) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ S) ∧ Tendsto (cubic ∘ x) atTop (𝓝 y) ∧ IsBounded (range x) := by
  obtain ⟨v, inside, limit⟩ := mem_closure_iff_seq_limit.mp member
  choose x belongs values using inside
  have converges : Tendsto (cubic ∘ x) atTop (𝓝 y) := by
    rwa [show cubic ∘ x = v from funext values]
  obtain ⟨R, bound⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ converges)
  refine ⟨x, belongs, converges, isBounded_iff_forall_norm_le.mpr ⟨max R 2, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  have cap : |cubic (x n)| ≤ R := bound _ (mem_range_self n)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨lower, upper⟩ := abs_le.mp cap
  constructor
  · by_cases small : x n ≤ -2
    · linarith [(cubicGrowth _).2 small, le_max_left R 2]
    linarith [le_max_right R 2]
  by_cases large : 2 ≤ x n
  · linarith [(cubicGrowth _).1 large, le_max_left R 2]
  linarith [le_max_right R 2]
abbrev ConvergentCubicImagesGiveBoundedPreimageSequences := @p303_l11

theorem p303_l12 : IsClosedMap cubic := by
  intro S closed
  apply isClosed_of_closure_subset
  intro y member
  obtain ⟨x, inside, limit, bounded⟩ := p303_l11 S member
  obtain ⟨z, selection, increasing, converges⟩ :=
    (theorem_7_11_1_iv.mp (theorem_7_11_1_i.mpr (inferInstance : ProperSpace ℝ))) x bounded
  exact ⟨z, closed.mem_of_tendsto converges (Eventually.of_forall fun n => inside _),
    tendsto_nhds_unique ((question_8_4_2_cubic.1.tendsto z).comp converges)
      (limit.comp increasing.tendsto_atTop)⟩
abbrev CubicMapsClosedSetsToClosedSetsBySubsequenceExtraction := p303_l12

theorem exercise_8_18_b : ∃ f : ℝ → ℝ, Surjective f ∧ IsClosedMap f ∧ ¬ IsOpenMap f :=
  ⟨cubic, p153_l05, p303_l12, question_8_4_2_cubic.2⟩
abbrev SurjectiveClosedMapWhichIsNotOpen := exercise_8_18_b

def branch : Set Plane := {p | 0 < p 0 ∧ p 1 = 1 / p 0}

theorem p303_l04 : IsClosed branch ∧ (fun p : Plane => p 0) '' branch = Ioi 0 := by
  have description : branch = {p : Plane | 0 ≤ p 0} ∩ {p | p 0 * p 1 = 1} := by
    ext p
    constructor
    · rintro ⟨positive, value⟩
      exact ⟨positive.le, (onHyperbola p).mp ⟨positive.ne', value⟩⟩
    rintro ⟨nonnegative, product⟩
    obtain ⟨nonzero, value⟩ := (onHyperbola p).mpr product
    exact ⟨lt_of_le_of_ne nonnegative nonzero.symm, value⟩
  constructor
  · rw [description]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact Subset.antisymm (by rintro _ ⟨p, member, rfl⟩; exact member.1)
    fun x positive => ⟨!₂[x, 1/x], ⟨positive, rfl⟩, rfl⟩
abbrev PositiveHyperbolaIsClosedAndProjectsToTheOpenRay := p303_l04

theorem rayNotClosed : ¬ IsClosed (Ioi (0:ℝ)) := by
  intro closed
  have member : (0:ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr (le_refl (0 : ℝ))
  rw [closed.closure_eq] at member
  exact lt_irrefl (0 : ℝ) (mem_Ioi.mp member)

theorem exercise_8_18_a :
    ∃ f : Plane → ℝ, Surjective f ∧ IsOpenMap f ∧ ¬ IsClosedMap f := by
  refine ⟨fun p => p 0, fun x => ⟨!₂[x,0], rfl⟩, IsOpenMap.of_sections ?_, ?_⟩
  · intro p
    let sectionAt := fun x : ℝ => p + (x - p 0) • (!₂[1,0] : Plane)
    exact ⟨sectionAt, by unfold sectionAt; fun_prop,
      by simp [sectionAt], fun x => by simp [sectionAt]⟩
  intro closed
  exact rayNotClosed (p303_l04.2 ▸ closed branch p303_l04.1)
abbrev SurjectiveOpenProjectionWhichIsNotClosed := exercise_8_18_a

abbrev PuncturedLine := ({0}ᶜ : Set ℝ)
def reversePoint (x : PuncturedLine) : PuncturedLine :=
  ⟨x.val⁻¹, inv_ne_zero (show x.val ≠ 0 from x.property)⟩
def reciprocalMap (x : PuncturedLine) : ℝ := x.val⁻¹

theorem p153_l10 : IsClosed {x : PuncturedLine | 0 < x.val} ∧
    reciprocalMap '' {x : PuncturedLine | 0 < x.val} = Ioi 0 := by
  constructor
  · rw [show {x : PuncturedLine | 0 < x.val} = {x | 0 ≤ x.val} from
      Set.ext fun x => lt_iff_le_and_ne.trans
        (and_iff_left (show 0 ≠ x.val from Ne.symm x.property))]
    exact isClosed_le continuous_const continuous_subtype_val
  apply Subset.antisymm
  · rintro _ ⟨x, positive, rfl⟩
    exact mem_Ioi.mpr (inv_pos.mpr (show 0 < x.val from positive))
  intro y member
  have positive : 0 < y⁻¹ := inv_pos.mpr (mem_Ioi.mp member)
  exact ⟨⟨y⁻¹, positive.ne'⟩, positive, inv_inv y⟩
abbrev PositiveRayIsRelativelyClosedAndInvariantUnderReciprocation := p153_l10

theorem question_8_4_2_reciprocal :
    Continuous reciprocalMap ∧ IsOpenMap reciprocalMap ∧ ¬ IsClosedMap reciprocalMap := by
  have continuous : Continuous reciprocalMap :=
    continuous_subtype_val.inv₀ fun x => x.property
  have involution : Involutive reversePoint := fun x => Subtype.ext (inv_inv _)
  have openInverse : IsOpenMap reversePoint := IsOpenMap.of_inverse
    (show Continuous reversePoint from continuous.subtype_mk _) involution involution
  exact ⟨continuous, (isClosed_singleton.isOpen_compl.isOpenMap_subtype_val).comp openInverse,
    fun closed => rayNotClosed (p153_l10.2 ▸ closed _ p153_l10.1)⟩
abbrev ReciprocalIntoTheLineIsContinuousAndOpenButNotClosed := question_8_4_2_reciprocal

end OSearcoid.MetricSpaces.Chapter08
