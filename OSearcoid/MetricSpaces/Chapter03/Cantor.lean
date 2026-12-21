import OSearcoid.MetricSpaces.Chapter03.Boundary
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Countable.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter02 Real
open scoped ENNReal

abbrev example_3_3_3_stages := preCantorSet
abbrev MiddleThirdStages := example_3_3_3_stages
abbrev example_3_3_3_set := cantorSet
abbrev TernaryCantorSet := example_3_3_3_set

private theorem stageStep (n : ℕ) (x : ℝ) :
    x ∈ preCantorSet (n + 1) ↔ 3*x ∈ preCantorSet n ∨ 3*x-2 ∈ preCantorSet n := by
  rw [preCantorSet_succ]
  constructor
  · rintro (⟨y, member, rfl⟩ | ⟨y, member, rfl⟩)
    · left; rwa [show 3 * (y / 3) = y by ring]
    · right; rwa [show 3 * ((2 + y) / 3) - 2 = y by ring]
  · rintro (left | right)
    · exact Or.inl ⟨3*x, left, by ring⟩
    · exact Or.inr ⟨3*x-2, right, by ring⟩

theorem p058_l18 :
    preCantorSet 1 = Icc 0 1 \ Ioo (1/3) (2/3) ∧
    preCantorSet 1 = Icc 0 (1/3) ∪ Icc (2/3) 1 ∧
    preCantorSet 2 = Icc 0 (1/9) ∪ Icc (2/9) (1/3) ∪ Icc (2/3) (7/9) ∪ Icc (8/9) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x
  · rw [stageStep 0]; simp only [preCantorSet_zero, mem_sdiff, mem_Icc, mem_Ioo]; grind
  · rw [stageStep 0]; simp only [preCantorSet_zero, mem_union, mem_Icc]; grind
  · rw [stageStep 1, stageStep 0, stageStep 0]
    simp only [preCantorSet_zero, mem_union, mem_Icc]
    grind
abbrev FirstTwoMiddleThirdDeletions := p058_l18

def width (n : ℕ) : ℝ := (1/3 : ℝ)^n

theorem widthPositive (n : ℕ) : 0 < width n := by unfold width; positivity

theorem p058_l55 (n : ℕ) :
    ∃ (ι : Type) (finite : Fintype ι) (start : ι → ℝ),
      @Fintype.card ι finite = 2^n ∧
      (∀ x, x ∈ preCantorSet n ↔ ∃ i, x ∈ Icc (start i) (start i + width n)) ∧
      ∀ i j, i ≠ j → 2 * width n ≤ |start i - start j| := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun x => by simp [width], ?_⟩
    exact fun i j different => (different (Subsingleton.elim _ _)).elim
  | succ n previous =>
    obtain ⟨ι, finite, start, count, cover, spacing⟩ := previous
    letI := finite
    have small : width n ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
    have step : width (n+1) = width n / 3 := by unfold width; rw [pow_succ]; ring
    have bounds (i : ι) : 0 ≤ start i ∧ start i + width n ≤ 1 := by
      have positive := widthPositive n
      exact ⟨(preCantorSet_subset_unitInterval ((cover (start i)).mpr
        ⟨i, le_rfl, by linarith⟩)).1, (preCantorSet_subset_unitInterval
          ((cover (start i + width n)).mpr ⟨i, by linarith, le_rfl⟩)).2⟩
    let base : ι × Bool → ℝ := fun p => ((if p.2 then 2 else 0) + start p.1) / 3
    refine ⟨ι × Bool, inferInstance, base, by simp [count, pow_succ], ?_, ?_⟩
    · intro x
      rw [stageStep, cover, cover, step]
      constructor
      · rintro (⟨i, lower, upper⟩ | ⟨i, lower, upper⟩)
        · exact ⟨(i, false), by simp [base]; linarith, by simp [base]; linarith⟩
        · exact ⟨(i, true), by simp [base]; linarith, by simp [base]; linarith⟩
      · rintro ⟨⟨i, side⟩, lower, upper⟩
        cases side <;> simp [base] at lower upper
        · exact Or.inl ⟨i, by linarith, by linarith⟩
        · exact Or.inr ⟨i, by linarith, by linarith⟩
    · rintro ⟨i, first⟩ ⟨j, second⟩ different
      have leftBounds := bounds i
      have rightBounds := bounds j
      rw [step, abs_eq_max_neg, le_max_iff]
      cases first <;> cases second <;> simp [base] at different ⊢
      · have gap := spacing i j different; rw [abs_eq_max_neg, le_max_iff] at gap; grind
      · right; linarith
      · left; linarith
      · have gap := spacing i j different; rw [abs_eq_max_neg, le_max_iff] at gap; grind
abbrev CantorIntervalCountLengthAndSeparation := p058_l55

theorem p058_l64 : cantorSet.Nonempty := ⟨0, zero_mem_cantorSet⟩
abbrev CantorSetNonempty := p058_l64

theorem p058_l69 {x : ℝ} (member : x ∈ cantorSet) (n : ℕ) :
    PointDistance x cantorSetᶜ ≤ PointDistance x (preCantorSet n)ᶜ ∧
    PointDistance x (preCantorSet n)ᶜ < ENNReal.ofReal (width n) := by
  have contained : cantorSet ⊆ preCantorSet n := iInter_subset _ n
  refine ⟨infEDist_anti (compl_subset_compl.mpr contained), ?_⟩
  obtain ⟨ι, finite, start, count, cover, spacing⟩ := p058_l55 n
  obtain ⟨i, lower, upper⟩ := (cover x).mp (contained member)
  have positive := widthPositive n
  let y := if x ≤ start i + width n/2 then start i - width n/4 else start i + 5*width n/4
  have outside : y ∈ (preCantorSet n)ᶜ := by
    intro inside
    obtain ⟨j, below, above⟩ := (cover y).mp inside
    by_cases same : i = j
    · subst j; unfold y at below above; split_ifs at below above <;> linarith
    · have gap := spacing i j same
      rw [abs_eq_max_neg, le_max_iff] at gap
      unfold y at below above
      split_ifs at below above <;> grind
  apply lt_of_le_of_lt (infEDist_le_edist_of_mem outside)
  rw [edist_dist, Real.dist_eq]
  apply (ENNReal.ofReal_lt_ofReal_iff positive).mpr
  unfold y
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
abbrev StageComplementDistanceBound := @p058_l69

theorem p058_l72 {x : ℝ} (member : x ∈ cantorSet) {n : ℕ} (positive : 0 < n) :
    PointDistance x cantorSetᶜ < ENNReal.ofReal (width n) ∧ width n < 1/(n:ℝ) := by
  have estimate := p058_l69 member n
  refine ⟨estimate.1.trans_lt estimate.2, ?_⟩
  rw [width, one_div_pow]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by exact_mod_cast (show n < 3^n from Nat.lt_pow_self (by decide)))
abbrev CantorComplementBeatsReciprocalScale := @p058_l72

theorem p058_l74 {x : ℝ} (outside : x ∉ cantorSet) :
    (∃ n, x ∉ preCantorSet n ∧ PointDistance x (preCantorSet n) ≠ 0) ∧
    PointDistance x cantorSet ≠ 0 := by
  have removed := outside
  rw [cantorSet, mem_iInter] at removed
  obtain ⟨n, omitted⟩ := not_forall.mp removed
  exact ⟨⟨n, omitted, mt (mem_iff_infEDist_zero_of_closed (isClosed_preCantorSet n)).mpr omitted⟩,
    mt (mem_iff_infEDist_zero_of_closed isClosed_cantorSet).mpr outside⟩
abbrev OmittedStageSeparatesExternalPoint := @p058_l74

theorem example_3_3_3 : Boundary cantorSet = cantorSet := by
  refine Subset.antisymm isClosed_cantorSet.frontier_subset ?_
  intro x member
  rw [Boundary, frontier_eq_closure_inter_closure]
  refine ⟨subset_closure member, Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one positive (by norm_num : (1:ℝ)/3 < 1)
  have bound := p058_l69 member n
  by_contra! separated
  have far : ENNReal.ofReal ε ≤ PointDistance x cantorSetᶜ := by
    apply le_infEDist.mpr
    intro y outside
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (separated y outside)
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal small.le)) (far.trans_lt (bound.1.trans_lt bound.2))
abbrev CantorSetEqualsBoundary := example_3_3_3

theorem exercise_3_8 :
    cantorSet = {x | x ∈ Icc (0 : ℝ) 1 ∧
      ∃ digits : ℕ → Fin 3, (∀ i, digits i = 0 ∨ digits i = 2) ∧
        (∑' i, ((digits i).val : ℝ) / 3^(i+1)) = x} := by
  ext x
  have series (digits : ℕ → Fin 3) :
      (∑' i, ((digits i).val : ℝ) / 3^(i+1)) = ofDigits digits := by
    simp only [ofDigits, ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]
  constructor
  · intro member
    refine ⟨cantorSet_subset_unitInterval member, (cantorToTernary x).get, fun i => ?_,
      (series _).trans (ofDigits_cantorToTernary member)⟩
    have avoids : (cantorToTernary x).get i ≠ 1 := cantorToTernary_ne_one
    omega
  · rintro ⟨_, digits, restricted, value⟩
    rw [← value, series]
    exact ofDigits_zero_two_sequence_mem_cantorSet fun i => by
      rcases restricted i with zero | two <;> simp [*]
abbrev CantorTernarySeriesCriterion := exercise_3_8

theorem exercise_3_10 : ∃ S : Set ℝ, ¬S.Countable ∧ Boundary S = S := by
  refine ⟨cantorSet, ?_, example_3_3_3⟩
  intro countable
  obtain ⟨enumerate, onto⟩ := countable.exists_surjective p058_l64
  let rows := cantorSetEquivNatToBool ∘ enumerate
  obtain ⟨n, row⟩ := (cantorSetEquivNatToBool.surjective.comp onto) (fun i => !(rows i i))
  have impossible : rows n n = !(rows n n) := congrFun row n
  cases value : rows n n <;> simp [value] at impossible
abbrev UncountableSelfBoundary := exercise_3_10

end OSearcoid.MetricSpaces.Chapter03
