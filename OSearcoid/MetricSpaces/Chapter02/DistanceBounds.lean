import OSearcoid.MetricSpaces.Chapter02.PointDistance

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X] {A B S : Set X}

theorem theorem_2_3_1 (x : X) (inhabited : A.Nonempty) (included : A ⊆ B) :
    PointDistance x B ≤ PointDistance x A ∧
    PointDistance x A ≤ PointDistance x B + ediam B := by
  obtain ⟨a, member⟩ := inhabited
  exact ⟨infEDist_anti included, (infEDist_le_edist_of_mem member).trans
    (edist_le_infEDist_add_ediam (included member))⟩
abbrev NestedSetDistanceBounds := @theorem_2_3_1

theorem theorem_2_3_2_i (a b : X) (S : Set X) :
    PointDistance a S ≤ edist a b + PointDistance b S :=
  infEDist_le_edist_add_infEDist
abbrev PointToSetTriangle := @theorem_2_3_2_i

theorem theorem_2_3_2_ii (a b : X) (inhabited : S.Nonempty) :
    |(PointDistance a S).toReal - (PointDistance b S).toReal| ≤ dist a b ∧
    edist a b ≤ PointDistance a S + ediam S + PointDistance b S := by
  constructor
  · change |infDist a S - infDist b S| ≤ dist a b
    have forward := infDist_le_infDist_add_dist (x := a) (y := b) (s := S)
    have reverse := infDist_le_infDist_add_dist (x := b) (y := a) (s := S)
    rw [dist_comm b a] at reverse
    rw [abs_le]; constructor <;> linarith
  change edist a b ≤ infEDist a S + ediam S + infEDist b S
  simp only [infEDist, ENNReal.iInf_add, le_iInf_iff]
  intro p memberP
  simp only [ENNReal.add_iInf, le_iInf_iff]
  intro q memberQ
  rw [edist_comm b q]
  exact (edist_triangle4 a p q b).trans
    (add_le_add (add_le_add le_rfl (edist_le_ediam_of_mem memberP memberQ)) le_rfl)
abbrev DistanceDifferenceAndDetour := @theorem_2_3_2_ii

theorem theorem_2_4_1 (x : X) (family : Set (Set X)) :
    PointDistance x (⋃₀ family) = ⨅ S ∈ family, PointDistance x S := by
  apply le_antisymm
  · exact le_iInf₂ fun _ member => infEDist_anti (subset_sUnion_of_mem member)
  apply le_infEDist.mpr
  rintro y ⟨S, belongs, member⟩
  exact iInf₂_le_of_le S belongs (infEDist_le_edist_of_mem member)
abbrev UnionDistanceInfimum := @theorem_2_4_1

private theorem unitBallDistance (center z : ℂ) (outside : 1 ≤ dist z center) :
    PointDistance z (closedBall center 1) = ENNReal.ofReal (dist z center - 1) := by
  let radius := dist z center
  have positive : 0 < radius := lt_of_lt_of_le zero_lt_one outside
  let foot := center + radius⁻¹ • (z - center)
  have length : ‖z - center‖ = radius := (dist_eq_norm _ _).symm
  have onBall : foot ∈ closedBall center 1 := by
    rw [mem_closedBall, dist_eq_norm]
    unfold foot
    apply le_of_eq
    rw [add_sub_cancel_left, norm_smul, length, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr positive), inv_mul_cancel₀ positive.ne']
  refine pointDistance_of_bound onBall ?_ ?_
  · rw [dist_eq_norm, show z - foot = (1 - radius⁻¹) • (z - center) by
      unfold foot; rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ outside)),
      length, sub_mul, one_mul, inv_mul_cancel₀ positive.ne']
  intro y member
  linarith [dist_triangle z y center, mem_closedBall.mp member]

theorem example_2_4_2 :
    let right := closedBall (1 : ℂ) 1
    let left := closedBall (-1 : ℂ) 1
    right ∩ left = {0} ∧ PointDistance Complex.I (right ∩ left) = 1 ∧
    PointDistance Complex.I right = ENNReal.ofReal (√2 - 1) ∧
    PointDistance Complex.I left = ENNReal.ofReal (√2 - 1) ∧ ENNReal.ofReal (√2 - 1) < 1 := by
  have tangent : closedBall (1 : ℂ) 1 ∩ closedBall (-1 : ℂ) 1 = {0} := by
    ext z
    constructor
    · rintro ⟨right, left⟩
      have rightSq := (sq_le_sq₀ dist_nonneg zero_le_one).mpr (mem_closedBall.mp right)
      have leftSq := (sq_le_sq₀ dist_nonneg zero_le_one).mpr (mem_closedBall.mp left)
      simp [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply] at rightSq leftSq
      have zero : ‖z‖ ^ 2 = 0 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact mem_singleton_iff.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp zero))
    rintro rfl
    simp [mem_closedBall]
  have rightLength : dist Complex.I 1 = √2 := by
    norm_num [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  have leftLength : dist Complex.I (-1) = √2 := by
    norm_num [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  have bounds : 1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨tangent, ?_, ?_, ?_, ?_⟩
  · rw [tangent, PointDistance, definition_2_2_1, infEDist_singleton, edist_dist]
    simp
  · rw [unitBallDistance _ _ (rightLength.symm ▸ bounds.1), rightLength]
  · rw [unitBallDistance _ _ (leftLength.symm ▸ bounds.1), leftLength]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  linarith [bounds.2]
abbrev TangentDiscsStrictIntersectionBound := example_2_4_2

theorem theorem_2_4_3 (x : X) (family : Set (Set X)) :
    (⨆ S ∈ family, PointDistance x S) ≤ PointDistance x (⋂₀ family) :=
  iSup₂_le fun _ member => infEDist_anti (sInter_subset_of_mem member)
abbrev IntersectionDistanceLowerBound := @theorem_2_4_3

theorem p045_l41 {x : X} (member : x ∈ S) : PointDistance x S = 0 :=
  infEDist_zero_of_mem member
abbrev MembersHaveZeroDistance := @p045_l41

end OSearcoid.MetricSpaces.Chapter02
