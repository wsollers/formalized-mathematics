import Copson.MetricSpaces.Chapter06.Criteria
import Copson.MetricSpaces.Chapter04.Spaces
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Filter Topology Set Metric
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter06

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def p085_l13 (a b c d : ℝ) : Set Plane :=
  {point | point 0 ∈ Icc a b ∧ point 1 ∈ Icc c d}
abbrev Rectangle := p085_l13

theorem p085_l15 (a b c d : ℝ) : IsCompact (Rectangle a b c d) := by
  let box : Fin 2 → Set ℝ := ![Icc a b, Icc c d]
  let coordinates := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have equality : Rectangle a b c d = coordinates ⁻¹' univ.pi box := by
    ext point
    change (point 0 ∈ Icc a b ∧ point 1 ∈ Icc c d) ↔ ∀ i ∈ (univ : Set (Fin 2)), point i ∈ box i
    constructor
    · intro both i _
      fin_cases i
      · exact both.1
      · exact both.2
    · intro coordinatesInBox
      exact ⟨coordinatesInBox 0 (mem_univ _), coordinatesInBox 1 (mem_univ _)⟩
  rw [equality, coordinates.isCompact_preimage]
  exact isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
abbrev CompactEuclideanRectangle := p085_l15

theorem p085_l15_b {a b c d : ℝ} {A : Set Plane} (infinite : A.Infinite)
    (inside : A ⊆ Rectangle a b c d) :
    ∃ point ∈ Rectangle a b c d, AccPt point (𝓟 A) :=
  infinite.exists_accPt_of_subset_isCompact (p085_l15 a b c d) inside
abbrev RectangleBolzanoWeierstrass := @p085_l15_b

section Pair
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p085_l18 [CompactSpace X] [CompactSpace Y] :
    CompactSpace (WithLp 2 (X × Y)) ∧
      ∀ x y : X × Y, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
        Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) :=
  ⟨(WithLp.homeomorphProd 2 X Y).symm.compactSpace, (Chapter04.p061_l29 X Y).2⟩
abbrev CompactQuadraticProduct := @p085_l18

theorem p085_l24 [CompactSpace X] [CompactSpace Y] (left : ℕ → X) (right : ℕ → Y) :
    ∃ x y, ∃ first second : ℕ → ℕ, StrictMono first ∧ StrictMono second ∧
      (∀ n, n ≤ first n ∧ first n ≤ first (second n)) ∧
      Tendsto (left ∘ first) atTop (𝓝 x) ∧
      Tendsto (left ∘ first ∘ second) atTop (𝓝 x) ∧
      Tendsto (right ∘ first ∘ second) atTop (𝓝 y) ∧
      Tendsto (fun n => WithLp.toLp 2 (left (first (second n)), right (first (second n))))
        atTop (𝓝 (WithLp.toLp 2 (x, y))) := by
  obtain ⟨x, first, grows, converges⟩ := CompactSpace.tendsto_subseq left
  obtain ⟨y, second, refines, other⟩ := CompactSpace.tendsto_subseq (right ∘ first)
  have selected := converges.comp refines.tendsto_atTop
  exact ⟨x, y, first, second, grows, refines,
    fun n => ⟨grows.id_le n, grows.monotone (refines.id_le n)⟩, converges, selected, other,
    ((WithLp.homeomorphProd 2 X Y).symm.continuous.tendsto (x,y)).comp
      (selected.prodMk_nhds other)⟩
abbrev CommonSubsequenceInBothFactors := @p085_l24

theorem p085_l29 {x x' : X} {y y' : Y} {ε : ℝ} (positive : 0 < ε)
    (left : dist x x' < ε / Real.sqrt 2) (right : dist y y' < ε / Real.sqrt 2) :
    dist (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (x',y')) ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 ∧ dist x x' ^ 2 + dist y y' ^ 2 < ε ^ 2 := by
  constructor
  · rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change ((dist x x' ^ (2 : ℝ≥0∞).toReal + dist y y' ^ (2 : ℝ≥0∞).toReal) ^
      (1 / (2 : ℝ≥0∞).toReal)) ^ 2 = _
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)]
  · have bound {r : ℝ} (nonnegative : 0 ≤ r) (small : r < ε / Real.sqrt 2) : r ^ 2 < ε ^ 2 / 2 := by
      have squared := (sq_lt_sq₀ nonnegative (by positivity)).mpr small
      rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at squared
    linarith [bound dist_nonneg left, bound dist_nonneg right]
abbrev QuadraticProductErrorBound := @p085_l29

theorem p085_l29_b {left : ℕ → X} {right : ℕ → Y} {x : X} {y : Y}
    (first : Tendsto left atTop (𝓝 x)) (second : Tendsto right atTop (𝓝 y))
    {ε : ℝ} (positive : 0 < ε) :
    ∃ startLeft startRight : ℕ,
      (∀ n > startLeft, dist (left n) x < ε / Real.sqrt 2) ∧
      (∀ n > startRight, dist (right n) y < ε / Real.sqrt 2) ∧
      ∀ n > max startLeft startRight,
        dist (WithLp.toLp 2 (left n, right n)) (WithLp.toLp 2 (x,y)) < ε := by
  have tolerance : 0 < ε / Real.sqrt 2 := by positivity
  obtain ⟨startLeft, closeLeft⟩ := (Chapter04.p052_l06 _ _).mp first _ tolerance
  obtain ⟨startRight, closeRight⟩ := (Chapter04.p052_l06 _ _).mp second _ tolerance
  refine ⟨startLeft, startRight, fun n late => (closeLeft n late.le).2,
    fun n late => (closeRight n late.le).2, ?_⟩
  intro n late
  obtain ⟨formula, small⟩ := p085_l29 positive
    (closeLeft n ((le_max_left _ _).trans late.le)).2
    (closeRight n ((le_max_right _ _).trans late.le)).2
  exact (sq_lt_sq₀ dist_nonneg positive.le).mp (formula.trans_lt small)
abbrev JointTailAtMaximumThreshold := @p085_l29_b

end Pair

section FiniteProducts
variable {n : ℕ} (spaces : Fin n → Type*) [∀ i, MetricSpace (spaces i)]

theorem p086_l05 [∀ i, CompactSpace (spaces i)] :
    CompactSpace (PiLp 2 spaces) ∧ ∀ x y : PiLp 2 spaces,
      dist x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) := by
  refine ⟨(PiLp.homeomorph 2 spaces).symm.compactSpace, fun x y => ?_⟩
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
abbrev CompactFiniteQuadraticProduct := @p086_l05

theorem p086_l09 [∀ i, CompactSpace (spaces i)] :
    CompactSpace (PiLp 1 spaces) ∧ ∀ x y : PiLp 1 spaces, dist x y = ∑ i, dist (x i) (y i) := by
  refine ⟨(PiLp.homeomorph 1 spaces).symm.compactSpace, fun x y => ?_⟩
  rw [PiLp.dist_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp
abbrev CompactFiniteSumProduct := @p086_l09

theorem p086_l12 [∀ i, CompactSpace (spaces i)] :
    CompactSpace (PiLp ∞ spaces) ∧ ∀ x y : PiLp ∞ spaces, dist x y = ⨆ i, dist (x i) (y i) :=
  ⟨(PiLp.homeomorph ∞ spaces).symm.compactSpace, PiLp.dist_eq_iSup⟩
abbrev CompactFiniteMaximumProduct := @p086_l12

theorem p086_l13 (U : Set (∀ i, spaces i)) :
    (IsOpen ((PiLp.homeomorph 2 spaces) ⁻¹' U) ↔ IsOpen U) ∧
    (IsOpen ((PiLp.homeomorph 1 spaces) ⁻¹' U) ↔ IsOpen U) ∧
    (IsOpen ((PiLp.homeomorph ∞ spaces) ⁻¹' U) ↔ IsOpen U) :=
  ⟨(PiLp.homeomorph 2 spaces).isOpen_preimage, (PiLp.homeomorph 1 spaces).isOpen_preimage,
    (PiLp.homeomorph ∞ spaces).isOpen_preimage⟩
abbrev ThreeProductMetricsSameOpenSets := @p086_l13

end FiniteProducts

theorem p086_l15 : ¬ CompactSpace ℝ := not_compactSpace_iff.mpr inferInstance
abbrev RealLineNotCompact := p086_l15

theorem p086_l16 : ¬ Bornology.IsBounded (univ : Set ℝ) := NormedSpace.unbounded_univ ℝ ℝ
abbrev RealLineUnbounded := p086_l16

def p086_l17 (n : ℤ) := Ioo ((n : ℝ) - 1) (n + 1)
abbrev IntegerWindow := p086_l17

theorem p086_l19 : OpenCover IntegerWindow := by
  refine ⟨fun _ => isOpen_Ioo, fun x _ => mem_iUnion.mpr ⟨⌊x⌋, ?_⟩⟩
  exact ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩
abbrev IntegerWindowsCover := p086_l19

theorem p086_l20 (chosen : Finset ℤ) : ¬ univ ⊆ ⋃ n ∈ chosen, IntegerWindow n := by
  obtain ⟨bound, upper⟩ := chosen.finite_toSet.bddAbove
  intro covers
  obtain ⟨n, member, inside⟩ := mem_iUnion₂.mp (covers (mem_univ ((bound : ℝ) + 1)))
  have le : (n : ℝ) ≤ bound := by exact_mod_cast (show n ≤ bound from upper member)
  exact inside.2.not_ge (add_le_add le le_rfl)
abbrev NoFiniteIntegerWindowCover := p086_l20

theorem p086_l20_b (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc
abbrev CompactRealSegment := p086_l20_b

theorem p086_l22 {A : Set ℝ} (bounded : Bornology.IsBounded A) (closed : IsClosed A) :
    (∃ a b, A ⊆ Icc a b) ∧ IsCompact A := by
  obtain ⟨radius, inside⟩ := bounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at inside
  exact ⟨⟨_, _, inside⟩, isCompact_Icc.of_isClosed_subset closed inside⟩
abbrev BoundedClosedLineSetInSegment := @p086_l22

theorem p086_l25 : ¬ CompactSpace Plane := not_compactSpace_iff.mpr inferInstance
abbrev EuclideanPlaneNotCompact := p086_l25

theorem p086_l27 {A : Set Plane} (bounded : Bornology.IsBounded A) (closed : IsClosed A) :
    IsCompact A := Metric.isCompact_of_isClosed_isBounded closed bounded
abbrev ClosedBoundedPlaneSetCompact := @p086_l27

theorem p086_l28 {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (bounded : Bornology.IsBounded A) (closed : IsClosed A) :
    IsCompact A := Metric.isCompact_of_isClosed_isBounded closed bounded
abbrev ClosedBoundedEuclideanSetCompact := @p086_l28

theorem p086_l29 {A : Set ℂ} (bounded : Bornology.IsBounded A) (closed : IsClosed A) :
    IsCompact A := Metric.isCompact_of_isClosed_isBounded closed bounded
abbrev ClosedBoundedComplexSetCompact := @p086_l29

end Copson.MetricSpaces.Chapter06
