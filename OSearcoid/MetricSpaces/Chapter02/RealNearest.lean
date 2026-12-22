import OSearcoid.MetricSpaces.Chapter02.Nearest
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter02

open Set Metric Chapter01
open scoped ENNReal

variable {Y : Type*} [MetricSpace Y] {line : ℝ → Y}

def nearParameters (line : ℝ → Y) (z : Y) (r : ℝ) : Set ℝ :=
  {t | dist z (line t) ≤ infDist z (range line) + r}

theorem p051_l07 (copy : Isometry line) (z : Y) {r : ℝ} (positive : 0 < r) :
    (nearParameters line z r).Nonempty ∧
    Diameter (nearParameters line z r) ≤ ↑(2 * (infDist z (range line) + r)) ∧
    IsLeast (nearParameters line z r) (sInf (nearParameters line z r)) ∧
    IsGreatest (nearParameters line z r) (sSup (nearParameters line z r)) := by
  obtain ⟨_, ⟨a, rfl⟩, close⟩ := (infDist_lt_iff (range_nonempty line)).mp
    (lt_add_of_pos_right (infDist z (range line)) positive)
  have inhabited : (nearParameters line z r).Nonempty := ⟨a, close.le⟩
  have width (x : ℝ) (left : x ∈ nearParameters line z r)
      (y : ℝ) (right : y ∈ nearParameters line z r) :
      dist x y ≤ 2 * (infDist z (range line) + r) := by
    rw [← copy.dist_eq x y, two_mul]
    exact (dist_triangle_left _ _ z).trans (add_le_add left right)
  have bounded : Bornology.IsBounded (nearParameters line z r) :=
    Metric.isBounded_iff.mpr ⟨_, fun x left y right => width x left y right⟩
  have closed : IsClosed (nearParameters line z r) :=
    isClosed_le (continuous_const.dist copy.continuous) continuous_const
  refine ⟨inhabited, iSup₂_le fun x hx => iSup₂_le fun y hy =>
    EReal.coe_le_coe_iff.mpr (width x hx y hy), ?_⟩
  exact ⟨⟨closed.csInf_mem inhabited bounded.bddBelow,
      fun _ member => csInf_le bounded.bddBelow member⟩,
    ⟨closed.csSup_mem inhabited bounded.bddAbove, fun _ member => le_csSup bounded.bddAbove member⟩⟩
abbrev RealLineApproximationSublevels := @p051_l07

theorem exercise_2_11 (leftEnd : ℝ → ℝ)
    (nested : ∀ r s : ℝ, 0 < r → r ≤ s → leftEnd s ≤ leftEnd r)
    (bounded : BddAbove (leftEnd '' Ioi 0)) :
    ∀ ε : ℝ, 0 < ε → sSup (leftEnd '' Ioo 0 (ε / 2)) = sSup (leftEnd '' Ioi 0) := by
  intro ε positive
  have included : leftEnd '' Ioo 0 (ε / 2) ⊆ leftEnd '' Ioi 0 :=
    image_mono Ioo_subset_Ioi_self
  have inhabited := (nonempty_Ioo.mpr (half_pos positive)).image leftEnd
  refine le_antisymm (csSup_le_csSup bounded inhabited included)
    (csSup_le (inhabited.mono included) ?_)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨r, hr, small⟩ := exists_between (lt_min (show 0 < s from hs) (half_pos positive))
  exact (nested r s hr (lt_min_iff.mp small).1.le).trans
    (le_csSup (bounded.mono included) ⟨r, ⟨hr, (lt_min_iff.mp small).2⟩, rfl⟩)
abbrev TruncatedSupremumIndependentOfTolerance := exercise_2_11

theorem theorem_2_8_4 (copy : Isometry line) (z : Y) : ∃ s, Nearest z (range line) s := by
  let leftEnd (r : ℝ) := sInf (nearParameters line z r)
  have minimum (r : ℝ) (positive : 0 < r) : IsLeast (nearParameters line z r) (leftEnd r) :=
    (p051_l07 copy z positive).2.2.1
  have nested (r s : ℝ) (positive : 0 < r) (order : r ≤ s) : leftEnd s ≤ leftEnd r :=
    (minimum s (positive.trans_le order)).2
      (le_trans (minimum r positive).1 (add_le_add le_rfl order))
  have above := (p051_l07 copy z zero_lt_one).2.2.2.2
  have bounded : BddAbove (leftEnd '' Ioi 0) := by
    refine ⟨sSup (nearParameters line z 1), ?_⟩
    rintro _ ⟨r, positive, rfl⟩
    rcases le_total r 1 with small | large
    · exact above (le_trans (minimum r positive).1 (add_le_add le_rfl small))
    exact (nested 1 r zero_lt_one large).trans (above (minimum 1 zero_lt_one).1)
  let w := sSup (leftEnd '' Ioi 0)
  refine ⟨line w, (nearest_range_iff line z w).mpr fun t => ?_⟩
  apply le_trans _ (infDist_le_dist_of_mem (s := range line) (mem_range_self t))
  by_contra! greater
  let ε := dist z (line w) - infDist z (range line)
  have positive : 0 < ε := sub_pos.mpr greater
  have approximation : w - ε / 2 < sSup (leftEnd '' Ioo 0 (ε / 2)) := by
    rw [exercise_2_11 leftEnd nested bounded ε positive]
    exact sub_lt_self w (half_pos positive)
  obtain ⟨_, ⟨r, ⟨hr, small⟩, rfl⟩, close⟩ :=
    exists_lt_of_lt_csSup ((nonempty_Ioo.mpr (half_pos positive)).image leftEnd) approximation
  have below : leftEnd r ≤ w := le_csSup bounded ⟨r, hr, rfl⟩
  have triangle := dist_triangle_right z (line w) (line (leftEnd r))
  rw [copy.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr below)] at triangle
  have near : dist z (line (leftEnd r)) ≤ infDist z (range line) + r := (minimum r hr).1
  dsimp only [ε] at small close
  linarith
abbrev IsometricRealLineHasNearestPoints := @theorem_2_8_4

private theorem isometryForMetric {Z : Type*} {d : Z → Z → ℝ} (metric : IsMetric d)
    (f : ℝ → Z) (preserves : ∀ u v : ℝ, d (f u) (f v) = |u - v|) :
    letI := metric.toSpace
    Isometry f := by
  letI := metric.toSpace
  exact isometry_iff_dist_eq.mpr preserves

theorem example_2_8_5 (a b : Euclidean 2) (direction : b ≠ 0)
    (d : Euclidean 2 → Euclidean 2 → ℝ) (metric : IsMetric d)
    (unitSpeed : ∀ u v : ℝ, d (a + u • b) (a + v • b) = |u - v|) :
    letI := metric.toSpace
    letI := @PseudoMetricSpace.toPseudoEMetricSpace _ metric.toSpace.toPseudoMetricSpace
    let line := fun t : ℝ => a + t • b
    Isometry line ∧ ∀ z, ∃ s, Nearest z (range line) s := by
  have copy := isometryForMetric metric (fun t : ℝ => a + t • b) unitSpeed
  exact ⟨copy, @theorem_2_8_4 _ metric.toSpace _ copy⟩
abbrev NearestOnUnitSpeedAffineLine := example_2_8_5

theorem p051_l36 : Isometry ((↑) : ℝ → ℂ) ∧
    ∀ x : ℝ, Nearest Complex.I (range ((↑) : ℝ → ℂ)) x ↔ x = 0 := by
  have square (x : ℝ) : dist Complex.I (x : ℂ) ^ 2 = x ^ 2 + 1 := by
    rw [dist_eq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  refine ⟨Complex.isometry_ofReal, fun x => ?_⟩
  rw [nearest_range_iff ((↑) : ℝ → ℂ) Complex.I x]
  constructor
  · intro least
    have bound := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (least 0)
    rw [square, square] at bound
    nlinarith
  rintro rfl y
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [square, square]
  nlinarith [sq_nonneg y]
abbrev EuclideanRealAxisUniqueNearest := p051_l36

def boxDistance (z w : ℂ) := max |z.re - w.re| |z.im - w.im|

theorem boxMetric : IsMetric boxDistance :=
  pullMetric (metricDist (ℝ × ℝ)) (fun z : ℂ => (z.re, z.im))
    (fun _ _ equality => Complex.ext (congrArg Prod.fst equality) (congrArg Prod.snd equality))

theorem example_2_8_6 :
    letI := boxMetric.toSpace
    letI := @PseudoMetricSpace.toPseudoEMetricSpace _ boxMetric.toSpace.toPseudoMetricSpace
    Isometry ((↑) : ℝ → ℂ) ∧ PointDistance Complex.I (range ((↑) : ℝ → ℂ)) = 1 ∧
    ∀ x : ℝ, Nearest Complex.I (range ((↑) : ℝ → ℂ)) x ↔ x ∈ Icc (-1 : ℝ) 1 := by
  letI := boxMetric.toSpace
  have formula (x : ℝ) : boxDistance Complex.I x = max |x| 1 := by
    simp [boxDistance]
  have gap : PointDistance Complex.I (range ((↑) : ℝ → ℂ)) = ENNReal.ofReal 1 := by
    refine pointDistance_of_bound (mem_range_self (f := ((↑) : ℝ → ℂ)) 0) ?_ ?_
    · change boxDistance Complex.I ((0 : ℝ) : ℂ) = 1
      rw [formula]
      norm_num
    rintro _ ⟨x, rfl⟩
    change 1 ≤ boxDistance Complex.I x
    rw [formula]; exact le_max_right _ _
  refine ⟨isometryForMetric boxMetric Complex.ofReal ?_, gap.trans ENNReal.ofReal_one, fun x => ?_⟩
  · intro x y
    simp [boxDistance, max_eq_left (abs_nonneg (x - y))]
  rw [nearest_range_iff Complex.ofReal Complex.I x]
  change (∀ y : ℝ, boxDistance Complex.I x ≤ boxDistance Complex.I y) ↔ _
  simp only [formula]
  constructor
  · intro least
    have atZero : max |(0 : ℝ)| 1 ≤ 1 := max_le (by simp) le_rfl
    exact abs_le.mp ((le_max_left _ _).trans ((least 0).trans atZero))
  intro inside y
  exact (max_le (abs_le.mpr inside) le_rfl).trans (le_max_right _ _)
abbrev SupMetricRealAxisNearestSegment := example_2_8_6

end OSearcoid.MetricSpaces.Chapter02
