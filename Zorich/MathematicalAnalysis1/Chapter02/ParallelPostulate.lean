import Zorich.MathematicalAnalysis1.Chapter02.EuclideanModel
import Zorich.MathematicalAnalysis1.Chapter02.KleinDisk

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Tarski

namespace Tarski.Disk

variable {a b c : Point}

-- In normalized homogeneous coordinates B is a nonnegative linear
-- combination of A and C. Pair the combination with any fourth point.
private theorem weights (ha : a ∈ disk.points) (hb : b ∈ disk.points) (hc : c ∈ disk.points)
    (between : Bet a b c) (different : a ≠ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 < v ∧ ∀ d ∈ disk.points,
      hyperbolic b d = u*hyperbolic a d + v*hyperbolic c d := by
  obtain ⟨t, ⟨nonneg, bound⟩, rfl⟩ := between
  rcases nonneg.eq_or_lt with zero | positive
  · simp [← zero] at different
  refine ⟨(1-t)*scale a / scale (mix a c t), t*scale c / scale (mix a c t),
    div_nonneg (mul_nonneg (sub_nonneg.mpr bound) (scalePos ha).le) (scalePos hb).le,
    div_pos (mul_pos positive (scalePos hc)) (scalePos hb), ?_⟩
  intro d hd
  have identity : pairing (mix a c t) d = (1-t)*pairing a d + t*pairing c d := by
    simp only [pairing, mix]
    ring
  simp only [hyperbolic, identity]
  field_simp [(scalePos ha).ne', (scalePos hb).ne', (scalePos hc).ne', (scalePos hd).ne']

-- Pair successively with B, A and C. Eliminating the AC reading
-- gives a relation involving only AB, BC and the two weights.
private theorem equations (ha : a ∈ disk.points) (hb : b ∈ disk.points)
    (hc : c ∈ disk.points) {u v : ℝ}
    (formula : ∀ d ∈ disk.points, hyperbolic b d = u*hyperbolic a d + v*hyperbolic c d) :
    1 = u*hyperbolic a b + v*hyperbolic b c ∧
    v^2 * (hyperbolic b c ^ 2 - 1) = u^2 * (hyperbolic a b ^ 2 - 1) := by
  have unit := formula b hb
  rw [self hb, symmetric c b] at unit
  have first := formula a ha
  rw [symmetric b a, self ha, symmetric c a] at first
  have last := formula c hc
  rw [self hc] at last
  have difference : v*hyperbolic b c - u*hyperbolic a b = v^2-u^2 := by
    linear_combination v*last - u*first
  refine ⟨unit, sub_eq_zero.mp ?_⟩
  calc
    _ = (v*hyperbolic b c-u*hyperbolic a b)*(u*hyperbolic a b+v*hyperbolic b c)
        - (v^2-u^2) := by ring
    _ = 0 := by rw [difference, ← unit]; ring

private theorem uniqueWeights {u v x y m n : ℝ} (positive : 1 < m)
    (hu : 0 ≤ u) (hv : 0 < v) (hx : 0 ≤ x) (hy : 0 < y)
    (first : 1 = u*m+v*n ∧ v^2*(n^2-1) = u^2*(m^2-1))
    (second : 1 = x*m+y*n ∧ y^2*(n^2-1) = x^2*(m^2-1)) :
    u = x ∧ v = y := by
  have nonzero : m^2 - 1 ≠ 0 := by nlinarith
  have ratio : (u*y)^2 = (v*x)^2 := by
    apply mul_right_cancel₀ nonzero
    linear_combination v^2*second.2 - y^2*first.2
  have same : u*y = v*x := by
    nlinarith only [ratio, mul_nonneg hu hy.le, mul_nonneg hv.le hx]
  constructor
  · linear_combination u*second.1 - x*first.1 + n*same
  · linear_combination v*second.1 - y*first.1 - m*same

-- With congruent AB, BC the weights coincide. The readings AD, BD
-- now determine CD, since the coefficient of C is strictly positive.
private theorem five : FiveSegment disk := by
  intro a ha b hb c hc d hd a' ha' b' hb' c' hc' d' hd' ab bc ad bd first second different
  simp only [disk] at ab bc ad bd ⊢
  have larger := strict ha hb different
  have other : a' ≠ b' := by
    rintro rfl
    rw [ab, self ha'] at larger
    exact lt_irrefl _ larger
  obtain ⟨u, v, hu, hv, left⟩ := weights ha hb hc first different
  obtain ⟨x, y, hx, hy, right⟩ := weights ha' hb' hc' second other
  have relations := equations ha' hb' hc' right
  rw [← ab, ← bc] at relations
  obtain ⟨rfl, rfl⟩ := uniqueWeights larger hu hv hx hy (equations ha hb hc left) relations
  have value := left d hd
  rw [ad, bd, right d' hd'] at value
  exact mul_left_cancel₀ hv.ne' (add_left_cancel value.symm)

theorem neutral : Neutral disk where
  symmetry := fun a _ b _ => symmetric a b
  transfer := fun _ _ _ _ _ _ _ _ _ _ _ _ first second => first.symm.trans second
  identity := by
    intro a ha b hb c hc same
    by_contra different
    exact (strict ha hb different).ne' (same.trans (self hc))
  construction := construction
  five := five
  betweenIdentity := fun _ _ _ _ => Tarski.betweenIdentity
  pasch := innerPasch convex
  lower := ⟨(0, 0), by norm_num [disk, margin], (1/2, 0), by norm_num [disk, margin],
    (0, 1/2), by norm_num [disk, margin], noncollinear⟩
  upper := upper
  cuts := Tarski.cuts convex

-- Both diagonal rays in the disk lie strictly to the left of x = 3/4.
private theorem diagonal {x : Point} (inside : x ∈ disk.points)
    (same : x.2^2 = x.1^2) : x.1 < 3/4 := by
  change 0 < 1-x.1^2-x.2^2 at inside
  rw [same] at inside
  by_contra! far
  nlinarith

theorem failsParallel : ¬ ParallelPostulate disk := by
  intro parallel
  obtain ⟨x, hx, y, hy, upperRay, lowerRay, across⟩ :=
    parallel (0, 0) (by norm_num [disk, margin])
      (1/2, 1/2) (by norm_num [disk, margin]) (1/2, -1/2) (by norm_num [disk, margin])
      (1/2, 0) (by norm_num [disk, margin]) (3/4, 0) (by norm_num [disk, margin])
      ⟨2/3, by norm_num, by norm_num [mix]⟩ ⟨1/2, by norm_num, by norm_num [mix]⟩ (by norm_num)
  have left : x.1 < 3/4 := by
    apply diagonal hx
    obtain ⟨s, _, rfl⟩ := continueFrom upperRay (by norm_num)
    simp [beyond, mix]
  have right : y.1 < 3/4 := by
    apply diagonal hy
    obtain ⟨s, _, rfl⟩ := continueFrom lowerRay (by norm_num)
    simp only [beyond, mix]
    ring
  obtain ⟨t, bounds, same⟩ := across
  have first : (3/4 : ℝ) = (1-t)*x.1 + t*y.1 := congrArg Prod.fst same
  rcases bounds.1.eq_or_lt with zero | pos
  · rw [← zero] at first
    linarith
  linarith [mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr bounds.2),
    mul_lt_mul_of_pos_left right pos]

end Tarski.Disk

-- PDF 98:9–10. Models of the remaining axioms disagree on Tarski's
-- parallel postulate, so neither choice follows from those axioms.
theorem p098_l09 :
    (∃ P : Plane, Neutral P ∧ ParallelPostulate P) ∧
    (∃ P : Plane, Neutral P ∧ ¬ ParallelPostulate P) :=
  ⟨⟨flat, flatNeutral, flatParallel⟩, ⟨disk, Disk.neutral, Disk.failsParallel⟩⟩

abbrev ParallelPostulateIndependence := p098_l09

end
end Zorich.MathematicalAnalysis1.Chapter02
