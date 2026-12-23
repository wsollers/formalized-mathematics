import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.MetricSpace.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set

variable {X : Type*} {d : X → X → ℝ}

-- PDF 18:17, printed p. 1. The second argument is repeated in print.
def definition_9_1_1_printed (d : X → X → ℝ) :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y y) ∧
    ∀ x y z, d x z ≤ d x y + d y z

theorem p018_l17_obstruction :
    (∀ {X : Type*} (d : X → X → ℝ), definition_9_1_1_printed d → Subsingleton X) ∧
    ¬ definition_9_1_1_printed (fun x y : ℝ => |y - x|) := by
  constructor
  · intro X d axioms
    refine ⟨fun x y => (axioms.1 x y).mp ?_⟩
    exact (axioms.2.1 x y).trans ((axioms.1 y y).mpr rfl)
  · intro axioms
    have same := axioms.2.1 0 1
    norm_num at same

-- PDF 18:9–24, printed p. 1. Nonnegativity is a consequence of these
-- three axioms. Keeping d explicit allows several metrics on one set.
structure definition_9_1_1 (d : X → X → ℝ) : Prop where
  zero : ∀ x y, d x y = 0 ↔ x = y
  symmetry : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

-- PDF 18:25–28. Return to x in the triangle inequality.
theorem p018_l25 (metric : definition_9_1_1 d) (x y : X) : 0 ≤ d x y := by
  have roundTrip := metric.triangle x y x
  rw [(metric.zero x x).mpr rfl, metric.symmetry y x] at roundTrip
  linarith

-- Use the distance itself to induce the topology, uniformity and bornology.
@[implicit_reducible]
def definition_9_1_1.toMetricSpace (metric : definition_9_1_1 d) : MetricSpace X where
  dist := d
  dist_self x := (metric.zero x x).mpr rfl
  dist_comm := metric.symmetry
  dist_triangle := metric.triangle
  eq_of_dist_eq_zero := (metric.zero _ _).mp

theorem definition_9_1_1.ofMetricSpace [MetricSpace X] :
    definition_9_1_1 (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩

-- PDF 19:4–5, printed p. 2.
theorem example_9_1_1 : definition_9_1_1 (fun x y : ℝ => |y - x|) := by
  refine ⟨fun x y => by rw [abs_eq_zero, sub_eq_zero, eq_comm], fun x y => abs_sub_comm _ _, ?_⟩
  intro x y z
  rw [add_comm]
  exact abs_sub_le z y x

-- PDF 19:6–8. The same discrete rule works on any carrier.
theorem example_9_1_2 (X : Type*) [DecidableEq X] :
    definition_9_1_1 (fun x y : X => if x = y then 0 else 1) := by
  refine ⟨fun x y => by simp, fun x y => by simp [eq_comm], ?_⟩
  intro x y z
  by_cases first : x = y
  · subst y
    simp
  by_cases second : y = z
  · subst z
    simp
  simp only [if_neg first, if_neg second]
  split <;> norm_num

variable {f : ℝ → ℝ}

-- PDF 19:16–20. A falling secant would force the graph below zero
-- sufficiently far to the right. Strict concavity then excludes flat secants.
theorem p019_l16 (nonnegative : ∀ t, 0 ≤ t → 0 ≤ f t)
    (concave : StrictConcaveOn ℝ (Ici 0) f) :
    StrictMonoOn f (Ici 0) := by
  have increasing (x y) (hx : 0 ≤ x) (xy : x < y) : f x ≤ f y := by
    by_contra! falling
    have hy := hx.trans xy.le
    let slope := (f x - f y) / (y - x)
    have positive : 0 < slope := div_pos (sub_pos.mpr falling) (sub_pos.mpr xy)
    let length := (f y + 1) / slope
    have long : 0 < length := div_pos (by linarith [nonnegative y hy]) positive
    have bound := concave.slope_anti_adjacent (show x ∈ Ici 0 from hx)
      (show y + length ∈ Ici 0 from add_nonneg hy long.le) xy (lt_add_of_pos_right _ long)
    rw [add_sub_cancel_left, div_lt_iff₀ long] at bound
    have value : (f y - f x) / (y - x) * length = -(f y + 1) := by
      rw [← neg_sub, neg_div]
      change -slope * ((f y + 1) / slope) = _
      rw [neg_mul, mul_div_cancel₀ _ positive.ne']
    linarith [nonnegative (y + length) (add_nonneg hy long.le)]
  intro x hx y hy xy
  have bound := concave.slope_anti_adjacent hx
    (mem_Ici.mpr (add_nonneg (mem_Ici.mp hy) zero_le_one)) xy (lt_add_one _)
  have up := increasing y (y + 1) hy (lt_add_one _)
  have positive := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr up)
    (sub_nonneg.mpr (lt_add_one y).le)) bound
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr xy)).mp positive)

-- Each of a and b lies strictly above the chord from zero to a+b.
theorem p019_l18 (zero : f 0 = 0) (concave : StrictConcaveOn ℝ (Ici 0) f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : f (a + b) - f b < f a - f 0 := by
  have chord (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      u * f (u + v) < (u + v) * f u := by
    have bound := concave.slope_anti_adjacent (self_mem_Ici (a := (0 : ℝ)))
      (show u + v ∈ Ici 0 from add_nonneg hu.le hv.le) hu (lt_add_of_pos_right _ hv)
    rw [add_sub_cancel_left, zero, sub_zero, sub_zero, div_lt_div_iff₀ hv hu] at bound
    linarith
  have other := chord b a hb ha
  rw [add_comm b a] at other
  rw [zero]
  apply lt_of_mul_lt_mul_left _ (add_pos ha hb).le
  linarith [chord a b ha hb]

-- PDF 19:9–20, formula (9.2).
theorem p019_l09 (nonnegative : ∀ t, 0 ≤ t → 0 ≤ f t) (zero : f 0 = 0)
    (concave : StrictConcaveOn ℝ (Ici 0) f) :
    definition_9_1_1 (fun x y : ℝ => f |x - y|) := by
  have increasing := p019_l16 nonnegative concave
  refine ⟨?_, fun x y => by rw [abs_sub_comm], ?_⟩
  · intro x y
    constructor
    · intro same
      have distance := increasing.injOn (mem_Ici.mpr (abs_nonneg (x - y)))
        self_mem_Ici (same.trans zero.symm)
      exact sub_eq_zero.mp (abs_eq_zero.mp distance)
    · rintro rfl
      simp [zero]
  · intro x y z
    refine (increasing.monotoneOn (mem_Ici.mpr (abs_nonneg _))
      (mem_Ici.mpr (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (abs_sub_le x y z)).trans ?_
    rcases (abs_nonneg (x - y)).eq_or_lt with same | first
    · simp [← same, zero]
    rcases (abs_nonneg (y - z)).eq_or_lt with same | second
    · simp [← same, zero]
    linarith [p019_l18 zero concave first second]

-- PDF 19:21–25. The second profile has secant slope 1/((1+u)(1+v)).
theorem p019_l21 :
    definition_9_1_1 (fun x y : ℝ => √|x - y|) ∧
    definition_9_1_1 (fun x y : ℝ => |x - y| / (1 + |x - y|)) ∧
    ∀ x y : ℝ, |x - y| / (1 + |x - y|) < 1 := by
  refine ⟨p019_l09 (fun _ _ => Real.sqrt_nonneg _) Real.sqrt_zero Real.strictConcaveOn_sqrt,
    p019_l09 (f := fun t => t / (1 + t)) (fun _ h => by positivity) (by norm_num) ?_, ?_⟩
  · have secant (u v : ℝ) (hu : 0 ≤ u) (uv : u < v) :
        (v / (1 + v) - u / (1 + u)) / (v - u) = 1 / ((1 + u) * (1 + v)) := by
      have hv := hu.trans uv.le
      have gap := sub_pos.mpr uv
      field_simp
      ring
    apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ici _)
    intro x y z hx _ xy yz
    have hy := (show 0 ≤ x from hx).trans xy.le
    rw [secant x y hx xy, secant y z hy yz]
    apply one_div_lt_one_div_of_lt (mul_pos (by change 0 ≤ x at hx; positivity) (by positivity))
    rw [mul_comm (1 + y)]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  · intro x y
    exact (div_lt_one (by positivity)).mpr (by linarith)

abbrev PrintedMetricAxioms := @definition_9_1_1_printed
abbrev RepeatedPointCollapsesSpace := @p018_l17_obstruction
abbrev MetricAxioms := @definition_9_1_1
abbrev DistanceNonnegative := @p018_l25
abbrev RealLineMetric := @example_9_1_1
abbrev DiscreteMetric := @example_9_1_2
abbrev IncreasingDistanceProfile := @p019_l16
abbrev StrictDistanceIncrement := @p019_l18
abbrev ConcaveDistanceMetric := @p019_l09
abbrev SquareRootAndBoundedMetrics := @p019_l21

end
end Zorich.MathematicalAnalysis2.Chapter09
