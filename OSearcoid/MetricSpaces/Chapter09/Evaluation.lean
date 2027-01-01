import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import Mathlib.Topology.ContinuousMap.Bounded.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Bornology Chapter07
open scoped BoundedContinuousFunction
variable {D Y : Type*} [Nonempty D] [MetricSpace Y] {S : Set (BMap D Y)}

def boundedEvaluations (S : Set (BMap D Y)) :=
  ∃ evaluations : D → (S →ᵇ Y), (∀ x f, evaluations x f = p172_l15 S x f) ∧
    IsBounded (range evaluations)

theorem p303_l71 {h : BMap D Y} {r t : ℝ} (family : S ⊆ ball h r) (z : D)
    (values : range h.val ⊆ ball (h.val z) t) (x : D) (f : S) :
    dist (p172_l15 S x f) (h.val z) < r + t :=
  (dist_triangle _ (h.val x) _).trans_lt (add_lt_add
    ((evalGap f.val h x).trans_lt (mem_ball.mp (family f.property)))
    (mem_ball.mp (values (mem_range_self x))))
abbrev ACenterForFunctionsGivesACommonCenterForAllValues := @p303_l71

theorem p303_l76 {h : BMap D Y} {r t : ℝ} (family : S ⊆ ball h r) (z : D)
    (values : range h.val ⊆ ball (h.val z) t) (x y : D) (f g : S) :
    dist (p172_l15 S x f) (p172_l15 S y g) < 2*r + 2*t := by
  linarith [p303_l71 family z values x f, p303_l71 family z values y g,
    dist_triangle_right (p172_l15 S x f) (p172_l15 S y g) (h.val z)]
abbrev TheTwoCoverRadiiBoundEveryEvaluationGap := @p303_l76

theorem p303_l77 {h : BMap D Y} {r t : ℝ} (radius : 0 < r) (size : 0 < t)
    (family : S ⊆ ball h r) (z : D) (values : range h.val ⊆ ball (h.val z) t)
    {evaluations : D → (S →ᵇ Y)} (agree : ∀ x f, evaluations x f = p172_l15 S x f) :
    diam (range evaluations) ≤ 2*r + 2*t := by
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply (BoundedContinuousFunction.dist_le (C := 2*r + 2*t) (by positivity)).mpr
  intro f
  rw [agree, agree]
  exact (p303_l76 family z values x y f f).le
abbrev FunctionAndValueRadiiControlTheEvaluationDiameter := @p303_l77

theorem p303_l82_counterexample : IsBounded (∅ : Set (BMap D Y)) ∧
    ¬ Nonempty (↥(∅ : Set (BMap D Y))) :=
  ⟨isBounded_empty, by simp⟩
abbrev TheEmptyBoundedFamilyHasNoMemberToChoose := @p303_l82_counterexample

theorem exercise_9_10_forward (bounded : IsBounded S) : boundedEvaluations S := by
  obtain ⟨C, nonnegative, estimate⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : D, ∀ f g : S,
        dist (p172_l15 S x f) (p172_l15 S y g) ≤ C := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨h, _⟩
    · exact ⟨0, le_rfl, fun _ _ f => (notMem_empty _ f.property).elim⟩
    obtain ⟨r, radius, family⟩ := bounded.subset_ball_lt 0 h
    let z := Classical.arbitrary D
    obtain ⟨t, size, values⟩ := h.property.subset_ball_lt 0 (h.val z)
    exact ⟨2*r+2*t, by positivity, fun x y f g => (p303_l76 family z values x y f g).le⟩
  let evaluations : D → (S →ᵇ Y) := fun x =>
    BoundedContinuousFunction.mkOfBound
      ⟨p172_l15 S x, (asLipschitz (example_9_4_6 S x)).continuous⟩ C (estimate x x)
  refine ⟨evaluations, fun _ _ => rfl, Metric.isBounded_range_iff.mpr ⟨C, fun x y => ?_⟩⟩
  exact (BoundedContinuousFunction.dist_le nonnegative).mpr fun f => estimate x y f f
abbrev BoundedFamiliesGiveBoundedContinuousEvaluations := @exercise_9_10_forward

theorem p304_l03 {evaluations : D → (S →ᵇ Y)} {u : S →ᵇ Y} {p q : ℝ}
    (values : ∀ x f, evaluations x f = p172_l15 S x f)
    (family : range evaluations ⊆ ball u p) (h : S) (centered : range u ⊆ ball (u h) q)
    (x : D) (f : S) : dist (f.val.val x) (u h) < p+q := by
  change dist (p172_l15 S x f) (u h) < _
  rw [← values]
  exact (dist_triangle _ (u f) _).trans_lt (add_lt_add
    ((BoundedContinuousFunction.dist_coe_le_dist (f := evaluations x) (g := u) f).trans_lt
      (mem_ball.mp (family (mem_range_self x)))) (mem_ball.mp (centered (mem_range_self f))))
abbrev AnEvaluationCenterBoundsEveryOriginalFunctionValue := @p304_l03

theorem p304_l04 {evaluations : D → (S →ᵇ Y)} {u : S →ᵇ Y} {p q : ℝ}
    (values : ∀ x f, evaluations x f = p172_l15 S x f)
    (family : range evaluations ⊆ ball u p) (h : S) (centered : range u ⊆ ball (u h) q)
    (f g : S) : dist f.val g.val ≤ 2*p + 2*q := by
  apply ciSup_le
  intro x
  change dist (f.val.val x) (g.val.val x) ≤ _
  linarith [p304_l03 values family h centered x f, p304_l03 values family h centered x g,
    dist_triangle_right (f.val.val x) (g.val.val x) (u h)]
abbrev TwoEvaluationRadiiBoundTheFamilyInSupremumDistance := @p304_l04

theorem p304_l04_diameter {evaluations : D → (S →ᵇ Y)} {u : S →ᵇ Y} {p q : ℝ}
    (radius : 0 < p) (size : 0 < q) (values : ∀ x f, evaluations x f = p172_l15 S x f)
    (family : range evaluations ⊆ ball u p) (h : S) (centered : range u ⊆ ball (u h) q) :
    diam S ≤ 2*p + 2*q :=
  diam_le_of_forall_dist_le (by positivity) fun f first g second =>
    p304_l04 values family h centered ⟨f, first⟩ ⟨g, second⟩
abbrev EvaluationAndValueRadiiControlTheOriginalDiameter := @p304_l04_diameter

-- The empty family is treated first because of Errata OSearcoid-051.
theorem exercise_9_10_reverse (bounded : boundedEvaluations S) : IsBounded S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨h, member⟩
  · exact isBounded_empty
  obtain ⟨evaluations, values, controlled⟩ := bounded
  let u := evaluations (Classical.arbitrary D)
  let anchor : S := ⟨h, member⟩
  obtain ⟨p, family⟩ := (isBounded_iff_subset_ball u).mp controlled
  obtain ⟨q, centered⟩ := (isBounded_iff_subset_ball (u anchor)).mp u.isBounded_range
  exact Metric.isBounded_iff.mpr ⟨2*p + 2*q, fun ⦃f⦄ first ⦃g⦄ second =>
    p304_l04 values family anchor centered ⟨f, first⟩ ⟨g, second⟩⟩
abbrev BoundedContinuousEvaluationsForceABoundedFamily := @exercise_9_10_reverse

end OSearcoid.MetricSpaces.Chapter09
