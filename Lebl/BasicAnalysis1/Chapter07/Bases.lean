import Lebl.BasicAnalysis1.Chapter07.Boundary

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric
variable {X : Type*}

def Opens (d : X → X → ℝ) (s : Set X) :=
  ∀ x ∈ s, ∃ r > 0, ∀ y, d y x < r → y ∈ s

theorem exercise_7_2_9 {d e : X → X → ℝ} (_ : definition_7_1_1 d) (_ : definition_7_1_1 e)
    {a b : ℝ} (p : 0 < a) (q : 0 < b) (k : ∀ x y, a*d x y ≤ e x y ∧ e x y ≤ b*d x y)
    (s : Set X) : Opens d s ↔ Opens e s := by
  constructor <;> intro h x hx <;> obtain ⟨r,t,m⟩ := h x hx
  · exact ⟨a*r,mul_pos p t,fun y i => m y
      (lt_of_mul_lt_mul_left (lt_of_le_of_lt (k y x).1 i) p.le)⟩
  · exact ⟨r/b,div_pos t q,fun y i => m y
      (lt_of_le_of_lt (k y x).2 (by rw [mul_comm]; exact (lt_div_iff₀ q).1 i))⟩
abbrev ComparableMetricsAgree := @exercise_7_2_9 -- 272:24-26 Positive two-sided metric comparisons give the same open sets.

variable [MetricSpace X]

theorem exercise_7_2_16_corrected [Nonempty X] :
    ∃ d : X → X → ℝ, definition_7_1_1 d ∧ (∃ x r, ∀ y, d x y ≤ r) ∧
    ∀ s, IsOpen s ↔ Opens d s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨_,(compressed X).1,⟨x,1,fun y => ((compressed X).2 x y).le⟩,fun s => ?_⟩
  rw [Metric.isOpen_iff]
  constructor
  · intro h y i
    obtain ⟨r,p,k⟩ := h y i
    exact ⟨shrink r,by unfold shrink; positivity,fun z e => k (show dist z y < r from
      lt_of_not_ge fun l => e.not_ge (p256_l39.1.monotoneOn p.le dist_nonneg l))⟩
  · intro h y i
    obtain ⟨r,p,k⟩ := h y i
    refine ⟨r,p,fun z e => k z (lt_of_le_of_lt ?_ e)⟩
    exact div_le_self dist_nonneg (by linarith [dist_nonneg (x := z) (y := y)])
abbrev EquivalentBoundedMetric := @exercise_7_2_16_corrected -- 273:5-6 Compression preserves the topology and supplies a center bound in every nonempty space.

theorem exercise_7_2_16_counterexample :
    ¬∃ d : Empty → Empty → ℝ, definition_7_1_1 d ∧ ∃ x r, ∀ y, d x y ≤ r :=
  fun ⟨_,_,x,_⟩ => nomatch x
abbrev EmptyMetricCannotBeCentered := exercise_7_2_16_counterexample -- 273:5-6 No equivalent metric can supply a center on the empty type.

theorem exercise_7_2_17_a (x : X) :
    (∃ r > 0, ball x r = {x}) ∨ ∀ r > 0, (ball x r).Infinite := by
  by_cases o : IsOpen {x}
  · obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp o x rfl
    exact .inl ⟨r,p,Subset.antisymm k (singleton_subset_iff.mpr (mem_ball_self p))⟩
  · exact .inr fun r p k => o (isOpen_singleton_of_finite_mem_nhds x (ball_mem_nhds x p) k)
abbrev IsolatedOrInfiniteBalls := @exercise_7_2_17_a -- 273:7-9 Either one ball isolates the center or every ball is infinite.

theorem exercise_7_2_17_b : Infinite ℕ ∧ ∀ x : ℕ, ∀ r > 0, (ball x r).Finite := by
  refine ⟨inferInstance,fun x r _ => Set.Finite.subset ?_ ball_subset_closedBall⟩
  rw [Nat.closedBall_eq_Icc]; exact finite_Icc _ _
abbrev InfiniteLocallyFiniteExample := exercise_7_2_17_b -- 273:10-11 All finite-radius balls on the infinite counting space are finite.

theorem exercise_7_2_17_c (x : ℚ) (r : ℝ) (p : 0 < r) :
    (ball x r).Countable ∧ (ball x r).Infinite :=
  ⟨to_countable _,infinite_of_mem_nhds x (ball_mem_nhds x p)⟩
abbrev CountablyInfiniteRationalBalls := exercise_7_2_17_c -- 273:12-13 Positive-radius rational balls are countably infinite.

theorem exercise_7_2_17_d [Uncountable X] : ∃ x : X, ∃ r > 0, ¬(ball x r).Countable := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  by_contra! k
  have v : (univ : Set X).Countable := by
    apply (countable_iUnion (fun n : ℕ => k x (n+1) (by positivity))).mono
    intro y _
    obtain ⟨n,h⟩ := exists_nat_gt (dist y x)
    exact mem_iUnion.mpr ⟨n,by rw [mem_ball]; linarith⟩
  exact not_countable_univ v
abbrev SomeUncountableBall := @exercise_7_2_17_d -- 273:14-14 A countable exhaustion forces at least one uncountable ball.

theorem exercise_7_2_18 {n : ℕ} (s : Set (E n)) : IsOpen s ↔
    ∀ x ∈ s, ∃ r > (0:ℝ), {y : E n | ∀ i, y i ∈ Ioo (x i-r) (x i+r)} ⊆ s := by
  let e : E n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 _
  have a (x y : E n) {r : ℝ} (p : 0 < r) :
      e y ∈ ball (e x) r ↔ ∀ i, y i ∈ Ioo (x i-r) (x i+r) := by
    rw [mem_ball,dist_pi_lt_iff p]
    exact forall_congr' fun i => show y i ∈ ball (x i) r ↔ _ by rw [(example_7_2_2 ..).1]
  rw [← e.symm.isOpen_preimage,Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r,p,k⟩ := h (e x) (by simpa)
    exact ⟨r,p,fun y hy => by simpa using k ((a x y p).mpr hy)⟩
  · intro h x hx
    obtain ⟨r,p,k⟩ := h (e.symm x) hx
    exact ⟨r,p,fun y hy => k ((a (e.symm x) (e.symm y) p).mp (by simpa))⟩
abbrev CoordinateBoxBasis := @exercise_7_2_18 -- 273:15-18 Open centered coordinate boxes detect precisely Euclidean openness.

end Lebl.BasicAnalysis1.Chapter07
