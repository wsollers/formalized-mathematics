import Vasudeva.MetricSpaces.Chapter06.Products
import Vasudeva.MetricSpaces.Chapter03.EquivalentMetrics
import Vasudeva.MetricSpaces.Chapter01.Cauchy

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Chapter01 Chapter03

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

theorem p209_l69 [Nonempty ι] (x y : ∀ i, X i) :
    dist x y = Finset.univ.sup' Finset.univ_nonempty (fun i => dist (x i) (y i)) :=
  le_antisymm (dist_pi_le_iff'.mpr fun i =>
    Finset.le_sup' (fun j => dist (x j) (y j)) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ => dist_le_pi_dist x y i)
abbrev MaximumOfFactorDistances := @p209_l69

theorem proposition_6_2_1 [∀ i, Nonempty (X i)] :
    definition_1_2_1 (dist : (∀ i, X i) → (∀ i, X i) → ℝ) :=
  metricDist _
abbrev MaximumProductMetricLaws := @proposition_6_2_1

abbrev definition_6_2_2 (X : ι → Type*) [∀ i, MetricSpace (X i)] :
    MetricSpace (∀ i, X i) := inferInstance
abbrev MaximumProductMetric := @definition_6_2_2

def sumDistance (x y : ∀ i, X i) := ∑ i, dist (x i) (y i)
def quadraticDistance (x y : ∀ i, X i) := Real.sqrt (∑ i, dist (x i) (y i) ^ 2)

theorem remark_6_2_3_i_sum [∀ i, Nonempty (X i)] :
    definition_1_2_1 (sumDistance (X := X)) := by
  have formula : sumDistance (X := X) = fun x y =>
      dist (WithLp.toLp 1 x : PiLp 1 X) (WithLp.toLp 1 y) := by
    funext x y
    rw [PiLp.dist_eq_sum (by norm_num)]
    simp [sumDistance]
  rw [formula]
  exact pullMetric fun _ _ equal => congrArg WithLp.ofLp equal
abbrev SumProductMetricLaws := @remark_6_2_3_i_sum

theorem remark_6_2_3_i_root [∀ i, Nonempty (X i)] :
    definition_1_2_1 (quadraticDistance (X := X)) := by
  have formula : quadraticDistance (X := X) = fun x y =>
      dist (WithLp.toLp 2 x : PiLp 2 X) (WithLp.toLp 2 y) := by
    funext x y
    rw [PiLp.dist_eq_sum (by norm_num)]
    simp [quadraticDistance, Real.sqrt_eq_rpow, Real.rpow_two]
  rw [formula]
  exact pullMetric fun _ _ equal => congrArg WithLp.ofLp equal
abbrev QuadraticProductMetricLaws := @remark_6_2_3_i_root

theorem p211_l04 (x y : ∀ i, X i) :
    dist x y ≤ quadraticDistance x y ∧ quadraticDistance x y ≤ sumDistance x y ∧
      sumDistance x y ≤ (Fintype.card ι : ℝ) * dist x y := by
  have summand (i : ι) : dist (x i) (y i) ≤ sumDistance x y :=
    Finset.single_le_sum (f := fun j => dist (x j) (y j))
      (fun _ _ => dist_nonneg) (Finset.mem_univ i)
  refine ⟨(dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => dist (x j) (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)),
    Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => dist_nonneg, ?_⟩, ?_⟩
  · calc
      _ ≤ ∑ i, dist (x i) (y i) * sumDistance x y :=
        Finset.sum_le_sum fun i _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (summand i) dist_nonneg
      _ = _ := by rw [← Finset.sum_mul, sq] <;> rfl
  · calc
      _ ≤ ∑ _i : ι, dist x y := Finset.sum_le_sum fun i _ => dist_le_pi_dist x y i
      _ = _ := by simp
abbrev CompareThreeProductDistances := @p211_l04

private lemma comparison [Nonempty ι] (d : (∀ i, X i) → (∀ i, X i) → ℝ)
    (bounds : ∀ x y, dist x y ≤ d x y ∧ d x y ≤ (Fintype.card ι : ℝ) * dist x y) :
    EquivalentMetrics dist d ∧ (∀ u, CauchyIn dist u ↔ CauchyIn d u) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x y,
      (dist x y < δ → d x y < ε) ∧ (d x y < δ → dist x y < ε)) := by
  have cardPos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have common (ε : ℝ) (positive : 0 < ε) : ∃ δ > 0, ∀ x y,
      (dist x y < δ → d x y < ε) ∧ (d x y < δ → dist x y < ε) := by
    refine ⟨min (ε / Fintype.card ι) ε, by positivity, fun x y => ⟨fun close => ?_, fun close =>
      (bounds x y).1.trans_lt (lt_min_iff.mp close).2⟩⟩
    exact (bounds x y).2.trans_lt ((lt_div_iff₀' cardPos).mp (lt_min_iff.mp close).1)
  refine ⟨fun u x => ⟨compareLimits cardPos (fun a b => (bounds a b).2),
    compareLimits (K := 1) one_pos (fun a b => by simpa using (bounds a b).1)⟩, ?_, common⟩
  intro u
  constructor
  · intro cauchy ε positive
    obtain ⟨δ, small, transfer⟩ := common ε positive
    obtain ⟨N, tail⟩ := cauchy δ small
    exact ⟨N, fun m hm n hn => (transfer _ _).1 (tail m hm n hn)⟩
  · intro cauchy ε positive
    obtain ⟨N, tail⟩ := cauchy ε positive
    exact ⟨N, fun m hm n hn => (bounds _ _).1.trans_lt (tail m hm n hn)⟩

private lemma boundsOfChoice {d : (∀ i, X i) → (∀ i, X i) → ℝ}
    (choice : d = sumDistance ∨ d = quadraticDistance) (x y : ∀ i, X i) :
    dist x y ≤ d x y ∧ d x y ≤ (Fintype.card ι : ℝ) * dist x y := by
  obtain ⟨lower, middle, upper⟩ := p211_l04 x y
  rcases choice with rfl | rfl
  · exact ⟨lower.trans middle, upper⟩
  · exact ⟨lower, middle.trans upper⟩

theorem remark_6_2_3_ii [Nonempty ι] :
    EquivalentMetrics dist (sumDistance (X := X)) ∧
    EquivalentMetrics dist (quadraticDistance (X := X)) :=
  ⟨(comparison (sumDistance (X := X)) (boundsOfChoice (.inl rfl))).1,
    (comparison (quadraticDistance (X := X)) (boundsOfChoice (.inr rfl))).1⟩
abbrev EquivalentFiniteProductMetrics := @remark_6_2_3_ii

def uniformFor {A B : Type*} (domain : A → A → ℝ) (target : B → B → ℝ) (f : A → B) :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, domain x y < δ → target (f x) (f y) < ε

theorem remark_6_2_3_iii [Nonempty ι] {d : (∀ i, X i) → (∀ i, X i) → ℝ}
    (choice : d = sumDistance ∨ d = quadraticDistance) {Z : Type*} [MetricSpace Z] :
    (∀ u, CauchyIn dist u ↔ CauchyIn d u) ∧
    (∀ f : Z → ∀ i, X i, UniformContinuous f ↔ uniformFor dist d f) ∧
    (∀ f : (∀ i, X i) → Z, UniformContinuous f ↔ uniformFor d dist f) := by
  obtain ⟨_, cauchy, transfer⟩ := comparison d (boundsOfChoice choice)
  refine ⟨cauchy, fun f => ?_, fun f => ?_⟩
  · rw [Metric.uniformContinuous_iff]
    constructor
    · intro uniform ε positive
      obtain ⟨δ, small, convertDist⟩ := transfer ε positive
      obtain ⟨r, radius, maps⟩ := uniform δ small
      exact ⟨r, radius, fun x y near => (convertDist _ _).1 (maps near)⟩
    · intro uniform ε positive
      obtain ⟨δ, small, maps⟩ := uniform ε positive
      exact ⟨δ, small, fun {x y} near => (boundsOfChoice choice _ _).1.trans_lt (maps x y near)⟩
  · rw [Metric.uniformContinuous_iff]
    constructor
    · intro uniform ε positive
      obtain ⟨δ, small, maps⟩ := uniform ε positive
      exact ⟨δ, small, fun x y near => maps ((boundsOfChoice choice x y).1.trans_lt near)⟩
    · intro uniform ε positive
      obtain ⟨δ, small, maps⟩ := uniform ε positive
      obtain ⟨r, radius, convertDist⟩ := transfer δ small
      exact ⟨r, radius, fun {x y} near => maps x y ((convertDist _ _).1 near)⟩
abbrev CauchyAndUniformMapInvariance := @remark_6_2_3_iii

end Vasudeva.MetricSpaces.Chapter06
