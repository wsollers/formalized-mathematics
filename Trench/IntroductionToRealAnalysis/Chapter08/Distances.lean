import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
open scoped Classical
variable {X : Type*}

def definition_8_1_1 (d : X → X → ℝ) : Prop :=
  Nonempty X ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

abbrev MetricLaws := @definition_8_1_1

lemma standard [MetricSpace X] [Nonempty X] : MetricLaws (dist : X → X → ℝ) :=
  ⟨inferInstance, fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩

abbrev p528_l18 := @dist_le_range_sum_dist
abbrev PolygonBound := @p528_l18

theorem example_8_1_1 : MetricLaws (fun x y : ℝ => |x - y|) := by
  rw [show (fun x y : ℝ => |x-y|) = dist by funext x y; exact (Real.dist_eq x y).symm]
  exact standard

abbrev RealLineMetric := example_8_1_1

theorem p528_l26_counterexample : ¬ ∀ u v w : ℝ, |u-v| ≤ |u-w| + |w-u| := by
  intro h
  have := h 0 1 0
  norm_num at this

abbrev RepeatedLegFails := p528_l26_counterexample

theorem p528_l26_corrected (u v w : ℝ) : |u-v| ≤ |u-w| + |w-v| :=
  example_8_1_1.2.2.2.2 u w v

abbrev RealTriangle := p528_l26_corrected

theorem exercise_8_1_1 [Nonempty X] (d : X → X → ℝ) :
    MetricLaws d ↔ (∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y z, d x y ≤ d z x + d z y := by
  constructor
  · rintro ⟨_,_,h,s,t⟩
    exact ⟨h,fun x y z => by rw [s z x]; exact t x z y⟩
  rintro ⟨h,t⟩
  have l (x y : X) : d x y ≤ d y x := by
    simpa only [(h y y).2 rfl,add_zero] using t x y y
  refine ⟨inferInstance,?_,h,fun x y => le_antisymm (l x y) (l y x),?_⟩
  · intro x y
    linarith [t y y x,(h y y).2 rfl]
  intro x y z
  exact (t x z y).trans (add_le_add (l y x) le_rfl)

abbrev TwoConditionMetricCriterion := @exercise_8_1_1

theorem exercise_8_1_2 [MetricSpace X] (x y u v : X) :
    |dist x y - dist u v| ≤ dist x u + dist v y := by
  rw [abs_le]
  constructor <;> linarith [dist_triangle x u y,dist_triangle u v y,dist_triangle u x y,
    dist_triangle u y v,dist_comm u x,dist_comm y v]

abbrev FourPointEstimate := @exercise_8_1_2

def disc (x y : X) : ℝ := if x = y then 0 else 1

theorem example_8_1_2 [Nonempty X] : MetricLaws (disc : X → X → ℝ) := by
  rw [exercise_8_1_1]
  refine ⟨by simp [disc],?_⟩
  intro x y z
  by_cases h : z = x
  · subst z; simp [disc]
  by_cases g : z = y
  · subst z; simp [disc,Ne.symm h,h]
  simp only [disc,if_neg h,if_neg g]; split <;> norm_num

abbrev DiscreteDistance := @example_8_1_2
abbrev exercise_8_1_5 := @example_8_1_2
abbrev UnitJumpMetric := @exercise_8_1_5

def asMetric {d : X → X → ℝ} (h : MetricLaws d) : MetricSpace X where
  dist := d
  dist_self := fun x => (h.2.2.1 x x).2 rfl
  dist_comm := h.2.2.2.1
  dist_triangle := h.2.2.2.2
  eq_of_dist_eq_zero := (h.2.2.1 _ _).1

theorem p529_l10 [Nonempty X] : Nonempty (MetricSpace X) :=
  ⟨asMetric (example_8_1_2 (X := X))⟩
abbrev MetrizableUnderlyingSet := @p529_l10

theorem exercise_8_1_3_b [Nontrivial X] : Set.Infinite {d : X → X → ℝ | MetricLaws d} := by
  let f (n : ℕ) (x y : X) := ((n : ℝ)+1)*disc x y
  obtain ⟨a,b,h⟩ := exists_pair_ne X
  have inj : Function.Injective f := by
    intro n m e
    have k := congrFun (congrFun e a) b
    simpa [f,disc,h] using k
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  change MetricLaws (f n)
  rw [exercise_8_1_1]
  have k := (exercise_8_1_1 (disc : X → X → ℝ)).1 example_8_1_2
  have hn : 0 < (n : ℝ)+1 := by positivity
  constructor
  · simp [f,hn.ne',k.1]
  intro x y z
  unfold f
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (k.2 x y z) hn.le

abbrev InfinitelyManyScaledMetrics := @exercise_8_1_3_b

def squash (r : ℝ) := r / (1+r)

lemma squash_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squash a < squash b ↔ a < b := by
  rw [squash,squash,div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

lemma squash_bounds {a : ℝ} (ha : 0 ≤ a) : 0 ≤ squash a ∧ squash a ≤ 1 :=
  ⟨div_nonneg ha (by positivity), (div_le_one (by positivity : 0 < 1+a)).2 (by linarith)⟩

lemma squash_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squash (a+b) ≤ squash a + squash b := by
  unfold squash
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha (by positivity) (by linarith))
    (div_le_div_of_nonneg_left hb (by positivity) (by linarith))

theorem exercise_8_1_3_a [MetricSpace X] [Nonempty X] :
    MetricLaws (fun x y : X => squash (dist x y)) := by
  refine ⟨inferInstance,fun _ _ => (squash_bounds dist_nonneg).1,?_,?_,?_⟩
  · intro x y
    have h : 0 < 1 + dist x y := by positivity
    simp [squash,h.ne']
  · intro x y; simp only [dist_comm x y]
  intro x y z
  exact (le_of_not_gt fun h =>
    (dist_triangle x y z).not_gt ((squash_mono (by positivity) dist_nonneg).1 h)).trans
      (squash_subadd dist_nonneg dist_nonneg)

abbrev CompressedDistance := @exercise_8_1_3_a

def OpenFor (d : X → X → ℝ) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ r > 0, ∀ y, d y x < r → y ∈ s

lemma openFor_dist [MetricSpace X] (s : Set X) : OpenFor dist s ↔ IsOpen s := by
  rw [Metric.isOpen_iff]
  simp only [OpenFor,Set.subset_def,Metric.mem_ball]

theorem exercise_8_1_4 [MetricSpace X] (s : Set X) :
    IsOpen s ↔ OpenFor (fun y x => squash (dist y x)) s := by
  rw [← openFor_dist]
  constructor
  · intro h x hx
    obtain ⟨r,hr,k⟩ := h x hx
    exact ⟨squash r,div_pos hr (by positivity),fun y hy =>
      k y ((squash_mono dist_nonneg hr.le).1 hy)⟩
  intro h x hx
  obtain ⟨r,hr,k⟩ := h x hx
  exact ⟨r,hr,fun y hy => k y ((div_le_self dist_nonneg
    (le_add_of_nonneg_right dist_nonneg)).trans_lt hy)⟩

abbrev CompressionPreservesOpenSets := @exercise_8_1_4

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev definition_8_1_2 (E : Type*) [AddCommGroup E] := Module ℝ E
abbrev RealVectorSpace := @definition_8_1_2

theorem p529_l34 (s : Set V) (h : s.Nonempty)
    (a : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) (m : ∀ r : ℝ, ∀ x ∈ s, r • x ∈ s) :
    ∃ B : Submodule ℝ V, (B : Set V) = s := by
  obtain ⟨x,hx⟩ := h
  exact ⟨{ carrier := s, add_mem' := fun {u v} hu hv => a u hu v hv,
           smul_mem' := fun r {u} hu => m r u hu,
           zero_mem' := by simpa using m 0 x hx }, rfl⟩

abbrev SubspaceOfClosureLaws := @p529_l34

def definition_8_1_3 (N : V → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
    (∀ (r : ℝ) x, N (r • x) = |r| * N x) ∧ ∀ x y, N (x+y) ≤ N x + N y

abbrev NormLaws := @definition_8_1_3

theorem theorem_8_1_4 {N : V → ℝ} (h : NormLaws N) :
    MetricLaws (fun x y => N (x-y)) := by
  refine ⟨inferInstance,fun _ _ => h.1 _,fun _ _ => (h.2.1 _).trans sub_eq_zero,?_,?_⟩
  · intro x y
    simpa using h.2.2.1 (-1) (y-x)
  intro x y z
  simpa using h.2.2.2 (x-y) (y-z)

abbrev NormInducesDistance := @theorem_8_1_4

theorem theorem_8_1_5 {N : V → ℝ} (h : NormLaws N) (x y : V) : |N x - N y| ≤ N (x-y) := by
  have q (u v : V) : N u ≤ N (u-v) + N v := by simpa using h.2.2.2 (u-v) v
  have w : N (x-y) = N (y-x) := (theorem_8_1_4 h).2.2.2.1 x y
  rw [abs_le]
  constructor <;> linarith [q x y,q y x]

abbrev ReverseNormTriangle := @theorem_8_1_5
end Linear

lemma normLaws {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormLaws (fun x : V => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero, fun r x => by simp only [norm_smul, Real.norm_eq_abs], norm_add_le⟩

end Trench.IntroductionToRealAnalysis.Chapter08
