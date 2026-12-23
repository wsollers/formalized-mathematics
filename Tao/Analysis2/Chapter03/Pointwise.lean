import Tao.Analysis2.Chapter03.LimitingValues
import Tao.Analysis2.Chapter02.Hausdorff

/-! §3.2. The two orders of quantification over the argument and the threshold (PDF 56–59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology
open scoped Classical

variable {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f g : X → Y}

def definition_3_2_1 (ρ : Y → Y → ℝ) (F : ℕ → X → Y) (f : X → Y) : Prop :=
  ∀ x, ConvergesIn ρ 1 (fun n => F n x) (f x)

abbrev PointwiseIn := @definition_3_2_1

theorem remark_3_2_2 (hρ : MetricLaws ρ) (F : ℕ → X → Y) (f : X → Y) :
    (PointwiseIn ρ F f ↔ ∀ x, Tendsto (fun n => ρ (F n x) (f x)) atTop (𝓝 0)) ∧
    (PointwiseIn ρ F f ↔ ∀ x, ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ n > N, ρ (F n x) (f x) < ε) :=
  ⟨forall_congr' fun x => (p053_l03 hρ _ (f x)).1, forall_congr' fun x => (p053_l03 hρ _ (f x)).2⟩

abbrev PointwiseLimitTests := @remark_3_2_2

theorem example_3_2_3 : PointwiseIn RealDistance (fun n (x : ℝ) => x / n) (fun _ => 0) :=
  fun x => convergenceBridge.mpr (tendsto_const_div_atTop_nhds_zero_nat x)

abbrev PointwiseVanishingDilations := example_3_2_3

theorem p057_l07 (hρ : MetricLaws ρ) (hf : PointwiseIn ρ F f) (hg : PointwiseIn ρ F g) : f = g :=
  funext fun x => proposition_1_1_20 hρ (hf x) (hg x)

abbrev UniquePointwiseLimit := @p057_l07

theorem p057_l10 :
    ¬ ∃ f : ℝ → ℝ, PointwiseIn RealDistance (fun n _ => if n % 2 = 0 then 1 else 0) f := by
  rintro ⟨f,h⟩
  exact p030_l32.2 ⟨f 0,convergenceBridge.mpr (convergenceBridge.mp (h 0))⟩

abbrev AlternatingFunctionsDiverge := p057_l10

def definition_3_2_7 (ρ : Y → Y → ℝ) (F : ℕ → X → Y) (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ n > N, ∀ x, ρ (F n x) (f x) < ε

abbrev UniformLimitIn := @definition_3_2_7

theorem p056_l41_corrected [PseudoMetricSpace Y] (F : ℕ → X → Y) (f : X → Y) :
    UniformLimitIn dist F f ↔ TendstoUniformly F f atTop := by
  rw [Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    obtain ⟨N,_,ht⟩ := h ε hε
    filter_upwards [eventually_gt_atTop N] with n hn x
    rw [dist_comm]
    exact ht n hn x
  · intro h ε hε
    obtain ⟨N,ht⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N+1,by omega,fun n hn x => ?_⟩
    rw [dist_comm]
    exact ht n (by omega) x

abbrev UniformConvergenceOnAnyDomain := @p056_l41_corrected

theorem p056_l41_counterexample :
    ¬ @ComesFromMetric Bool ⊤ ∧
    UniformLimitIn RealDistance (fun n (_ : Bool) => 1 / n) (fun _ => 0) ∧
    ¬ UniformLimitIn discreteDistance (fun n (_ : Bool) => (1 : ℝ) / n) (fun _ => 0) := by
  refine ⟨exercise_2_5_1_nonmetric Bool,fun ε hε => ?_,?_⟩
  · obtain ⟨N,hN,ht⟩ := (remark_3_2_2 example_1_1_4 _ _).2.mp example_3_2_3 1 ε hε
    exact ⟨N,hN,fun n hn _ => ht n hn⟩
  · intro h
    obtain ⟨N,_,ht⟩ := h 1 zero_lt_one
    have hb := ht (N+1) (by omega) true
    simp [discreteDistance,show (N : ℝ) + 1 ≠ 0 by positivity] at hb

abbrev UniformLimitOnIndiscreteDomain := p056_l41_counterexample

theorem exercise_3_2_2_a (hρ : MetricLaws ρ) (hf : UniformLimitIn ρ F f) : PointwiseIn ρ F f := by
  apply (remark_3_2_2 hρ _ _).2.mpr
  intro x ε hε
  obtain ⟨N,hN,ht⟩ := hf ε hε
  exact ⟨N,hN,fun n hn => ht n hn x⟩

abbrev UniformImpliesPointwise := @exercise_3_2_2_a

theorem remark_3_2_8 (hρ : MetricLaws ρ) (hf : UniformLimitIn ρ F f) (hg : PointwiseIn ρ F g) :
    f = g := p057_l07 hρ (exercise_3_2_2_a hρ hf) hg

abbrev UniformAndPointwiseLimitsAgree := @remark_3_2_8

theorem example_3_2_9 :
    UniformLimitIn RealDistance (fun n (x : Chapter01.UnitSegment) => (x : ℝ) / n) (fun _ => 0) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hn,fun n h x => ?_⟩
  have h' : (N : ℝ) ≤ n := by exact_mod_cast h.le
  change |(x : ℝ) / n - 0| < ε
  rw [sub_zero,abs_of_nonneg (div_nonneg x.property.1 (by positivity))]
  calc
    _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right x.property.2 (by positivity)
    _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hn h'
    _ < ε := (div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hN)

abbrev UniformVanishingDilations := example_3_2_9

theorem p059_l16 (E : Set X) :
    (PointwiseIn ρ F f → PointwiseIn ρ (fun n (x : E) => F n x) (fun x => f x)) ∧
    (UniformLimitIn ρ F f → UniformLimitIn ρ (fun n (x : E) => F n x) (fun x => f x)) := by
  refine ⟨fun h x => h x,fun h ε hε => ?_⟩
  obtain ⟨N,hN,ht⟩ := h ε hε
  exact ⟨N,hN,fun n hn x => ht n hn x⟩

abbrev RestrictConvergence := @p059_l16

end

end Tao.Analysis2.Chapter03
