import Copson.MetricSpaces.Chapter07.EquivalentMetrics
import Copson.MetricSpaces.Chapter08.Contractions
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
open Filter Function Metric Set Topology
namespace Copson.MetricSpaces.Chapter08

variable {X T : Type*} [MetricSpace X] [MetricSpace T] {a : X} {b : T}
variable {f : X → T → X} {δ γ k : ℝ}

def p136_l22 (f : X → T → X) (a : X) (b : T) (δ γ k : ℝ) :=
  0 < δ ∧ 0 < γ ∧ ContinuousOn (uncurry f) (ball a δ ×ˢ ball b γ) ∧
  ∀ t ∈ ball b γ, ContractionOn k (ball a δ) (fun x => f x t) ∧ dist a (f a t) < δ*(1-k)
abbrev ParameterData := @p136_l22

abbrev p137_l06 := @Copson.MetricSpaces.Chapter07.p098_l16_c
abbrev EquivalentParameterProductMetrics := @p137_l06

def p137_l12 (f : X → T → X) (a : X) (n : ℕ) (t : T) := (fun x => f x t)^[n] a
abbrev ParameterIteration := @p137_l12

theorem p137_l13 (f : X → T → X) (a : X) (n : ℕ) (t : T) :
    ParameterIteration f a 1 t = f a t ∧
    ParameterIteration f a (n+1) t = f (ParameterIteration f a n t) t :=
  ⟨rfl, iterate_succ_apply' _ n a⟩
abbrev ParameterIterationRecursion := @p137_l13

theorem p137_l17 (data : ParameterData f a b δ γ k) (n : ℕ) :
    ContinuousOn (ParameterIteration f a n) (ball b γ) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n previous =>
    simp_rw [show ParameterIteration f a (n+1) = fun t => f (ParameterIteration f a n t) t from
      funext fun t => (p137_l13 f a n t).2]
    apply data.2.2.1.comp (previous.prodMk continuousOn_id)
    intro t ht
    obtain ⟨contracts, small⟩ := data.2.2.2 t ht
    exact ⟨p119_l17 data.1 contracts small n, ht⟩
abbrev ContinuousParameterIterates := @p137_l17

theorem p137_l15 (data : ParameterData f a b δ γ k) {α : T → X}
    (solves : ∀ t ∈ ball b γ, α t ∈ ball a δ ∧ f (α t) t = α t) :
    TendstoUniformlyOn (ParameterIteration f a) α atTop (ball b γ) := by
  have ratio := (data.2.2.2 b (mem_ball_self data.2.1)).1
  have tends : Tendsto (fun n : ℕ => k^n*δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio.1.1.le ratio.2).mul_const δ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  filter_upwards [tends.eventually (gt_mem_nhds positive)] with n short t ht
  obtain ⟨contracts, small⟩ := data.2.2.2 t ht
  obtain ⟨member, fixed⟩ := solves t ht
  rw [dist_comm]
  exact (p118_l04 (ballInvariant data.1 contracts.1.1.le contracts.1.2 small)
    (mem_ball_self data.1) contracts member fixed n).trans_lt
    ((mul_le_mul_of_nonneg_left (mem_ball'.mp member).le (pow_nonneg ratio.1.1.le _)).trans_lt short)
abbrev UniformParameterConvergence := @p137_l15

theorem p137_l16 (data : ParameterData f a b δ γ k) {α : T → X}
    (solves : ∀ t ∈ ball b γ, α t ∈ ball a δ ∧ f (α t) t = α t)
    {r : ℝ} (smaller : r < γ) :
    TendstoUniformlyOn (ParameterIteration f a) α atTop (closedBall b r) ∧
      ContinuousOn α (closedBall b r) := by
  have limit := p137_l15 data solves
  have sub : closedBall b r ⊆ ball b γ := closedBall_subset_ball smaller
  exact ⟨limit.mono sub, (limit.continuousOn (Eventually.of_forall (p137_l17 data)).frequently).mono sub⟩
abbrev ClosedParameterBallLimit := @p137_l16

theorem p137_l09 [CompleteSpace X] (data : ParameterData f a b δ γ k) :
    ∀ t ∈ ball b γ, ∃! x, x ∈ ball a δ ∧ f x t = x := by
  intro t ht
  obtain ⟨contracts, small⟩ := data.2.2.2 t ht
  exact p118_l27 data.1 contracts small
abbrev PointwiseParameterRoot := @p137_l09

theorem p137_l03 [CompleteSpace X] (data : ParameterData f a b δ γ k) :
    ∃ α : T → X, ContinuousOn α (ball b γ) ∧
      (∀ t ∈ ball b γ, α t ∈ ball a δ ∧ f (α t) t = α t) ∧
      ∀ t ∈ ball b γ, ∀ x ∈ ball a δ, f x t = x → x = α t := by
  classical
  let α := fun t => if ht : t ∈ ball b γ then (p137_l09 data t ht).choose else a
  have solves (t) (ht : t ∈ ball b γ) : α t ∈ ball a δ ∧ f (α t) t = α t := by
    simp only [α, dif_pos ht]
    exact (p137_l09 data t ht).choose_spec.1
  exact ⟨α, (p137_l15 data solves).continuousOn (Eventually.of_forall (p137_l17 data)).frequently, solves,
    fun t ht x member fixed => (p137_l09 data t ht).unique ⟨member, fixed⟩ (solves t ht)⟩
abbrev ContinuousParameterFixedPoint := @p137_l03

end Copson.MetricSpaces.Chapter08
