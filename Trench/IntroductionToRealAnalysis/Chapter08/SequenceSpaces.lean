import Trench.IntroductionToRealAnalysis.Chapter08.Products
import Trench.IntroductionToRealAnalysis.Chapter08.PowerNorms

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Filter Metric Topology
open scoped ENNReal

abbrev BSeq := Seq ℕ ∞
def prefixSum (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), x i
def increments (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n+1 => x (n+1) - x n

lemma undoPrefix (x : ℕ → ℝ) : increments (prefixSum x) = x := by
  funext n
  cases n with
  | zero => simp [prefixSum,increments]
  | succ n => simp [prefixSum,increments,Finset.sum_range_succ]

lemma undoIncrements (x : ℕ → ℝ) : prefixSum (increments x) = x := by
  funext n
  induction n with
  | zero => simp [prefixSum,increments]
  | succ n ih =>
    unfold prefixSum at *
    rw [Finset.sum_range_succ,ih,increments]
    ring

-- Coordinates on A are its successive partial sums, not the summands.
theorem exercise_8_1_24_a :
    (∀ x : ℕ → ℝ, BddAbove (range fun n => |prefixSum x n|) ↔
      ∃! y : BSeq, increments y = x) ∧ NormLaws (fun y : BSeq => ‖y‖) ∧
    (∀ y : BSeq, ‖y‖ = ⨆ n, |prefixSum (increments y) n|) ∧
    (∀ y z : BSeq, increments (y+z : BSeq) = increments y + increments z) ∧
    ∀ (a : ℝ) (y : BSeq), increments (a • y : BSeq) = a • increments y := by
  refine ⟨?_,normLaws,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      refine ⟨⟨prefixSum x,memℓp_infty (by simpa using h)⟩,undoPrefix x,fun y hy => ?_⟩
      exact Subtype.ext (by change (y : ℕ → ℝ) = prefixSum x; rw [← hy,undoIncrements])
    rintro ⟨y,rfl,_⟩
    rw [undoIncrements]
    simpa using memℓp_infty_iff.mp (lp.memℓp y)
  · intro y; rw [undoIncrements]; exact (example_8_1_4 y y).2.1
  · intro y z; funext n; cases n <;> simp [increments] <;> ring
  intro a y; funext n; cases n <;> simp [increments] <;> ring
abbrev PartialSumNormCoordinates := exercise_8_1_24_a

theorem exercise_8_1_24_b : CompleteSpace BSeq ∧
    ∀ y z : BSeq, dist y z = ⨆ n, |prefixSum (increments y - increments z) n| := by
  refine ⟨inferInstance,fun y z => ?_⟩
  have e : increments y - increments z = increments (y-z : BSeq) := by
    funext n; cases n <;> simp [increments] <;> ring
  rw [e,dist_eq_norm]
  exact exercise_8_1_24_a.2.2.1 _
abbrev PartialSumSpaceComplete := exercise_8_1_24_b

lemma coordLe (x y : BSeq) (i : ℕ) : dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (x-y) i

def converging : Submodule ℝ BSeq where
  carrier := {x | CauchySeq (fun i => x i)}
  zero_mem' := cauchySeq_const _
  add_mem' := by
    intro x y h k
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (show CauchySeq (fun i => x i) from h)
    obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (show CauchySeq (fun i => y i) from k)
    exact (ha.add hb).cauchySeq
  smul_mem' := by
    intro a x h
    obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (show CauchySeq (fun i => x i) from h)
    exact (hb.const_mul a).cauchySeq

def vanishing : Submodule ℝ BSeq where
  carrier := {x | Tendsto (fun i => x i) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y h k
    change Tendsto (fun i => x i) atTop (𝓝 0) at h
    change Tendsto (fun i => y i) atTop (𝓝 0) at k
    change Tendsto (fun i => x i + y i) atTop (𝓝 0)
    simpa only [zero_add] using h.add k
  smul_mem' := by
    intro a x h
    change Tendsto (fun i => x i) atTop (𝓝 0) at h
    change Tendsto (fun i => a * x i) atTop (𝓝 0)
    simpa only [mul_zero] using h.const_mul a

theorem p546_l24 {x : ℕ → ℝ} {b : ℝ} (h : Tendsto x atTop (𝓝 b)) :
    ∃ y : BSeq, (∀ i, y i = x i) ∧ ‖y‖ = ⨆ i, |x i| ∧ y ∈ converging ∧
      (b = 0 → y ∈ vanishing) := by
  let y : BSeq := ⟨x,memℓp_infty h.cauchySeq.norm_bddAbove⟩
  exact ⟨y,fun _ => rfl,(example_8_1_4 y y).2.1,h.cauchySeq,fun e => by subst b; exact h⟩
abbrev BoundedLiftOfRealLimit := @p546_l24

theorem exercise_8_1_27 :
    (∀ x : BSeq, x ∈ converging ↔ ∃ b, Tendsto (fun i => x i) atTop (𝓝 b)) ∧
    NormLaws (fun x : converging => ‖x‖) ∧ CompleteSpace converging := by
  refine ⟨fun _ => ⟨cauchySeq_tendsto_of_complete,by rintro ⟨b,h⟩; exact h.cauchySeq⟩,
    normLaws,?_⟩
  have cl : IsClosed (converging : Set BSeq) := by
    apply isSeqClosed_iff_isClosed.mp
    intro u x hu hx
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨n,k⟩ := (hx.eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity))).exists
    change dist (u n) x < ε/3 at k
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (show CauchySeq (fun i => u n i) from hu n) (ε/3) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    linarith [dist_triangle (x i) (u n i) (x j),dist_triangle (u n i) (u n j) (x j),
      dist_comm (x i) (u n i),coordLe (u n) x i,coordLe (u n) x j,hN i hi j hj]
  exact cl.completeSpace_coe
abbrev ConvergentSequencesBanach := exercise_8_1_27

theorem exercise_8_1_28 : NormLaws (fun x : vanishing => ‖x‖) ∧ CompleteSpace vanishing ∧
    ∀ x : vanishing, IsGreatest (range fun i => |x.val i|) ‖x‖ := by
  refine ⟨normLaws,?_,?_⟩
  · have cl : IsClosed (vanishing : Set BSeq) := by
      apply isSeqClosed_iff_isClosed.mp
      intro u x hu hx
      apply Metric.tendsto_atTop.mpr
      intro ε e
      obtain ⟨n,k⟩ := (hx.eventually (ball_mem_nhds _ (half_pos e))).exists
      change dist (u n) x < ε/2 at k
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
        (show Tendsto (fun i => u n i) atTop (𝓝 0) from hu n) _ (half_pos e)
      refine ⟨N,fun i hi => ?_⟩
      linarith [coordLe (u n) x i,dist_comm (x i) (u n i),dist_triangle (x i) (u n i) 0,hN i hi]
    exact cl.completeSpace_coe
  intro x
  have h : IsLUB (range fun i => |x.val i|) ‖x‖ := by simpa using lp.isLUB_norm x.val
  refine ⟨?_,h.1⟩
  by_cases z : x = 0
  · exact ⟨0,by simp [z]⟩
  have p := norm_pos_iff.mpr z
  obtain ⟨N,k⟩ := Metric.tendsto_atTop.mp
    (show Tendsto (fun i => x.val i) atTop (𝓝 0) from x.property) _ (half_pos p)
  obtain ⟨i,_,m⟩ := (Finset.range (N+1)).exists_max_image (fun i => |x.val i|)
    ⟨0,by simp⟩
  refine ⟨i,le_antisymm (h.1 ⟨i,rfl⟩) ?_⟩
  by_contra! l
  have q : ‖x‖ ≤ max |x.val i| (‖x‖/2) := by
    apply h.2
    rintro _ ⟨j,rfl⟩
    rcases le_or_gt N j with hj|hj
    · exact le_max_of_le_right (by simpa [Real.dist_eq] using (k j hj).le)
    exact le_max_of_le_left (m j (Finset.mem_range.mpr (by omega)))
  exact (max_lt l (half_lt_self p)).not_ge q
abbrev NullSequencesBanachWithMaximum := exercise_8_1_28
end Trench.IntroductionToRealAnalysis.Chapter08
