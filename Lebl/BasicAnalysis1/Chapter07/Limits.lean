import Lebl.BasicAnalysis1.Chapter07.Continuity

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Set X} {p : X}

def definition_7_5_14 (s : Set X) (p : X) :=
  ∀ ε > 0, ∃ x ∈ s, x ≠ p ∧ dist x p < ε
abbrev Accumulates := @definition_7_5_14 -- 292:89-90 Every positive-radius ball meets the punctured set.

theorem exercise_7_5_13 : Accumulates s p ↔ p ∈ closure (s \ {p}) := by
  simp only [Accumulates,definition_7_5_14,Metric.mem_closure_iff,Set.mem_sdiff,
    mem_singleton_iff,dist_comm p,and_assoc,exists_prop]
abbrev PuncturedClosure := @exercise_7_5_13 -- 295:19-20 Puncture before taking closure.

theorem p292_l91 (x : X) : x ∈ closure ({x} : Set X) ∧ ¬Accumulates {x} x :=
  ⟨subset_closure rfl,by simp [exercise_7_5_13]⟩
abbrev ClosureNotAccumulation := @p292_l91 -- 292:91-91 Singleton closure alone gives no cluster point.

theorem p292_l92 : Accumulates s p ↔
    ∃ u : ℕ → s, (∀ n, (u n).val ≠ p) ∧ SeqLim (fun n => (u n).val) p := by
  rw [exercise_7_5_13,proposition_7_3_13]
  exact ⟨fun ⟨u,h,t⟩ => ⟨fun n => ⟨u n,(h n).1⟩,fun n => (h n).2,t⟩,
    fun ⟨u,h,t⟩ => ⟨_,fun n => ⟨(u n).property,h n⟩,t⟩⟩
abbrev PuncturedSequence := @p292_l92 -- 292:92-92 Accumulation is witnessed by a sequence omitting the center.

def definition_7_5_15 (f : s → Y) (p : X) (L : Y) :=
  Accumulates s p ∧ ∀ ε > 0, ∃ δ > 0, ∀ x : s,
    x.val ≠ p → dist x.val p < δ → dist (f x) L < ε
abbrev LimitAtCluster := @definition_7_5_15 -- 293:3-12 Relative limits use a punctured ball at an ambient cluster point.

def p293_l13 (f : s → Y) (p : X) := Accumulates s p ∧ ¬∃ L, LimitAtCluster f p L
abbrev DivergesAtCluster := @p293_l13 -- 293:13-13 Divergence at a cluster point excludes every target value.

variable {f : s → Y} {a b : Y}
theorem lemma_7_5_17 (h : Accumulates s p) : LimitAtCluster f p a ↔
    ∀ u : ℕ → s, (∀ n, (u n).val ≠ p) → SeqLim (fun n => (u n).val) p → SeqLim (f ∘ u) a := by
  constructor
  · intro k u e t
    refine Metric.tendsto_atTop.mpr fun ε i => ?_
    obtain ⟨δ,j,m⟩ := k.2 ε i
    obtain ⟨N,l⟩ := Metric.tendsto_atTop.mp t δ j
    exact ⟨N,fun n q => m _ (e n) (l n q)⟩
  · intro k
    refine ⟨h,?_⟩
    by_contra! bad
    obtain ⟨ε,i,m⟩ := bad
    choose u e d l using fun n => m _ (recipPos n)
    have t : SeqLim (fun n => (u n).val) p :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (d n).le) recipNull)
    obtain ⟨N,j⟩ := Metric.tendsto_atTop.mp (k u e t) ε i
    exact (l N).not_gt (j N le_rfl)
abbrev SequentialFunctionLimit := @lemma_7_5_17 -- 293:20-32 Failure of a radius test gives a countersequence at reciprocal scales.

theorem proposition_7_5_16 (i : LimitAtCluster f p a) (j : LimitAtCluster f p b) : a = b := by
  obtain ⟨u,h,t⟩ := p292_l92.mp i.1
  exact tendsto_nhds_unique ((lemma_7_5_17 i.1).mp i u h t) ((lemma_7_5_17 i.1).mp j u h t)
abbrev UniqueFunctionLimit := @proposition_7_5_16 -- 293:14-19 A single punctured sequence makes any two proposed limits coincide.

theorem p293_l33_counterexample : Accumulates (Ioo (0:ℝ) 1) 0 ∧
    (0:ℝ) ∉ Ioo 0 1 ∧ LimitAtCluster (fun _ : Ioo (0:ℝ) 1 => (1:ℝ)) 0 1 := by
  have i : Accumulates (Ioo (0:ℝ) 1) 0 := by
    rw [exercise_7_5_13,sdiff_singleton_eq_self (by simp),example_7_2_20.1]
    simp
  exact ⟨i,by simp,i,fun ε e => ⟨1,zero_lt_one,fun _ _ _ => by simpa using e⟩⟩
abbrev MissingValueAtCluster := p293_l33_counterexample -- 293:33-38 A constant map on the open unit interval has a limit at zero but no domain value there.

theorem p293_l33_corrected {x : s} (h : Accumulates s x.val) :
    ContinuousAt f x ↔ LimitAtCluster f x.val (f x) := by
  rw [definition_7_5_1]
  constructor
  · intro k
    refine ⟨h,fun ε e => ?_⟩
    obtain ⟨δ,p,m⟩ := k ε e
    exact ⟨δ,p,fun y _ => m y⟩
  · intro k ε e
    obtain ⟨δ,p,m⟩ := k.2 ε e
    refine ⟨δ,p,fun y i => ?_⟩
    by_cases a : y.val = x.val
    · simpa [Subtype.ext a] using e
    · exact m y a i
abbrev ContinuityAtMemberCluster := @p293_l33_corrected -- 293:33-38 At a cluster point in the domain continuity means the limit equals its value.

abbrev exercise_7_5_14 := @proposition_7_5_16
abbrev ProveLimitUniqueness := @exercise_7_5_14 -- 295:21-22 Uniqueness at an ambient cluster point.
abbrev exercise_7_5_15 := @lemma_7_5_17
abbrev ProveSequentialLimit := @exercise_7_5_15 -- 295:23-24 Both directions of the sequential test.
abbrev exercise_7_5_16_corrected := @p293_l33_corrected
abbrev ProveLimitContinuity := @exercise_7_5_16_corrected -- 295:25-28 The value at the center requires membership as well as accumulation.

end Lebl.BasicAnalysis1.Chapter07
