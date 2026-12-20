import Lebl.BasicAnalysis1.Chapter07.Bases
import Lebl.BasicAnalysis1.Chapter07.FunctionMetrics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric TopologicalSpace
open scoped Topology
variable {X : Type*} [MetricSpace X] {s : Set X} {u : ℕ → X} {p q : X}

abbrev SeqLim (u : ℕ → X) (p : X) := Tendsto u atTop (𝓝 p)
def Subseq (u v : ℕ → X) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ v = u ∘ φ

theorem definition_7_3_1 (u : ℕ → X) :
    (definition_7_1_12 (range u) ↔ ∃ p B, ∀ i, dist p (u i) ≤ B) ∧
    (∀ v, Subseq u v ↔ ∃ φ : ℕ → ℕ, (∀ n, φ n < φ (n+1)) ∧ ∀ n, v n = u (φ n)) := by
  refine ⟨by simp [definition_7_1_12],fun v => ?_⟩
  exact ⟨fun ⟨φ,m,e⟩ => ⟨φ,fun n => m (Nat.lt_succ_self n),congrFun e⟩,
    fun ⟨φ,m,e⟩ => ⟨φ,strictMono_nat_of_lt_succ m,funext e⟩⟩
abbrev MetricSequenceConventions := @definition_7_3_1 -- 274:12-26 A sequence is bounded through its range and subsequences have strictly increasing indices.

def LimBy {A : Type*} (d : A → A → ℝ) (v : ℕ → A) (a : A) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, d (v n) a < ε

theorem definition_7_3_2 : SeqLim u p ↔ LimBy dist u p := Metric.tendsto_atTop
abbrev TailLimitCriterion := @definition_7_3_2 -- 274:29-49 At each tolerance every term from a single index onward lies in the ball.

def p274_l36 (u : ℕ → X) := ∃ p, SeqLim u p
abbrev ConvergentSequence := @p274_l36 -- 274:29-37 Convergence means existence of a metric limit; divergence is its negation.

theorem p274_l49 : ∃ v : ℕ → ℝ, SeqLim v 0 ∧
    ∀ n, v n ∈ ball (0:ℝ) 1 ↔ n = 1 ∨ 6 ≤ n := by
  let v := fun n : ℕ => if n = 1 ∨ 6 ≤ n then 1/((n:ℝ)+1) else 2
  refine ⟨v,?_,fun n => ?_⟩
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 6] with n h
    simp [v,h]
  · by_cases h : n = 1 ∨ 6 ≤ n
    · have p : 0 < n := by omega
      have q : 0 < (n:ℝ) := by exact_mod_cast p
      refine ⟨fun _ => h,fun _ => ?_⟩
      simp only [v,if_pos h,mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity :
        0 < 1/((n:ℝ)+1))]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    · norm_num [v,h,mem_ball,Real.dist_eq]
abbrev SeventhTermTail := p274_l49 -- 274:37-49 A sequence can enter the ball at the second term yet stay inside only from the seventh onward.

theorem proposition_7_3_3 (h : SeqLim u p) (k : SeqLim u q) : p = q := tendsto_nhds_unique h k
abbrev MetricLimitUnique := @proposition_7_3_3 -- 275:9-21 A convergent sequence determines its limit uniquely.

theorem proposition_7_3_4 (h : SeqLim u p) : definition_7_1_12 (range u) := by
  letI : Nonempty X := ⟨p⟩
  exact boundBridge.mpr h.cauchySeq.isBounded_range
abbrev LimitsGiveBounds := @proposition_7_3_4 -- 275:23-23 Every convergent metric sequence has a center bound.

theorem proposition_7_3_5 : SeqLim u p ↔
    ∃ a : ℕ → ℝ, (∀ n, dist (u n) p ≤ a n) ∧ SeqLim a 0 := by
  rw [SeqLim,tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => ⟨_,fun _ => le_rfl,h⟩,fun ⟨a,k,h⟩ =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg) k⟩
abbrev VanishingErrorBound := @proposition_7_3_5 -- 275:24-32 Convergence by a null real majorant of the distances.

theorem proposition_7_3_6 (u : ℕ → X) (p : X) :
    (SeqLim u p → ∀ v, Subseq u v → SeqLim v p) ∧
    (∀ K : ℕ, SeqLim (fun n => u (n+K)) p → SeqLim u p) := by
  refine ⟨?_,fun K => (tendsto_add_atTop_iff_nat K).mp⟩
  rintro h _ ⟨φ,m,rfl⟩; exact h.comp m.tendsto_atTop
abbrev SubsequencesAndTails := @proposition_7_3_6 -- 275:33-40 Limits pass to subsequences and back from any tail.

theorem example_7_3_7 {a b : ℝ} (u : ℕ → Segment a b) (f : Segment a b) :
    SeqLim u f ↔ TendstoUniformly (fun n x => u n x) f atTop :=
  ContinuousMap.tendsto_iff_tendstoUniformly
abbrev UniformLimitAsMetricLimit := @example_7_3_7 -- 275:41-46 Metric convergence of continuous functions on the closed interval is uniform convergence.

theorem remark_7_3_8 {a b : ℝ} (p : a < b) :
    ¬∃ d : (Icc a b → ℝ) → (Icc a b → ℝ) → ℝ, definition_7_1_1 d ∧
      ∀ u f, LimBy d u f ↔ ∀ x, SeqLim (fun n => u n x) (f x) := by
  classical
  rintro ⟨d,h,k⟩
  let A := Icc a b
  let spike := fun x y : A => if y = x then (1:ℝ) else 0
  let s := fun n : ℕ => {x : A | 1/((n:ℝ)+1) ≤ d (spike x) 0}
  have small (n : ℕ) : (s n).Finite := by
    by_contra e
    have i : (s n).Infinite := e
    let g := Set.Infinite.natEmbedding (s n) i
    have t : LimBy d (fun j => spike (g j) ) 0 := by
      apply (k _ _).mpr
      intro x
      have z : Tendsto (fun j => (g j).val) atTop cofinite := by
        simpa [Nat.cofinite_eq_atTop,Function.comp_def] using!
          (Subtype.val_injective.comp g.injective).tendsto_cofinite
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [z.eventually (show ∀ᶠ y in cofinite, y ≠ x from
        (finite_singleton x).compl_mem_cofinite)] with j hj
      simp [spike,Ne.symm hj]
    obtain ⟨N,eN⟩ := t (1/(n+1)) (by positivity)
    exact (eN N le_rfl).not_ge (g N).property
  have cover : (univ : Set A) ⊆ ⋃ n, s n := by
    intro x _
    have ne : spike x ≠ 0 := fun e => by simpa [spike] using congrFun e x
    obtain ⟨n,l⟩ := exists_nat_one_div_lt
      (lt_of_le_of_ne (h.nonneg (spike x) 0) (Ne.symm (mt (h.zero _ _).mp ne)))
    exact mem_iUnion.mpr ⟨n,l.le⟩
  have c : Countable A :=
    countable_univ_iff.mp ((countable_iUnion (fun n => (small n).countable)).mono cover)
  have B : Chapter01.BookInterval A := .inl ⟨a,b,p,by simp [A]⟩
  have eq := Chapter01.p041_l32 B
  exact Cardinal.aleph0_lt_continuum.not_ge (by
    rw [← Cardinal.mk_real,← eq]; exact Cardinal.mk_le_aleph0_iff.mpr c)
abbrev NoMetricForPointwiseSequences := @remark_7_3_8 -- 275:47-49 A metric detecting pointwise convergence would make the uncountable family of unit spikes countable.

theorem proposition_7_3_9 {n : ℕ} {u : ℕ → E n} {p : E n} :
    SeqLim u p ↔ ∀ i, SeqLim (fun j => u j i) (p i) := by
  let e : E n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 _
  exact (e.isInducing.tendsto_nhds_iff).trans tendsto_pi_nhds
abbrev EuclideanCoordinateLimits := @proposition_7_3_9 -- 275:52-276:75 A tuple limit has exactly the coordinate limits.

theorem example_7_3_10 {u : ℕ → ℂ} {p : ℂ} : SeqLim u p ↔
    SeqLim (fun n => (u n).re) p.re ∧ SeqLim (fun n => (u n).im) p.im := by
  refine ⟨fun h => ⟨(Complex.continuous_re.tendsto _).comp h,
    (Complex.continuous_im.tendsto _).comp h⟩,fun ⟨r,i⟩ => ?_⟩
  simpa [Complex.re_add_im] using r.ofReal.add (i.ofReal.mul_const Complex.I)
abbrev ComplexPartsConverge := @example_7_3_10 -- 276:76-82 Complex limits split into real and imaginary parts.

theorem proposition_7_3_11 : SeqLim u p ↔
    ∀ V, p264_l43 p V → ∃ N, ∀ n ≥ N, u n ∈ V :=
  ⟨fun h _ k => eventually_atTop.1 (h.eventually (k.1.eventually_mem k.2)),
    fun h => Metric.tendsto_atTop.2 fun r t => h _ ⟨isOpen_ball,mem_ball_self t⟩⟩
abbrev OpenNeighborhoodLimit := @proposition_7_3_11 -- 276:85-98 Test limits on open neighborhoods of the candidate point.

theorem proposition_7_3_12 (c : IsClosed s) (h : ∀ n, u n ∈ s) (l : SeqLim u p) : p ∈ s :=
  c.mem_of_tendsto l (Eventually.of_forall h)
abbrev ClosedSetRetainsLimits := @proposition_7_3_12 -- 276:99-277:11 Closed sets retain ambient limits.

theorem proposition_7_3_13 : p ∈ closure s ↔ ∃ u, (∀ n, u n ∈ s) ∧ SeqLim u p :=
  mem_closure_iff_seq_limit
abbrev ClosureBySequences := @proposition_7_3_13 -- 277:12-24 Closure consists of all sequence limits from within the set.

theorem exercise_7_3_1 (h : ∀ n, u n ∈ s) (l : SeqLim u p) : p ∈ closure s :=
  proposition_7_3_12 isClosed_closure (fun n => subset_closure (h n)) l
abbrev LimitBelongsToClosure := @exercise_7_3_1 -- 277:27-30 Apply closedness to the closure itself.

abbrev exercise_7_3_3 := @proposition_7_3_4
abbrev ProveLimitBound := @exercise_7_3_3 -- 277:39-40 The convergent sequence bound.
abbrev exercise_7_3_4 := @proposition_7_3_5
abbrev ProveErrorCriterion := @exercise_7_3_4 -- 277:41-42 The null majorant test.

theorem exercise_7_3_5 (h : SeqLim u p) {f : ℕ → ℕ} (i : Function.Injective f) :
    SeqLim (u ∘ f) p := h.comp (by simpa [Nat.cofinite_eq_atTop,Function.comp_def] using! i.tendsto_cofinite)
abbrev InjectiveReindexing := @exercise_7_3_5 -- 277:43-46 Injective indices suffice even without monotonicity.

theorem exercise_7_3_6 (d : DiscreteDistances X) (h : SeqLim u p) :
    ∃ K, ∀ n ≥ K, u n = u K := by
  obtain ⟨K,k⟩ := proposition_7_3_11.mp h {p} ⟨by rw [← discreteUnit d]; exact isOpen_ball,rfl⟩
  exact ⟨K,fun n l => (show u n = p from k n l).trans (show u K = p from k K le_rfl).symm⟩
abbrev EventuallyConstantDiscrete := @exercise_7_3_6 -- 277:47-49 Convergent discrete sequences stabilize at a term.

theorem p277_l50 : Dense s ↔ ∀ p, ∃ u, (∀ n, u n ∈ s) ∧ SeqLim u p :=
  forall_congr' fun _ => proposition_7_3_13
abbrev SequentialDensity := @p277_l50 -- 277:50-52 Density by sequences approaching every point.

theorem exercise_7_3_7 (n : ℕ) : ∃ s : Set (E n), s.Countable ∧ Dense s :=
  TopologicalSpace.exists_countable_dense _
abbrev EuclideanSeparability := exercise_7_3_7 -- 277:50-52 Countable dense subset of Euclidean space.

theorem exercise_7_3_8 : ∃ V : ℕ → Set ℕ, (∀ i, IsOpen (V i)) ∧ Antitone V ∧
    (⋂ i, V i) = {0} ∧ ∃ u, (∀ n, u n ∈ V n) ∧ ¬SeqLim u 0 := by
  refine ⟨fun n => {0} ∪ Ioi n,fun _ => isOpen_discrete _,fun i j h x k =>
    k.imp_right (fun t => lt_of_le_of_lt h t),?_,fun n => n+1,fun _ => .inr (Nat.lt_succ_self _),?_⟩
  · ext x; rw [mem_iInter]
    exact ⟨fun h => (h x).resolve_right (lt_irrefl x),fun h _ => .inl h⟩
  · intro h
    obtain ⟨N,k⟩ := proposition_7_3_11.mp h {0} ⟨isOpen_discrete _,rfl⟩
    exact Nat.succ_ne_zero N (k N le_rfl)
abbrev DecreasingButNotABasis := exercise_7_3_8 -- 277:53-59 Shrinking opens with singleton intersection can still allow escape.

theorem exercise_7_3_9 (c : IsClosed s) (h : SeqLim u p) (i : {n | u n ∈ s}.Infinite) :
    p ∈ s := by
  by_contra e
  obtain ⟨N,k⟩ := proposition_7_3_11.mp h sᶜ ⟨c.isOpen_compl,e⟩
  exact i ((finite_Iio N).subset fun n hn => lt_of_not_ge fun l => k n l hn)
abbrev InfinitelyOftenClosed := @exercise_7_3_9 -- 277:60-62 Infinitely many visits to a closed set force membership of the limit.

theorem exercise_7_3_11 {V : ℕ → Set X} (o : ∀ i, IsOpen (V i))
    (m : ∀ i, V i ⊆ V (i+1)) (h : ∀ i, u i ∈ V (i+1) \ V i) (l : SeqLim u p) :
    p ∈ frontier (⋃ i, V i) := by
  rw [(isOpen_iUnion o).frontier_eq]
  refine ⟨exercise_7_3_1 (fun i => mem_iUnion.mpr ⟨i+1,(h i).1⟩) l,fun e => ?_⟩
  obtain ⟨j,i⟩ := mem_iUnion.mp e
  obtain ⟨N,k⟩ := proposition_7_3_11.mp l _ ⟨o j,i⟩
  exact (h (max N j)).2 (monotone_nat_of_le_succ m (le_max_right N j) (k _ (le_max_left ..)))
abbrev LimitOfNewLayers := @exercise_7_3_11 -- 278:38-44 Limits of successive new layers lie on the union boundary.

abbrev exercise_7_3_12 := @proposition_7_3_6
abbrev ProveSubsequenceAndTailRules := @exercise_7_3_12 -- 278:45-46 Subsequence and tail implications.

theorem exercise_7_3_13 : SeqLim u p ↔
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ SeqLim (u ∘ φ ∘ ψ) p := by
  refine ⟨fun φlim φ m => ⟨id,strictMono_id,φlim.comp m.tendsto_atTop⟩,fun h => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε t
  by_contra e
  obtain ⟨φ,m,k⟩ := extraction_of_frequently_atTop (not_eventually.mp e)
  obtain ⟨ψ,_,l⟩ := h φ m
  obtain ⟨n,i⟩ := (Metric.tendsto_nhds.mp l ε t).exists
  exact k (ψ n) i
abbrev SubsubsequenceTest := @exercise_7_3_13 -- 278:47-51 Every subsequence must have a further subsequence with the given limit.

end Lebl.BasicAnalysis1.Chapter07
