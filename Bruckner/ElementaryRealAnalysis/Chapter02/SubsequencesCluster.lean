import Bruckner.ElementaryRealAnalysis.Chapter02.Subsequences
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-! # §2.11 · Subsequential limits, endpoints and bisection (PDF 104–105, 122) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Set Topology

theorem p105_l30 (s : ℕ → ℝ) (z : ℝ) :
    MapClusterPt z atTop s ↔
      ∀ ε : ℝ, 0 < ε → {n | s n ∈ Ioo (z - ε) (z + ε)}.Infinite := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  simp only [Real.ball_eq_Ioo, Nat.frequently_atTop_iff_infinite]

abbrev ClusterPointCountsIndices := p105_l30

theorem exercise_2_11_29 (s : ℕ → ℝ) (z : ℝ) :
    MapClusterPt z atTop s ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z) := by
  constructor
  · exact fun h => h.tendsto_subseq
  · rintro ⟨φ, hφ, ht⟩
    exact ht.mapClusterPt.of_comp hφ.tendsto_atTop

abbrev ClusterPointIffSubsequenceLimit := exercise_2_11_29

private theorem realizeClosed (S : Set ℝ) (hS : IsClosed S) (hn : S.Nonempty) :
    ∃ s : ℕ → ℝ, ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z)) ↔ z ∈ S := by
  letI : Nonempty S := hn.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  let s (n : ℕ) := (u (Nat.unpair n).1).val
  refine ⟨s, fun z => ?_⟩
  rw [← exercise_2_11_29]
  constructor
  · exact fun h => hS.mem_of_mapClusterPt h
      (Eventually.of_forall fun n => (u (Nat.unpair n).1).property)
  · intro hz
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε he
    obtain ⟨k, hk⟩ := hu.exists_dist_lt (⟨z, hz⟩ : S) he
    refine frequently_atTop.mpr fun N => ⟨Nat.pair k N, Nat.right_le_pair _ _, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    simp only [s, Nat.unpair_pair]
    exact hk

theorem exercise_2_11_11 :
    ∃ s : ℕ → ℝ, ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z)) ↔
      ∃ k : ℕ, (k : ℝ) + 1 = z := by
  let S := range ((↑) : ℕ → ℝ) ∩ Ici (1 : ℝ)
  have hs : IsClosed S := Nat.isClosedEmbedding_coe_real.isClosed_range.inter isClosed_Ici
  obtain ⟨s, h⟩ := realizeClosed S hs ⟨1, ⟨1, Nat.cast_one⟩, (le_refl (1 : ℝ))⟩
  refine ⟨s, fun z => (h z).trans ?_⟩
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    cases k with
    | zero => norm_num at hk
    | succ n => exact ⟨n, (Nat.cast_succ n).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k + 1, Nat.cast_succ k⟩, (show (1 : ℝ) ≤ (k : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg k))⟩

abbrev PositiveIntegerSubsequenceLimitSet := exercise_2_11_11

theorem exercise_2_11_12 :
    ∃ s : ℕ → ℝ, ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z)) ↔
      z ∈ Icc (0 : ℝ) 1 := by
  exact realizeClosed _ isClosed_Icc ⟨0, le_rfl, zero_le_one⟩

abbrev ClosedUnitSubsequenceLimitSet := exercise_2_11_12

theorem note_2_11_13 (s : ℕ → ℝ)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 0) := by
  have hs : Ioo (0 : ℝ) 1 ⊆ {z | MapClusterPt z atTop s} :=
    fun z hz => (exercise_2_11_29 s z).mpr (h z hz)
  have hc : IsClosed {z | MapClusterPt z atTop s} := isClosed_setOf_clusterPt
  apply (exercise_2_11_29 s 0).mp
  apply closure_minimal hs hc
  rw [closure_Ioo zero_ne_one]
  exact ⟨le_rfl, zero_le_one⟩

abbrev InteriorLimitsForceZeroLimitPoint := note_2_11_13

theorem exercise_2_11_13 :
    ¬ ∃ s : ℕ → ℝ, ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 z)) ↔
      z ∈ Ioo (0 : ℝ) 1 := by
  rintro ⟨s, h⟩
  have hz := note_2_11_13 s (fun z hz => (h z).mpr hz)
  exact (lt_irrefl (0 : ℝ)) ((h 0).mp hz).1

abbrev OpenUnitIntervalCannotBeLimitSet := exercise_2_11_13

theorem exercise_2_11_14 (s : ℕ → ℝ)
    (h : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l)) :
    Tendsto (fun n => |s n|) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  by_contra hn
  have hf : ∃ᶠ n in atTop, s n ∈ Icc (-b) b :=
    (not_eventually.mp hn).mono fun _ h' => abs_le.mp (not_le.mp h').le
  obtain ⟨l, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq' hf
  exact h ⟨φ, hφ, l, ht⟩

abbrev NoFiniteSubsequenceLimitForcesEscape := exercise_2_11_14

theorem exercise_2_11_21 (s : ℕ → ℝ) (x : ℝ) (hx : IsLUB (range s) x)
    (hs : ∀ n, s n < x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 x) := by
  have hn : x ∉ range s := by
    rintro ⟨n, rfl⟩
    exact (lt_irrefl _) (hs n)
  obtain ⟨u, hu, _, ht, hr⟩ := hx.exists_seq_strictMono_tendsto_of_notMem hn (range_nonempty s)
  choose i hi using hr
  have he : s ∘ i = u := funext hi
  have hmono : StrictMono (s ∘ i) := he.symm ▸ hu
  have hinj : Function.Injective i := fun _ _ h => hmono.injective (congrArg s h)
  obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop hinj.nat_tendsto_atTop
  refine ⟨i ∘ φ, hφ', hmono.comp hφ, ?_⟩
  change Tendsto ((s ∘ i) ∘ φ) atTop (𝓝 x)
  rw [he]
  exact ht.comp hφ.tendsto_atTop

abbrev ApproachUnattainedSupremum := exercise_2_11_21

theorem exercise_2_11_8_f (s : ℕ → ℝ)
    (hr : range s = {x | x ∈ Ioo (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x}) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (s ∘ φ) ∧ Tendsto (s ∘ φ) atTop (𝓝 1) := by
  have hi (n : ℕ) : s n < 1 := by
    have hn : s n ∈ range s := mem_range_self _
    rw [hr] at hn
    exact hn.1.2
  apply exercise_2_11_21 s 1 _ hi
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (hi i).le
  · intro a ha
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt (show (0 : ℝ) < 1 by norm_num) h)
    have hmem : (q : ℝ) ∈ range s := by
      rw [hr]
      exact ⟨⟨(max_lt_iff.mp hq).1, hq'⟩, q, rfl⟩
    exact (max_lt_iff.mp hq).2.not_ge (ha hmem)

abbrev RationalEnumerationIncreasingToOne := exercise_2_11_8_f

theorem exercise_2_11_22 (s : ℕ → ℝ) (y x : ℝ) (hy : IsGLB (range s) y)
    (hx : IsLUB (range s) x) (hs : ∀ n, y < s n ∧ s n < x) :
    ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      Tendsto (s ∘ φ) atTop (𝓝 x) ∧ Tendsto (s ∘ ψ) atTop (𝓝 y) ∧
      Tendsto (fun n => |s (φ n) - s (ψ n)|) atTop (𝓝 (x - y)) := by
  obtain ⟨φ, hφ, _, hφx⟩ := exercise_2_11_21 s x hx (fun n => (hs n).2)
  have hn : y ∉ range s := by
    rintro ⟨n, rfl⟩
    exact (lt_irrefl _) (hs n).1
  obtain ⟨u, hu, _, ht, hr⟩ := hy.exists_seq_strictAnti_tendsto_of_notMem hn (range_nonempty s)
  choose i hi using hr
  have he : s ∘ i = u := funext hi
  have hinj : Function.Injective i := by
    intro n m h
    exact hu.injective ((hi n).symm.trans ((congrArg s h).trans (hi m)))
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hinj.nat_tendsto_atTop
  have hψy : Tendsto ((s ∘ i) ∘ ψ) atTop (𝓝 y) := by
    rw [he]
    exact ht.comp hψ.tendsto_atTop
  refine ⟨φ, i ∘ ψ, hφ, hψ', hφx, hψy, ?_⟩
  have hyx := (hs 0).1.trans (hs 0).2
  simpa only [Function.comp_apply, abs_of_pos (sub_pos.mpr hyx)] using (hφx.sub hψy).abs

abbrev SelectionsApproachFullDiameter := exercise_2_11_22

theorem exercise_2_11_25 (s : ℕ → ℝ) (hb : BddAbove (range s) ∧ BddBelow (range s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, Tendsto (s ∘ φ) atTop (𝓝 l) := by
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hb
  let Good (p : ℝ × ℝ) := ∃ᶠ i in atTop, s i ∈ Icc p.1 p.2
  have start : Good (a, b) := Frequently.of_forall fun i =>
    ⟨ha (mem_range_self i), hb (mem_range_self i)⟩
  have half (p : Subtype Good) : ∃ q : Subtype Good,
      p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2 - p.val.1) * (1 / 2) := by
    let c := (p.val.1 + p.val.2) / 2
    have hf : ∃ᶠ i in atTop, s i ∈ Icc p.val.1 c ∨ s i ∈ Icc c p.val.2 := by
      apply (show ∃ᶠ i in atTop, s i ∈ Icc p.val.1 p.val.2 from p.property).mono
      intro i hi
      rcases le_total (s i) c with h | h
      · exact .inl ⟨hi.1, h⟩
      · exact .inr ⟨h, hi.2⟩
    obtain ⟨_, h₁, h₂⟩ :=
      (show ∃ᶠ i in atTop, s i ∈ Icc p.val.1 p.val.2 from p.property).exists
    rcases frequently_or_distrib.mp hf with hl | hr
    · refine ⟨⟨(p.val.1, c), hl⟩, le_rfl, ?_, ?_⟩ <;> dsimp [c] <;> linarith
    · refine ⟨⟨(c, p.val.2), hr⟩, ?_, le_rfl, ?_⟩ <;> dsimp [c] <;> linarith
  choose advance hnext using half
  let p (n : ℕ) := advance^[n] (⟨(a, b), start⟩ : Subtype Good)
  let u (n : ℕ) := (p n).val.1
  let v (n : ℕ) := (p n).val.2
  have step (n : ℕ) : u n ≤ u (n + 1) ∧ v (n + 1) ≤ v n ∧
      v (n + 1) - u (n + 1) = (v n - u n) * (1 / 2) := by
    have e : p (n + 1) = advance (p n) := Function.iterate_succ_apply' _ _ _
    unfold u v
    rw [e]
    exact hnext _
  have hu : Monotone u := monotone_nat_of_le_succ (fun n => (step n).1)
  have hv : Antitone v := antitone_nat_of_succ_le (fun n => (step n).2.1)
  have hf (n : ℕ) : ∃ᶠ i in atTop, s i ∈ Icc (u n) (v n) := (p n).property
  have huv : u ≤ v := by
    intro n
    obtain ⟨_, hl, hr⟩ := (hf n).exists
    exact hl.trans hr
  have hw (n : ℕ) : v n - u n = (b - a) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      change b - a = (b - a) * (1 / 2 : ℝ) ^ 0
      rw [pow_zero, mul_one]
    | succ n ih => rw [(step n).2.2, ih, pow_succ, mul_assoc]
  let l := ⨆ n, u n
  have hl (n : ℕ) : l ∈ Icc (u n) (v n) :=
    mem_iInter.mp (hu.ciSup_mem_iInter_Icc_of_antitone hv huv) n
  have ht : Tendsto (fun n => v n - u n) atTop (𝓝 0) := by
    simp_rw [hw]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (b - a)
  have hc : MapClusterPt l atTop s := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε he
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    change v n - u n < ε at hn
    apply (hf n).mono
    intro i hi
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.1, hi.2, (hl n).1, (hl n).2]
  obtain ⟨φ, hφ, htφ⟩ := hc.tendsto_subseq
  exact ⟨φ, hφ, l, htφ⟩

abbrev BolzanoWeierstrassByNestedBisection := exercise_2_11_25

end Bruckner.ElementaryRealAnalysis.Chapter02
