import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §13.12.4. Finite nets and Cauchy subsequences. Row `n` is the
book's row `n + 1`. The diagonal is eventually a subsequence of each
row, not necessarily a subsequence of every row from its first term. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric TopologicalSpace
open scoped Topology

variable {X : Type*} [MetricSpace X] {S T : Set X}

abbrev definition_13_95 (S : Set X) := TotallyBounded S
abbrev TotalBoundedness := @definition_13_95

theorem definition_13_95_iff (S : Set X) :
    TotallyBounded S ↔ ∀ ε > (0 : ℝ), ∃ F : Set X, F.Finite ∧ S ⊆ ⋃ y ∈ F, ball y ε :=
  Metric.totallyBounded_iff

abbrev TotalBoundednessByAmbientNets := @definition_13_95_iff

theorem p914_l10 (h : IsCompact (Set.univ : Set X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Set X, F.Finite ∧ (Set.univ : Set X) ⊆ ⋃ y ∈ F, ball y ε :=
  (definition_13_95_iff _).mp h.totallyBounded ε hε

abbrev CompactSpaceHasFiniteNets := @p914_l10

theorem p914_l13 :
    TotallyBounded (Set.univ : Set X) ↔
      ∀ ε > (0 : ℝ), ∃ F : Set X, F.Finite ∧ (⋃ y ∈ F, ball y ε) = univ := by
  simp only [definition_13_95_iff, univ_subset_iff]

abbrev TotalBoundednessOfTheWholeSpaceByNets := @p914_l13

theorem note_364 {ε : ℝ} {F : Set X} (hf : F.Finite)
    (hc : S ⊆ ⋃ y ∈ F, ball y (ε / 2)) :
    ∃ G ⊆ S, G.Finite ∧ S ⊆ ⋃ z ∈ G, ball z ε := by
  classical
  let A := {y ∈ F | ∃ z ∈ S, z ∈ ball y (ε / 2)}
  have hA : A.Finite := hf.subset fun _ hy => hy.1
  have pick (y : A) : ∃ z ∈ S, z ∈ ball y.val (ε / 2) := y.property.2
  choose z hzs hz using pick
  haveI := hA.to_subtype
  refine ⟨range z, range_subset_iff.mpr hzs, finite_range _, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  let a : A := ⟨y, hy, x, hx, hxy⟩
  refine mem_iUnion₂.mpr ⟨z a, mem_range_self a, mem_ball.mpr ?_⟩
  have hz' : dist (z a) y < ε / 2 := mem_ball.mp (hz a)
  linarith [mem_ball.mp hxy, dist_triangle_right x (z a) y]

abbrev RecenterHalfNetsInsideTheSet := @note_364

theorem exercise_13_12_35 (S : Set X) :
    TotallyBounded S ↔ ∀ ε > (0 : ℝ), ∃ F ⊆ S, F.Finite ∧ S ⊆ ⋃ y ∈ F, ball y ε := by
  rw [definition_13_95_iff]
  constructor
  · intro h ε hε
    obtain ⟨F, hf, hc⟩ := h _ (half_pos hε)
    exact note_364 hf hc
  · intro h ε hε
    obtain ⟨F, _, hf, hc⟩ := h ε hε
    exact ⟨F, hf, hc⟩

abbrev TotalBoundednessByInternalNets := @exercise_13_12_35

theorem exercise_13_12_37 (h : S ⊆ T) (ht : TotallyBounded T) : TotallyBounded S :=
  ht.subset h

abbrev SubsetOfTotallyBoundedIsTotallyBounded := @exercise_13_12_37

theorem exercise_13_12_38 (hs : TotallyBounded S) : TotallyBounded (closure S) :=
  hs.closure

abbrev ClosureOfTotallyBoundedIsTotallyBounded := @exercise_13_12_38

theorem p914_l25 (h : ¬ TotallyBounded S) :
    ∃ ε > (0 : ℝ), ∀ F : Set X, F.Finite → ∃ x ∈ S, ∀ y ∈ F, ε ≤ dist x y := by
  rw [definition_13_95_iff] at h
  obtain ⟨ε, hn⟩ := not_forall.mp h
  obtain ⟨hε, hn⟩ := Classical.not_imp.mp hn
  refine ⟨ε, hε, fun F hf => ?_⟩
  obtain ⟨x, hx, hout⟩ := not_subset.mp (show ¬ S ⊆ ⋃ y ∈ F, ball y ε from
    fun hc => hn ⟨F, hf, hc⟩)
  exact ⟨x, hx, fun y hy => le_of_not_gt fun hxy =>
    hout (mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr hxy⟩)⟩

abbrev FailureOfFiniteApproximation := @p914_l25

theorem p915_l04 (h : ¬ TotallyBounded S) :
    ∃ ε > (0 : ℝ), ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧
      ∀ m n, m < n → ε ≤ dist (u n) (u m) := by
  obtain ⟨ε, hε, hfar⟩ := p914_l25 h
  obtain ⟨u, hu⟩ := Set.seq_of_forall_finite_exists
    (P := fun x F => x ∈ S ∧ ∀ y ∈ F, ε ≤ dist x y) hfar
  exact ⟨ε, hε, u, fun n => (hu n).1, fun m n hmn => (hu n).2 _ ⟨m, hmn, rfl⟩⟩

abbrev GreedySeparatedSequence := @p915_l04

theorem p915_l10 {ε : ℝ} (hε : 0 < ε) {u : ℕ → X}
    (hu : ∀ m n, m < n → ε ≤ dist (u n) (u m)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ CauchySeq (u ∘ φ) := by
  intro hc
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  exact (hu _ _ (hφ (Nat.lt_succ_self N))).not_gt (hN (N + 1) N.le_succ N le_rfl)

abbrev PositiveSeparationPreventsCauchyExtraction := @p915_l10

theorem p915_l11_counterexample :
    (¬ ∃ F : Set ℝ, F.Finite ∧ univ ⊆ ⋃ y ∈ F, ball y 1) ∧
    (∀ m n : ℕ, m < n → (n : ℝ) ∉ ball (m : ℝ) 1) ∧
    (∀ m : ℕ, ¬ (1 : ℝ) < dist ((m + 1 : ℕ) : ℝ) (m : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨F, hf, hc⟩
    have hb : Bornology.IsBounded (⋃ y ∈ F, ball y 1) :=
      (Bornology.isBounded_biUnion hf).mpr fun _ _ => Metric.isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℝ (hb.subset hc)
  · intro m n hmn
    have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
    rw [mem_ball, Real.dist_eq, not_lt]
    exact le_trans (by linarith : (1 : ℝ) ≤ n - (m : ℝ)) (le_abs_self _)
  · intro m
    simp [Real.dist_eq]

abbrev MissingAnOpenBallAllowsEquality := p915_l11_counterexample

theorem p915_l11_corrected (h : ¬ TotallyBounded S) :
    ∃ δ > (0 : ℝ), ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧
      ∀ m n, m < n → δ < dist (u n) (u m) := by
  obtain ⟨ε, hε, u, hu, hsep⟩ := p915_l04 h
  exact ⟨ε / 2, half_pos hε, u, hu, fun m n hmn => (half_lt_self hε).trans_le (hsep m n hmn)⟩

abbrev StrictSeparationAtHalfTheRadius := @p915_l11_corrected

theorem p915_l14 (hs : TotallyBounded S) {u : ℕ → X} (hu : ∀ n, u n ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, ∀ k, u (φ k) ∈ ball c r := by
  obtain ⟨F, hf, hc⟩ := (definition_13_95_iff _).mp hs r hr
  have h : ∃ᶠ n in atTop, ∃ c ∈ F, u n ∈ ball c r :=
    Frequently.of_forall fun n => by
      simpa only [mem_iUnion₂, exists_prop] using hc (hu n)
  obtain ⟨c, _, hfreq⟩ := (frequently_exists_finite hf).mp h
  obtain ⟨φ, hm, hφ⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => u n ∈ ball c r) fun N => by
      obtain ⟨n, hn, hm⟩ := frequently_atTop.mp hfreq (N + 1)
      exact ⟨n, hn, hm⟩
  exact ⟨φ, hm, c, hφ⟩

abbrev SubsequenceInsideOneSmallBall := @p915_l14

theorem p915_l17_counterexample :
    (-(3 / 8) : ℝ) ∈ ball (0 : ℝ) (1 / 2) ∧
      (3 / 8 : ℝ) ∈ ball (0 : ℝ) (1 / 2) ∧
      (1 / 2 : ℝ) < dist (-(3 / 8) : ℝ) (3 / 8) ∧
      ∀ x : ↥({0} : Set ℝ), ∀ r : ℝ, diam (ball x r) ≠ 1 / 2 := by
  refine ⟨by norm_num [mem_ball, Real.dist_eq], by norm_num [mem_ball, Real.dist_eq],
    by norm_num [Real.dist_eq], fun x r => ?_⟩
  have hs : (ball x r).Subsingleton := by
    intro a _ b _
    exact Subtype.ext ((mem_singleton_iff.mp a.property).trans
      (mem_singleton_iff.mp b.property).symm)
  rw [Metric.diam_subsingleton hs]
  norm_num

abbrev HalfRadiusDoesNotBoundDiameterByHalf := p915_l17_counterexample

theorem p915_l17_corrected (hs : TotallyBounded S) {u : ℕ → X} (hu : ∀ n, u n ∈ S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, (∀ k, u (φ k) ∈ ball c (1 / 4)) ∧
      diam (ball c (1 / 4)) ≤ 1 / 2 ∧ ∀ i j, dist (u (φ i)) (u (φ j)) < 1 / 2 := by
  obtain ⟨φ, hφ, c, hc⟩ := p915_l14 hs hu (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨φ, hφ, c, hc, (Metric.diam_ball (x := c) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
    (by norm_num), fun i j => ?_⟩
  linarith [mem_ball.mp (hc i), mem_ball.mp (hc j), dist_triangle_right (u (φ i)) (u (φ j)) c]

abbrev QuarterRadiusGivesHalfDiameterBound := @p915_l17_corrected

theorem note_366_counterexample :
    ∃ u : ℕ → ℝ, TotallyBounded (range u) ∧
      (∀ n : ℕ, StrictMono (fun k : ℕ => n + k)) ∧
      (∀ n k : ℕ, u ((n + 1) + k) = u (n + (k + 1))) ∧
      (∀ n k : ℕ, u (n + k) ∈ ball 0 (1 / ((n : ℝ) + 1))) ∧
      ¬ ∃ d : ℕ → ℝ, ∀ n, range d ⊆ range (fun k : ℕ => u (n + k)) := by
  let u (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
  have hanti : StrictAnti u := by
    intro i j hij
    have h : (i : ℝ) < j := by exact_mod_cast hij
    unfold u
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hball (n k : ℕ) : u (n + k) ∈ ball 0 (1 / ((n : ℝ) + 1)) := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (show 0 < u (n + k) by
      unfold u; positivity)]
    unfold u
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨u, (totallyBounded_Icc (0 : ℝ) 1).subset ?_,
    fun _ => strictMono_nat_of_lt_succ fun _ => by omega, fun n k => congrArg u (by omega),
    hball, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨by unfold u; positivity, ?_⟩
    exact (hanti.antitone (Nat.zero_le k)).trans (by norm_num [u])
  rintro ⟨d, hd⟩
  obtain ⟨i, hi⟩ := hd 0 (mem_range_self 0)
  obtain ⟨j, hj⟩ := hd (i + 1) (mem_range_self 0)
  have he : 0 + i = i + 1 + j := hanti.injective (hi.trans hj.symm)
  omega

abbrev NestedTailsNeedNotAdmitACommonSubsequence := note_366_counterexample

theorem note_366_corrected (hs : TotallyBounded S) {u : ℕ → X} (hu : ∀ n, u n ∈ S) :
    ∃ row : ℕ → ℕ → ℕ, (∀ n, StrictMono (row n)) ∧
      (∀ n, ∃ g : ℕ → ℕ, StrictMono g ∧ row (n + 1) = row n ∘ g) ∧
      (∀ n : ℕ, ∃ c, ∀ k, u (row n k) ∈ ball c (1 / ((n : ℝ) + 1))) ∧
      StrictMono (fun n => row n n) ∧
      (∀ n, ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ k, row (n + k) (n + k) = row n (g k)) ∧
      CauchySeq (fun n => u (row n n)) := by
  have step (n : ℕ) (f : ℕ → ℕ) :
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, ∀ k, u (f (g k)) ∈ ball c (1 / ((n : ℝ) + 1)) :=
    p915_l14 hs (u := u ∘ f) (fun k => hu _) (by positivity)
  choose g hg hball using step
  let row : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (g 0 id) (fun n f => f ∘ g (n + 1) f)
  have succ (n : ℕ) : row (n + 1) = row n ∘ g (n + 1) (row n) := rfl
  have hm (n) : StrictMono (row n) := by
    induction n with
    | zero => exact hg 0 id
    | succ n ih => rw [succ]; exact ih.comp (hg _ _)
  have hb (n : ℕ) : ∃ c, ∀ k, u (row n k) ∈ ball c (1 / ((n : ℝ) + 1)) := by
    cases n with
    | zero => exact hball 0 id
    | succ n => exact hball (n + 1) (row n)
  have hd : StrictMono (fun n => row n n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hm n ((Nat.lt_succ_self n).trans_le ((hg (n + 1) (row n)).id_le _))
  have nested : Antitone (fun n => range (row n)) := by
    apply antitone_nat_of_succ_le
    rintro n _ ⟨k, rfl⟩
    exact ⟨g (n + 1) (row n) k, rfl⟩
  refine ⟨row, hm, fun n => ⟨_, hg (n + 1) (row n), succ n⟩, hb, hd, ?_, ?_⟩
  · intro n
    have tail (k : ℕ) : ∃ j, row n j = row (n + k) (n + k) :=
      nested (Nat.le_add_right n k) (mem_range_self _)
    choose τ hτ using tail
    refine ⟨τ, fun {i j} hij => (hm n).lt_iff_lt.mp ?_, fun k => (hτ k).symm⟩
    rw [hτ i, hτ j]
    exact hd (Nat.add_lt_add_left hij n)
  · apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ) |>.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨c, hc⟩ := hb N
    have close (m : ℕ) (hm : N ≤ m) : dist (u (row m m)) c < ε / 2 := by
      obtain ⟨k, hk⟩ := nested hm (mem_range_self m)
      rw [← hk]
      exact (mem_ball.mp (hc k)).trans hN
    refine ⟨N, fun m hm n hn => ?_⟩
    linarith [close m hm, close n hn, dist_triangle_right (u (row m m)) (u (row n n)) c]

abbrev NestedBallRowsGiveACauchyDiagonal := @note_366_corrected

theorem exercise_13_12_43 (S : Set X) :
    TotallyBounded S ↔ ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  constructor
  · intro hs u hu
    obtain ⟨row, _, _, _, hd, _, hc⟩ := note_366_corrected hs hu
    exact ⟨fun n => row n n, hd, hc⟩
  · intro h
    by_contra hn
    obtain ⟨ε, hε, u, hu, hsep⟩ := p915_l04 hn
    obtain ⟨φ, hφ, hc⟩ := h u hu
    exact p915_l10 hε hsep hφ hc

abbrev TotalBoundedSetsByCauchySubsequences := @exercise_13_12_43

theorem theorem_13_96 :
    TotallyBounded (Set.univ : Set X) ↔
      ∀ u : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  rw [exercise_13_12_43]
  exact ⟨fun h u => h u (fun _ => mem_univ _), fun h u _ => h u⟩

abbrev TotallyBoundedSpacesByCauchySubsequences := @theorem_13_96

theorem p915_l25 (S : Set X) : IsCompact S ↔ IsComplete S ∧ TotallyBounded S :=
  isCompact_iff_totallyBounded_isComplete.trans and_comm

abbrev CompactSetsAreExactlyCompleteTotallyBoundedSets := @p915_l25

theorem theorem_13_97 :
    IsCompact (Set.univ : Set X) ↔ CompleteSpace X ∧ TotallyBounded (Set.univ : Set X) := by
  rw [p915_l25, completeSpace_iff_isComplete_univ]

abbrev CompactnessIffCompleteAndTotallyBounded := @theorem_13_97

theorem p915_l28 (h : IsCompact (Set.univ : Set X)) {u : ℕ → X} (hu : CauchySeq u) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨x, _, φ, hφ, ht⟩ := h.isSeqCompact (x := u) (fun _ => mem_univ _)
  exact ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ht⟩

abbrev CompactnessForcesCauchyConvergence := @p915_l28

theorem p915_l31 (h : IsCompact (Set.univ : Set X)) (u : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) ∧ ∃ x, Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, _, φ, hφ, ht⟩ := h.isSeqCompact (x := u) (fun _ => mem_univ _)
  exact ⟨φ, hφ, ht.cauchySeq, x, ht⟩

abbrev CompactnessGivesConvergentCauchySubsequences := @p915_l31

theorem p916_l04 [CompleteSpace X] (h : TotallyBounded (Set.univ : Set X)) (u : ℕ → X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨φ, hφ, hc⟩ := theorem_13_96.mp h u
  exact ⟨φ, hφ, cauchySeq_tendsto_of_complete hc⟩

abbrev CompletenessConvertsCauchySubsequencesToLimits := @p916_l04

theorem exercise_13_12_36 (S : Set X) :
    IsCompact S ↔ IsComplete S ∧ ∀ ε > (0 : ℝ), ∃ guards ⊆ S, guards.Finite ∧
      ∀ x ∈ S, ∃ y ∈ guards, dist x y < ε := by
  simp only [p915_l25, exercise_13_12_35, subset_def, mem_iUnion₂, exists_prop, mem_ball]

abbrev FiniteGuardsCharacterizeCompactCitiesGivenCompleteness := @exercise_13_12_36

theorem note_367 (h : TotallyBounded (Set.univ : Set X)) :
    ∃ F : ℕ → Set X, (∀ n, (F n).Finite) ∧
      (∀ n, (Set.univ : Set X) ⊆ ⋃ y ∈ F n, ball y (1 / ((n : ℝ) + 1))) ∧
      (⋃ n, F n).Countable ∧ Dense (⋃ n, F n) := by
  choose F hf hc using fun n : ℕ =>
    Metric.totallyBounded_iff.mp h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨F, hf, hc, countable_iUnion fun n => (hf n).countable, fun x => ?_⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ) |>.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc n (mem_univ x))
  exact ⟨y, mem_iUnion.mpr ⟨n, hy⟩, (mem_ball.mp hxy).trans hn⟩

abbrev CountableUnionOfShrinkingFiniteNetsIsDense := @note_367

theorem exercise_13_12_45 (h : TotallyBounded (Set.univ : Set X)) : SeparableSpace X := by
  obtain ⟨F, _, _, hc, hd⟩ := note_367 h
  exact ⟨⟨_, hc, hd⟩⟩

abbrev TotallyBoundedMetricSpacesAreSeparable := @exercise_13_12_45

end Bruckner.ElementaryRealAnalysis.Chapter13
