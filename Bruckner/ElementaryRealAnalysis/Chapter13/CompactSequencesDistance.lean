import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceHilbert
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-! Exercises 13.12.9–10 and Note 359. A compact set must be nonempty
to contain a nearest point. Even a compact singleton need not realize
its distance to a nonempty closed complete set in a general metric space. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] {K E F : Set X}

theorem exercise_13_12_9_counterexample :
    IsCompact (∅ : Set ℝ) ∧ ¬ ∃ k ∈ (∅ : Set ℝ), dist k 0 = infDist 0 (∅ : Set ℝ) :=
  ⟨isCompact_empty, fun ⟨_, hk, _⟩ => hk⟩

abbrev EmptyCompactSetHasNoNearestPoint := exercise_13_12_9_counterexample

theorem exercise_13_12_9_nonempty (hc : IsCompact K) (hne : K.Nonempty) (x : X) :
    ∃ k ∈ K, dist k x = infDist x K := by
  obtain ⟨k, hk, he⟩ := hc.exists_infDist_eq_dist hne x
  exact ⟨k, hk, (dist_comm k x).trans he.symm⟩

abbrev NonemptyCompactSetHasANearestPoint := @exercise_13_12_9_nonempty

private theorem reciprocalPositive13 (n : ℕ) : 0 < unitFraction13 n := by
  unfold unitFraction13
  positivity

private theorem missingMinimum13 (x : X) (a : ℕ → X) (ha : ∀ n, a n ∈ K)
    (hd : ∀ n, dist (a n) x = 1 + unitFraction13 n)
    (hgt : ∀ y ∈ K, 1 < dist y x) :
    ¬ IsCompact K ∧ infDist x K = 1 ∧ ∀ y ∈ K, infDist x K < dist y x := by
  have hn : K.Nonempty := ⟨_, ha 0⟩
  have hlim : Tendsto (fun n => 1 + unitFraction13 n) atTop (𝓝 1) := by
    simpa only [add_zero] using unitFraction13_tendsto.const_add 1
  have he : infDist x K = 1 := by
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) ((le_infDist hn).mpr ?_)
    · rw [← hd n, dist_comm]
      exact infDist_le_dist_of_mem (ha n)
    · intro y hy
      rw [dist_comm]
      exact (hgt y hy).le
  have hlt : ∀ y ∈ K, infDist x K < dist y x := by rw [he]; exact hgt
  refine ⟨fun hc => ?_, he, hlt⟩
  obtain ⟨k, hk, heq⟩ := exercise_13_12_9_nonempty hc hn x
  exact (hlt k hk).ne heq.symm

abbrev note_359_space := ↥(insert (-1 : ℝ) (range unitFraction13))
abbrev ReciprocalSpaceWithMinusOne := note_359_space

theorem note_359_a :
    ∃ x : note_359_space, ∃ K : Set note_359_space, x.val = -1 ∧
      K = {y | 0 ≤ y.val} ∧ K.Nonempty ∧ IsClosed K ∧ ¬ IsCompact K ∧
      infDist x K = 1 ∧ ∀ y ∈ K, infDist x K < dist y x := by
  let x : note_359_space := ⟨-1, mem_insert _ _⟩
  let a : ℕ → note_359_space :=
    fun n => ⟨unitFraction13 n, mem_insert_of_mem _ (mem_range_self n)⟩
  let K : Set note_359_space := {y | 0 ≤ y.val}
  have ha (n : ℕ) : a n ∈ K := (reciprocalPositive13 n).le
  have hc : IsClosed K := isClosed_le continuous_const continuous_subtype_val
  have hd (n : ℕ) : dist (a n) x = 1 + unitFraction13 n := by
    change dist (unitFraction13 n) (-1) = _
    rw [Real.dist_eq, abs_of_nonneg (by linarith [reciprocalPositive13 n])]
    ring
  have hgt (y : note_359_space) (hy : y ∈ K) : 1 < dist y x := by
    rcases mem_insert_iff.mp y.property with he | ⟨n, hn⟩
    · change 0 ≤ y.val at hy
      linarith
    · have hya : y = a n := Subtype.ext hn.symm
      rw [hya, hd]
      exact lt_add_of_pos_right _ (reciprocalPositive13 n)
  exact ⟨x, K, rfl, rfl, ⟨_, ha 0⟩, hc, missingMinimum13 x a ha hd hgt⟩

abbrev ClosedReciprocalsMissDistanceOneFromMinusOne := note_359_a

theorem exercise_13_12_9_closed :
    ∃ K : Set note_359_space, K.Nonempty ∧ IsClosed K ∧ ¬ IsCompact K ∧
      ∃ x, ¬ ∃ k ∈ K, dist k x = infDist x K := by
  obtain ⟨x, S, _, _, hn, hc, hnc, _, hlt⟩ := note_359_a
  exact ⟨S, hn, hc, hnc, x, fun ⟨k, hk, he⟩ => (hlt k hk).ne he.symm⟩

abbrev ClosedNoncompactSetCanLackANearestPoint := exercise_13_12_9_closed

theorem note_359_b :
    ∃ K : Set (lp (fun _ : ℕ => ℝ) ∞), K.Nonempty ∧ IsClosed K ∧ IsComplete K ∧
      ¬ IsCompact K ∧ infDist 0 K = 1 ∧ ∀ y ∈ K, infDist 0 K < dist y 0 := by
  let a : ℕ → SequenceLp13 ∞ :=
    fun n => lp.single (E := fun _ : ℕ => ℝ) ∞ n (1 + unitFraction13 n)
  have hpos (n : ℕ) : 1 < 1 + unitFraction13 n :=
    lt_add_of_pos_right _ (reciprocalPositive13 n)
  have hd (n : ℕ) : dist (a n) 0 = 1 + unitFraction13 n := by
    rw [dist_zero_right]
    unfold a
    rw [lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞), Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans (hpos n))]
  have hsep : Pairwise fun m n => 1 ≤ dist (a m) (a n) := by
    intro m n hmn
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (a m - a n) m)
    change 1 ≤ ‖a m m - a n m‖
    unfold a
    rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hmn, sub_zero, Real.norm_eq_abs]
    exact (hpos m).le.trans (le_abs_self _)
  have hc : IsClosed (range a) :=
    (Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one hsep).isClosed_range
  refine ⟨range a, ⟨_, mem_range_self 0⟩, hc, hc.isComplete,
    missingMinimum13 0 a (fun n => mem_range_self n) hd ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [hd]
  exact hpos n

abbrev CompleteSeparatedSpikesMissDistanceOneInSupSequences := note_359_b

theorem exercise_13_12_9_complete :
    ∃ K : Set (SequenceLp13 ∞), K.Nonempty ∧ IsComplete K ∧ ¬ IsCompact K ∧
      ¬ ∃ k ∈ K, dist k 0 = infDist 0 K := by
  obtain ⟨S, hn, _, hc, hnc, _, hlt⟩ := note_359_b
  exact ⟨S, hn, hc, hnc, fun ⟨k, hk, he⟩ => (hlt k hk).ne he.symm⟩

abbrev CompletenessDoesNotGuaranteeANearestPoint := exercise_13_12_9_complete

private theorem pairLowerBound13 {e f : X} (h : dist e f = sInf (image2 dist E F))
    {x y : X} (hx : x ∈ E) (hy : y ∈ F) : dist e f ≤ dist x y := by
  have hb : BddBelow (image2 dist E F) := by
    refine ⟨0, ?_⟩
    rintro r ⟨u, _, v, _, rfl⟩
    exact dist_nonneg
  rw [h]
  exact csInf_le hb (mem_image2_of_mem hx hy)

private theorem pairAttains13 {e f : X} (he : e ∈ E) (hf : f ∈ F)
    (h : ∀ x ∈ E, ∀ y ∈ F, dist e f ≤ dist x y) :
    dist e f = sInf (image2 dist E F) := by
  have hl : IsLeast (image2 dist E F) (dist e f) := by
    refine ⟨mem_image2_of_mem he hf, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  exact hl.csInf_eq.symm

/- The first assertion in 13.12.10 fails even with one set a singleton
and the other complete in a complete ambient space. -/
theorem exercise_13_12_10_counterexample :
    ∃ E F : Set (SequenceLp13 ∞), E.Nonempty ∧ F.Nonempty ∧ IsClosed E ∧ IsClosed F ∧
      IsCompact E ∧ IsComplete F ∧ ¬ IsCompact F ∧
      ¬ ∃ e ∈ E, ∃ f ∈ F, dist e f = sInf (image2 dist E F) := by
  obtain ⟨S, hn, hc, hp, hnc, _, hlt⟩ := note_359_b
  refine ⟨{0}, S, singleton_nonempty _, hn, isClosed_singleton, hc,
    isCompact_singleton, hp, hnc, ?_⟩
  rintro ⟨e, he, f, hf, hd⟩
  obtain rfl := mem_singleton_iff.mp he
  have hle : dist 0 f ≤ infDist 0 S :=
    (le_infDist hn).mpr fun _ hy => pairLowerBound13 hd (mem_singleton _) hy
  rw [dist_comm] at hle
  exact (hlt f hf).not_ge hle

abbrev OneCompactSetDoesNotEnsureANearestPair := exercise_13_12_10_counterexample

theorem exercise_13_12_10_both_compact (he : IsCompact E) (hf : IsCompact F)
    (hne : E.Nonempty) (hnf : F.Nonempty) :
    ∃ e ∈ E, ∃ f ∈ F, dist e f = sInf (image2 dist E F) := by
  obtain ⟨p, hp, hmin⟩ := (he.prod hf).exists_isMinOn (hne.prod hnf)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨p.1, hp.1, p.2, hp.2, pairAttains13 hp.1 hp.2 ?_⟩
  exact fun x hx y hy => isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩

abbrev TwoNonemptyCompactSetsRealizeTheirDistance := @exercise_13_12_10_both_compact

private theorem properNearestPair13 [ProperSpace X] (he : IsCompact E) (hf : IsClosed F)
    (hne : E.Nonempty) (hnf : F.Nonempty) :
    ∃ e ∈ E, ∃ f ∈ F, ∀ x ∈ E, ∀ y ∈ F, dist e f ≤ dist x y := by
  obtain ⟨e, hem, hmin⟩ := he.exists_isMinOn hne (continuous_infDist_pt F).continuousOn
  obtain ⟨f, hfm, hef⟩ := hf.exists_infDist_eq_dist hnf e
  refine ⟨e, hem, f, hfm, fun x hx y hy => ?_⟩
  rw [← hef]
  exact (isMinOn_iff.mp hmin x hx).trans (infDist_le_dist_of_mem hy)

theorem exercise_13_12_10_proper [ProperSpace X] (he : IsClosed E) (hf : IsClosed F)
    (hne : E.Nonempty) (hnf : F.Nonempty) (hc : IsCompact E ∨ IsCompact F) :
    ∃ e ∈ E, ∃ f ∈ F, dist e f = sInf (image2 dist E F) := by
  rcases hc with h | h
  · obtain ⟨e, hem, f, hfm, hmin⟩ := properNearestPair13 h hf hne hnf
    exact ⟨e, hem, f, hfm, pairAttains13 hem hfm hmin⟩
  · obtain ⟨f, hfm, e, hem, hmin⟩ := properNearestPair13 h he hnf hne
    refine ⟨e, hem, f, hfm, pairAttains13 hem hfm ?_⟩
    intro x hx y hy
    rw [dist_comm e f, dist_comm x y]
    exact hmin y hy x hx

abbrev OneCompactSetSufficesForNearestPairInProperSpaces := @exercise_13_12_10_proper

private theorem cylinderNoncompact13 (h : K.Nonempty) :
    ¬ IsCompact ((Set.univ : Set ℝ) ×ˢ K) := by
  intro hc
  obtain ⟨x, hx⟩ := h
  apply NormedSpace.unbounded_univ ℝ ℝ
  exact (hc.image continuous_fst).isBounded.subset fun r hr => ⟨(r, x), ⟨hr, hx⟩, rfl⟩

theorem exercise_13_12_10_noncompact :
    ∃ E F : Set (ℝ × SequenceLp13 ∞), E.Nonempty ∧ F.Nonempty ∧
      IsClosed E ∧ IsClosed F ∧ IsComplete E ∧ IsComplete F ∧
      ¬ IsCompact E ∧ ¬ IsCompact F ∧
      ¬ ∃ e ∈ E, ∃ f ∈ F, dist e f = sInf (image2 dist E F) := by
  obtain ⟨S, hn, hc, _, _, _, hlt⟩ := note_359_b
  let E := (Set.univ : Set ℝ) ×ˢ ({0} : Set (SequenceLp13 ∞))
  let F := (Set.univ : Set ℝ) ×ˢ S
  have he : IsClosed E := isClosed_univ.prod isClosed_singleton
  have hf : IsClosed F := isClosed_univ.prod hc
  refine ⟨E, F, univ_nonempty.prod (singleton_nonempty _), univ_nonempty.prod hn,
    he, hf, he.isComplete, hf.isComplete, cylinderNoncompact13 (singleton_nonempty _),
    cylinderNoncompact13 hn, ?_⟩
  rintro ⟨e, hem, f, hfm, hd⟩
  have hle : dist e f ≤ infDist 0 S := by
    apply (le_infDist hn).mpr
    intro y hy
    have hx : ((0 : ℝ), (0 : SequenceLp13 ∞)) ∈ E := ⟨mem_univ _, mem_singleton _⟩
    have hy' : ((0 : ℝ), y) ∈ F := ⟨mem_univ _, hy⟩
    simpa only [dist_prod_same_left] using pairLowerBound13 hd hx hy'
  have hgt := hlt f.2 hfm.2
  have he0 : e.2 = 0 := mem_singleton_iff.mp hem.2
  rw [Prod.dist_eq, he0, dist_comm (0 : SequenceLp13 ∞) f.2] at hle
  exact hgt.not_ge ((le_max_right _ _).trans hle)

abbrev TwoClosedCompleteNoncompactSetsMayLackANearestPair :=
  exercise_13_12_10_noncompact

end Bruckner.ElementaryRealAnalysis.Chapter13
