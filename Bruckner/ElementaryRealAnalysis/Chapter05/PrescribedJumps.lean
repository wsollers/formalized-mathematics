import Bruckner.ElementaryRealAnalysis.Chapter05.PrescribedJumpsSeries
import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Mathlib.Data.Rat.Encodable

/-! §5.9. Example 5.62 and Exercises 5.9.13–14, 5.9.22. The printed
endpoint value one requires a complete, infinite, repetition-free list.
For a list of length `n` the actual total is `1 - 1 / 2 ^ n`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter PrescribedJumps
open Chapter04 (RationalPoints)
open scoped Topology

variable {C : Set ℝ} {a b : ℝ}

namespace PrescribedJumps

theorem positions (hc : C.Countable) : Nonempty (C ↪ ℕ) := by
  rcases C.finite_or_infinite with hf | hi
  · obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf.to_subtype
    exact ⟨e.toEmbedding.trans Fin.valEmbedding⟩
  · letI : Countable C := hc.to_subtype
    letI : Infinite C := infinite_coe_iff.mpr hi
    obtain ⟨e⟩ : Nonempty (C ≃ ℕ) := nonempty_equiv_of_countable
    exact ⟨e.toEmbedding⟩

theorem continuous_off (e : C ↪ ℕ) {x : ℝ} (hx : x ∉ C) : ContinuousAt (p358_l19 e) x := by
  apply Metric.continuousAt_iff.mpr
  simpa only [Real.dist_eq] using note_139 e hx

theorem at_member (e : C ↪ ℕ) {E : Set ℝ} {x : ℝ} (hx : x ∈ C) (he : E ∈ 𝓝 x) :
    JumpAt (p358_l19 e) E x ∧ ¬ ContinuousWithinAt (p358_l19 e) E x := by
  have hj : JumpAt (p358_l19 e) E x :=
    ⟨mem_of_mem_nhds he, _, jump e ⟨x, hx⟩ he⟩
  exact ⟨hj, p354_l11 (Or.inl hj) (fun _ _ => rfl)⟩

theorem left_zero (h : C ⊆ Ioo a b) (e : C ↪ ℕ) : p358_l19 e a = 0 := by
  have he : step e a = fun _ => 0 := by
    funext c
    exact if_neg (h c.property).1.not_gt
  rw [p358_l19, he, tsum_zero]

theorem right_total (h : C ⊆ Ioo a b) (e : C ↪ ℕ) :
    p358_l19 e b = ∑' c : C, weight (e c) := by
  unfold p358_l19
  apply tsum_congr
  intro c
  exact if_pos (h c.property).2

theorem partial_total (n : ℕ) :
    (∑ i ∈ Finset.range n, weight i) = 1 - 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, weight, pow_succ, div_mul_eq_div_div]
    ring

end PrescribedJumps

theorem p358_l26_corrected (h : C ⊆ Ioo a b) (e : C ≃ ℕ) :
    p358_l19 e.toEmbedding a = 0 ∧ p358_l19 e.toEmbedding b = 1 := by
  refine ⟨left_zero h _, ?_⟩
  rw [right_total h]
  exact (e.tsum_eq weight).trans weight_sum.tsum_eq

abbrev InfiniteJumpListEndpointValues := @p358_l26_corrected

theorem p358_l26_finite (h : C ⊆ Ioo a b) {n : ℕ} (e : C ≃ Fin n) :
    p358_l19 (e.toEmbedding.trans Fin.valEmbedding) a = 0 ∧
    p358_l19 (e.toEmbedding.trans Fin.valEmbedding) b = 1 - 1 / (2 : ℝ) ^ n := by
  refine ⟨left_zero h _, ?_⟩
  rw [right_total h]
  refine (e.tsum_eq (fun i : Fin n => weight i.val)).trans ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range weight n, partial_total]

abbrev FiniteJumpListEndpointValues := @p358_l26_finite

theorem p358_l26_counterexample :
    ∃ e : (∅ : Set ℝ) ↪ ℕ, p358_l19 e 1 = 0 ∧ p358_l19 e 1 ≠ 1 := by
  obtain ⟨e⟩ := positions (C := (∅ : Set ℝ)) countable_empty
  have h : p358_l19 e 1 = 0 := left_zero (empty_subset (Ioo 1 2)) e
  exact ⟨e, h, h.trans_ne zero_ne_one⟩

abbrev EmptyJumpListHasZeroTotal := p358_l26_counterexample

/-- Changing the assigned positions really changes the function, even
when both assignments use all the same weights. -/
theorem p358_l26_order (h : C ⊆ Ioo a b) {e d : C ↪ ℕ}
    (he : EqOn (p358_l19 e) (p358_l19 d) (Icc a b)) : e = d := by
  apply Function.Embedding.ext
  intro c
  have hc := Icc_mem_nhds (h c.property).1 (h c.property).2
  obtain ⟨hr, hl, R, L, hR, hL, _, h₁⟩ := jump e c hc
  obtain ⟨_, _, R', L', hR', hL', _, h₂⟩ := jump d c hc
  haveI := hr
  haveI := hl
  have ht (S : Set ℝ) : p358_l19 e =ᶠ[𝓝[Icc a b ∩ S] (c : ℝ)] p358_l19 d :=
    (he.mono (show Icc a b ∩ S ⊆ Icc a b from inter_subset_left)).eventuallyEq_nhdsWithin
  have hw : weight (e c) = weight (d c) := by
    rw [← h₁, ← h₂, tendsto_nhds_unique (hR.congr' (ht _)) hR',
      tendsto_nhds_unique (hL.congr' (ht _)) hL']
  simp only [weight, one_div, inv_inj] at hw
  exact Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hw)

abbrev JumpSumDeterminesListingOrder := @p358_l26_order

theorem exercise_5_9_13 (h : C ⊆ Ioo a b) (e : C ↪ ℕ) :
    (∀ c : C, HasSignedJump (Icc a b) (p358_l19 e) c (1 / 2 ^ (e c + 1)) ∧
      ¬ ContinuousWithinAt (p358_l19 e) (Icc a b) c) ∧
    (∀ x ∈ Icc a b, x ∉ C → ContinuousWithinAt (p358_l19 e) (Icc a b) x) ∧
    MonotoneOn (p358_l19 e) (Icc a b) ∧
    (∀ I : Set ℝ, I ⊆ Icc a b → I.OrdConnected → I ⊆ closure C →
      StrictMonoOn (p358_l19 e) I) ∧
    (∀ I : Set ℝ, I ⊆ Icc a b → I.OrdConnected → Disjoint I C →
      ∀ x ∈ I, ∀ y ∈ I, p358_l19 e x = p358_l19 e y) ∧
    p358_l19 e a = 0 ∧ p358_l19 e b = ∑' c : C, 1 / (2 : ℝ) ^ (e c + 1) := by
  refine ⟨?_, fun _ _ hx => (continuous_off e hx).continuousWithinAt,
    (PrescribedJumps.monotone e).monotoneOn _, fun _ _ hi hd => strict_on e hi hd,
    fun _ _ hi hd _ hx _ hy => constant_on e hi hd hx hy, left_zero h e, right_total h e⟩
  intro c
  have hc := Icc_mem_nhds (h c.property).1 (h c.property).2
  exact ⟨jump e c hc, (at_member e c.property hc).2⟩

abbrev VerifyPrescribedJumpSum := @exercise_5_9_13

theorem example_5_62 (hc : C.Countable) (h : C ⊆ Ioo a b) :
    ∃ f : ℝ → ℝ, MonotoneOn f (Icc a b) ∧
      (∀ x ∈ C, JumpAt f (Icc a b) x) ∧
      ∀ x ∈ Icc a b, ¬ ContinuousWithinAt f (Icc a b) x ↔ x ∈ C := by
  obtain ⟨e⟩ := positions hc
  obtain ⟨hj, ho, hm, _⟩ := exercise_5_9_13 h e
  refine ⟨p358_l19 e, hm, ?_, ?_⟩
  · intro x hx
    exact ⟨Ioo_subset_Icc_self (h hx), _, (hj ⟨x, hx⟩).1⟩
  · intro x hx
    exact ⟨fun hn => Classical.byContradiction fun hn' => hn (ho x hx hn'),
      fun hc' => (hj ⟨x, hc'⟩).2⟩

abbrev MonotoneWithPrescribedCountableDiscontinuities := @example_5_62

theorem p358_l12 (hc : C.Countable) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x ∈ C, JumpAt f (Set.univ : Set ℝ) x) ∧
      ∀ x : ℝ, ¬ ContinuousAt f x ↔ x ∈ C := by
  obtain ⟨e⟩ := positions hc
  refine ⟨p358_l19 e, PrescribedJumps.monotone e,
    fun _ hx => (at_member e hx univ_mem).1, fun x => ⟨?_, ?_⟩⟩
  · intro hn
    by_contra hx
    exact hn (continuous_off e hx)
  · exact fun hx ht => (at_member e hx univ_mem).2 ht.continuousWithinAt

abbrev AnyCountableJumpSetOnTheLine := @p358_l12

theorem exercise_5_9_14 :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧
      (∀ x ∈ Ioo 0 1, x ∈ RationalPoints →
        JumpAt f (Icc 0 1) x ∧ ¬ ContinuousWithinAt f (Icc 0 1) x) ∧
      (∀ x ∈ Icc 0 1, Irrational x → ContinuousWithinAt f (Icc 0 1) x) ∧
      ContinuousWithinAt f (Icc 0 1) 0 ∧ ContinuousWithinAt f (Icc 0 1) 1 := by
  let C := Ioo (0 : ℝ) 1 ∩ RationalPoints
  have hc : C.Countable := (countable_range ((↑) : ℚ → ℝ)).mono inter_subset_right
  obtain ⟨e⟩ := positions hc
  obtain ⟨hj, ho, _⟩ := exercise_5_9_13 (show C ⊆ Ioo 0 1 from inter_subset_left) e
  refine ⟨p358_l19 e, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    have hq : (q : ℝ) ∈ C := ⟨⟨hx.1.trans_lt hxq, hqy.trans_le hy.2⟩, ⟨q, rfl⟩⟩
    exact increase e ⟨q, hq⟩ hxq.le hqy
  · intro x hx hq
    obtain ⟨hd, hn⟩ := hj ⟨x, hx, hq⟩
    exact ⟨⟨Ioo_subset_Icc_self hx, _, hd⟩, hn⟩
  · exact fun x hx hi => ho x hx (fun h => hi h.2)
  · exact ho 0 ⟨le_rfl, zero_le_one⟩ (fun h => (lt_irrefl _) h.1.1)
  · exact ho 1 ⟨zero_le_one, le_rfl⟩ (fun h => (lt_irrefl _) h.1.2)

abbrev StrictlyIncreasingWithInteriorRationalJumps := exercise_5_9_14

theorem p358_l13 :
    ∃ f : ℝ → ℝ, StrictMono f ∧
      (∀ x ∈ RationalPoints, JumpAt f (Set.univ : Set ℝ) x ∧ ¬ ContinuousAt f x) ∧
      ∀ x : ℝ, Irrational x → ContinuousAt f x := by
  obtain ⟨e⟩ := positions (C := RationalPoints) (countable_range ((↑) : ℚ → ℝ))
  refine ⟨p358_l19 e, ?_, ?_, fun _ hx => continuous_off e hx⟩
  · intro x y hxy
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    exact increase e ⟨q, q, rfl⟩ hxq.le hqy
  · intro x hx
    obtain ⟨hj, hn⟩ := at_member e hx univ_mem
    exact ⟨hj, fun ht => hn ht.continuousWithinAt⟩

abbrev StrictlyIncreasingWithRationalJumpsOnTheLine := p358_l13

theorem exercise_5_9_22 :
    ∃ f : ℝ → ℝ, Dense {x : ℝ | JumpAt f (Set.univ : Set ℝ) x} := by
  obtain ⟨f, _, hj, _⟩ := p358_l13
  exact ⟨f, Dense.mono (show RationalPoints ⊆ {x : ℝ | JumpAt f (Set.univ : Set ℝ) x}
    from fun x hx => (hj x hx).1) Rat.denseRange_cast⟩

abbrev FunctionWithDenseJumpDiscontinuities := exercise_5_9_22

end Bruckner.ElementaryRealAnalysis.Chapter05
