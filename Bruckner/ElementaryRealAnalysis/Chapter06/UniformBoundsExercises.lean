import Bruckner.ElementaryRealAnalysis.Chapter06.UniformBounds
import Mathlib.Topology.Order.LiminfLimsup

/-! §6.4.3, Note 155 and Problems 6.9.3–4. The limit starts at `F 1`;
tail indices and thresholds are actual positive indices, not their predecessors.
Closed tail sets include the domain constraint even at its endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped Topology

variable {a b : ℝ} {F : ℕ → ℝ → ℝ} {K : Set ℝ}

private theorem subintervalOfClosedCover {A : ℕ → Set ℝ} (hab : a < b)
    (hc : ∀ N, IsClosed (A N)) (hu : (⋃ N, A N) = Icc a b) :
    ∃ N c d, c < d ∧ Icc c d ⊆ A N := by
  have h : ∃ N, (interior (A N)).Nonempty := by
    by_contra hn
    have hnd (N : ℕ) : IsNowhereDense (A N) :=
      (hc N).isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp fun he => hn ⟨N, he⟩)
    have hm : IsMeagre (⋃ N, A N) := isMeagre_iUnion fun N => (hnd N).isMeagre
    rw [hu] at hm
    exact not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr hab)
      (hm.mono Ioo_subset_Icc_self)
  obtain ⟨N, hN⟩ := h
  obtain ⟨u, v, huv, hi⟩ := isOpen_interior.exists_Ioo_subset hN
  obtain ⟨c, huc, hcv⟩ := exists_between huv
  obtain ⟨d, hcd, hdv⟩ := exists_between hcv
  exact ⟨N, c, d, hcd, (Icc_subset_Ioo huc hdv).trans (hi.trans interior_subset)⟩

private theorem closedTailSet (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc a b))
    (hK : IsClosed K) {N : ℕ} (hN : 0 < N) :
    IsClosed {x ∈ Icc a b | ∀ n ≥ N, F n x ∈ K} := by
  have he : {x ∈ Icc a b | ∀ n ≥ N, F n x ∈ K} =
      ⋂ n ∈ Ici N, Icc a b ∩ (F n ⁻¹' K) := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_Ici, mem_inter_iff, mem_preimage]
    exact ⟨fun h n hn => ⟨h.1, h.2 n hn⟩, fun h => ⟨(h N le_rfl).1, fun n hn => (h n hn).2⟩⟩
  rw [he]
  exact isClosed_biInter fun n hn =>
    (hc n (hN.trans_le hn)).preimage_isClosed_of_isClosed isClosed_Icc hK

theorem exercise_6_4_6 {f : ℝ → ℝ} (hab : a < b)
    (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc a b))
    (hl : ∀ x ∈ Icc a b, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 (f x))) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc a b ∧ GloballyBoundedOn f (Icc c d) := by
  let A := fun N : ℕ => {x ∈ Icc a b | ∀ n : ℕ, n ≥ 1 → |F n x| ≤ (N : ℝ) + 1}
  have hA : ∀ N, IsClosed (A N) := fun N =>
    closedTailSet hc (K := {y : ℝ | |y| ≤ (N : ℝ) + 1})
      (p383_l30 continuous_id ((N : ℝ) + 1)) (N := 1) Nat.one_pos
  have hu : (⋃ N, A N) = Icc a b := by
    refine Subset.antisymm (iUnion_subset fun _ _ hx => hx.1) ?_
    intro x hx
    have ht := (tendsto_add_atTop_iff_nat (f := fun n => F n x) 1).mp (hl x hx)
    obtain ⟨M, hM⟩ := ht.abs.bddAbove_range
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨N, hx, fun n _ =>
      (hM (mem_range_self n)).trans (hN.trans (lt_add_one _)).le⟩
  obtain ⟨N, c, d, hcd, hi⟩ := subintervalOfClosedCover hab hA hu
  refine ⟨c, d, hcd, fun _ hx => (hi hx).1, (N : ℝ) + 1, ?_⟩
  intro x hx
  exact le_of_tendsto' (hl x (hi hx).1).abs fun n => (hi hx).2 (n + 1) (Nat.succ_pos n)

abbrev PointwiseLimitIsBoundedOnSomeSubinterval := @exercise_6_4_6

private theorem tailCover
    (h : ∀ x ∈ Icc a b, ∀ᶠ n : ℕ in atTop, F (n + 1) x ∈ K) :
    (⋃ N : ℕ, {x ∈ Icc a b | ∀ n ≥ N + 1, F n x ∈ K}) = Icc a b := by
  refine Subset.antisymm (iUnion_subset fun _ _ hx => hx.1) ?_
  intro x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h x hx)
  refine mem_iUnion.mpr ⟨N, hx, ?_⟩
  intro n hn
  cases n with
  | zero => exact ((Nat.succ_pos N).not_ge hn).elim
  | succ m => exact hN m (Nat.le_of_succ_le_succ hn)

private theorem uniformTailOnSubinterval (hab : a < b)
    (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc a b)) (hK : IsClosed K)
    (hu : (⋃ N : ℕ, {x ∈ Icc a b | ∀ n ≥ N + 1, F n x ∈ K}) = Icc a b) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc a b ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x ∈ Icc c d, F n x ∈ K := by
  obtain ⟨N, c, d, hcd, hi⟩ :=
    subintervalOfClosedCover hab (fun N => closedTailSet hc hK (Nat.succ_pos N)) hu
  exact ⟨c, d, hcd, fun _ hx => (hi hx).1, N + 1, Nat.succ_pos N,
    fun n hn _ hx => (hi hx).2 n hn⟩

theorem note_155
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 0)) :
    (⋃ N : ℕ, {x ∈ Icc (0 : ℝ) 1 | ∀ n ≥ N + 1, |F n x| ≤ 1}) = Icc (0 : ℝ) 1 := by
  apply tailCover (F := F) (K := {y : ℝ | |y| ≤ 1})
  intro x hx
  exact (hl x hx).abs.eventually_le_const (by rw [abs_zero]; exact zero_lt_one)

abbrev UnitTailSetsCoverUnitInterval := @note_155

theorem exercise_6_4_7
    (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc (0 : ℝ) 1))
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 0)) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc (0 : ℝ) 1 ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x ∈ Icc c d, |F n x| ≤ 1 :=
  uniformTailOnSubinterval zero_lt_one hc (K := {y : ℝ | |y| ≤ 1})
    (p383_l30 continuous_id 1) (note_155 hl)

abbrev EventualUnitBoundOnASubinterval := @exercise_6_4_7

theorem exercise_6_4_8 :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => G (n + 1) x) atTop (𝓝 0)) ∧
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc (0 : ℝ) 1 →
        ∀ N : ℕ, ∃ x ∈ Icc c d, ∃ n > N, G n x > 1 := by
  let q := (Denumerable.eqv ℚ).symm
  refine ⟨RationalTailHeight q, ?_, ?_⟩
  · intro x _
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ range ((↑) : ℚ → ℝ)
    · obtain ⟨r, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := q.surjective r
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [example_6_12_rational, if_neg (Nat.lt_succ_of_le hn).not_ge]
    · exact Eventually.of_forall fun n => (example_6_12_irrational q (n + 1) hx).symm
  · intro c d hcd _ N
    obtain ⟨x, hx, hgt⟩ := example_6_12_unbounded q (N + 1) hcd 1
    exact ⟨x, Ioo_subset_Icc_self hx, N + 1, Nat.lt_succ_self N, hgt⟩

abbrev DiscontinuousNullSequenceExceedsOneOnEveryIntervalTail := exercise_6_4_8

theorem exercise_6_9_3 (hab : a < b)
    (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc a b))
    (hl : ∀ x ∈ Icc a b, Tendsto (fun n : ℕ => F (n + 1) x) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc a b ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x ∈ Icc c d, |F n x| < ε := by
  let K := {y : ℝ | |y| ≤ ε / 2}
  have he (x : ℝ) (hx : x ∈ Icc a b) : ∀ᶠ n : ℕ in atTop, F (n + 1) x ∈ K :=
    (hl x hx).abs.eventually_le_const (by rw [abs_zero]; exact half_pos hε)
  obtain ⟨c, d, hcd, hi, N, hN, ht⟩ :=
    uniformTailOnSubinterval hab hc (K := K) (p383_l30 continuous_id (ε / 2))
      (tailCover (F := F) (K := K) he)
  exact ⟨c, d, hcd, hi, N, hN, fun n hn x hx =>
    lt_of_le_of_lt (ht n hn x hx) (half_lt_self hε)⟩

abbrev PointwiseNullTailBelowAnyToleranceOnASubinterval := @exercise_6_9_3

theorem exercise_6_9_4 (hab : a < b)
    (hc : ∀ n : ℕ, 0 < n → ContinuousOn (F n) (Icc a b))
    (hl : ∀ x ∈ Icc a b, Tendsto (fun n : ℕ => F (n + 1) x) atTop atTop)
    (M : ℝ) (hM : 0 < M) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Icc a b ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x ∈ Icc c d, F n x > M := by
  have he (x : ℝ) (hx : x ∈ Icc a b) : ∀ᶠ n : ℕ in atTop, F (n + 1) x ∈ Ici (M + M) :=
    (hl x hx).eventually (eventually_ge_atTop (M + M))
  obtain ⟨c, d, hcd, hi, N, hN, ht⟩ :=
    uniformTailOnSubinterval hab hc (K := Ici (M + M)) isClosed_Ici
      (tailCover (F := F) (K := Ici (M + M)) he)
  exact ⟨c, d, hcd, hi, N, hN,
    fun n hn x hx => (lt_add_of_pos_right M hM).trans_le (ht n hn x hx)⟩

abbrev PointwiseDivergentTailAboveAnyLevelOnASubinterval := @exercise_6_9_4

end Bruckner.ElementaryRealAnalysis.Chapter06
