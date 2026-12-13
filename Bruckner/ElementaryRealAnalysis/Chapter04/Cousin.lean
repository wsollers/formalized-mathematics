import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.SuccPred
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-! §4.5.3. A partition uses the finite prefix `x 0, …, x n`; piece `i` here
is piece `i + 1` in the text. The bisection sequence starts at index zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

variable {a b c : ℝ} {C : Set (Set ℝ)}

abbrev p268_l04 (a b : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  0 < n ∧ x 0 = a ∧ x n = b ∧ ∀ i < n, x i < x (i + 1)

abbrev IntervalPartition := p268_l04

private theorem partitionUnion {n : ℕ} {x : ℕ → ℝ} (hn : 0 < n)
    (hx : StrictMonoOn x (Iic n)) :
    (⋃ i < n, Icc (x i) (x (i + 1))) = Icc (x 0) (x n) := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rw [biUnion_lt_succ (fun i => Icc (x i) (x (i + 1))) n]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [ih hn' (hx.mono (Iic_subset_Iic.mpr (Nat.le_succ n)))]
      exact Icc_union_Icc_eq_Icc
        (hx (Nat.zero_le _) (Nat.le_succ n) hn').le
        (hx (Nat.le_succ n) (mem_Iic.mpr le_rfl) (Nat.lt_succ_self n)).le

theorem p268_l06 {n : ℕ} {x : ℕ → ℝ} (hp : IntervalPartition a b n x) :
    Icc a b = (⋃ i < n, Icc (x i) (x (i + 1))) ∧
      ∀ i j : ℕ, i < j → j < n →
        Disjoint (Ioo (x i) (x (i + 1))) (Ioo (x j) (x (j + 1))) := by
  obtain ⟨hn, rfl, rfl, hx⟩ := hp
  have hm : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hx
  refine ⟨(partitionUnion hn hm).symm, ?_⟩
  intro i j hij hj
  have hle : i + 1 ≤ j := Nat.succ_le_of_lt hij
  have hsep : x (i + 1) ≤ x j := hm.monotoneOn (hle.trans hj.le) hj.le hle
  exact disjoint_left.mpr fun _ hi hj' => (not_lt_of_ge hsep) (hj'.1.trans hi.2)

abbrev PartitionUnionAndDisjointInteriors := @p268_l06

abbrev p268_l15 (C : Set (Set ℝ)) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
    ∀ i < n, Icc (x i) (x (i + 1)) ∈ C

abbrev ContainsIntervalPartition := p268_l15

theorem p268_l20 (E : Set ℝ) (C : Set (Set ℝ)) :
    E ⊆ ⋃₀ C ↔ ∀ x ∈ E, ∃ I ∈ C, x ∈ I := by
  exact ⟨fun h x hx => mem_sUnion.mp (h hx), fun h x hx => mem_sUnion.mpr (h x hx)⟩

abbrev CoverByPointMembership := p268_l20

abbrev definition_4_27 (C : Set (Set ℝ)) (a b : ℝ) : Prop :=
  (∀ I ∈ C, (∃ c d : ℝ, c < d ∧ I = Icc c d) ∧ I ⊆ Icc a b) ∧
    ∀ x ∈ Icc a b, ∃ δ : ℝ, 0 < δ ∧
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc a b → x ∈ Icc c d → d - c < δ → Icc c d ∈ C

abbrev CousinCover := definition_4_27

theorem p269_l04 (h₁ : ContainsIntervalPartition C a c)
    (h₂ : ContainsIntervalPartition C c b) : ContainsIntervalPartition C a b := by
  obtain ⟨m, x, ⟨hm, hx₀, hxm, hx⟩, hX⟩ := h₁
  obtain ⟨n, y, ⟨_, hy₀, hyn, hy⟩, hY⟩ := h₂
  let z (i : ℕ) := if i ≤ m then x i else y (i - m)
  have hleft (i : ℕ) (hi : i ≤ m) : z i = x i := if_pos hi
  have hright (j : ℕ) : z (m + j) = y j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [z, hxm, hy₀]
    · have hlt : m < m + j := Nat.lt_add_of_pos_right hj
      unfold z
      rw [if_neg (not_le.mpr hlt), Nat.add_sub_cancel_left]
  have hpieces : ∀ i < m + n, z i < z (i + 1) ∧ Icc (z i) (z (i + 1)) ∈ C := by
    intro i hi
    rcases lt_or_ge i m with him | him
    · rw [hleft i him.le, hleft (i + 1) (Nat.succ_le_of_lt him)]
      exact ⟨hx i him, hX i him⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
      have hj : j < n := Nat.lt_of_add_lt_add_left hi
      rw [Nat.add_assoc m j 1, hright j, hright (j + 1)]
      exact ⟨hy j hj, hY j hj⟩
  exact ⟨m + n, z, ⟨hm.trans_le (Nat.le_add_right m n), (hleft 0 (Nat.zero_le m)).trans hx₀,
    (hright n).trans hyn, fun i hi => (hpieces i hi).1⟩, fun i hi => (hpieces i hi).2⟩

abbrev ConcatenateIntervalPartitions := @p269_l04

theorem p269_l06 (hab : a < b) (hbad : ¬ ContainsIntervalPartition C a b) :
    ∃ l r : ℕ → ℝ, l 0 = a ∧ r 0 = b ∧ (∀ n, l n < r n) ∧
      (∀ n, Icc (l (n + 1)) (r (n + 1)) ⊆ Icc (l n) (r n)) ∧
      (∀ n, r n - l n = (b - a) / 2 ^ n) ∧
      ∀ n, ¬ ContainsIntervalPartition C (l n) (r n) := by
  let D := {p : ℝ × ℝ | p.1 < p.2 ∧ ¬ ContainsIntervalPartition C p.1 p.2}
  have step : ∀ p : D, ∃ q : D,
      Icc q.val.1 q.val.2 ⊆ Icc p.val.1 p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2 - p.val.1) / 2 := by
    rintro ⟨⟨u, v⟩, huv, h⟩
    change u < v at huv
    let t := (u + v) / 2
    have hut : u < t := by dsimp [t]; linarith
    have htv : t < v := by dsimp [t]; linarith
    by_cases hl : ContainsIntervalPartition C u t
    · refine ⟨⟨(t, v), htv, fun hr => h (p269_l04 hl hr)⟩, Icc_subset_Icc hut.le le_rfl, ?_⟩
      change v - t = (v - u) / 2
      dsimp [t]
      linarith
    · refine ⟨⟨(u, t), hut, hl⟩, Icc_subset_Icc le_rfl htv.le, ?_⟩
      change t - u = (v - u) / 2
      dsimp [t]
      linarith
  choose F hF using step
  let p : ℕ → D := fun n => F^[n] ⟨(a, b), hab, hbad⟩
  have hs (n : ℕ) : p (n + 1) = F (p n) := Function.iterate_succ_apply' F n _
  refine ⟨fun n => (p n).val.1, fun n => (p n).val.2, rfl, rfl,
    fun n => (p n).property.1, ?_, ?_, fun n => (p n).property.2⟩
  · intro n
    dsimp only
    rw [hs]
    exact (hF (p n)).1
  · intro n
    dsimp only
    induction n with
    | zero => simp only [pow_zero, div_one, p, Function.iterate_zero_apply]
    | succ n ih => rw [hs, (hF (p n)).2, ih, div_div, pow_succ]

abbrev BisectWithoutAdmissiblePartition := @p269_l06

theorem p269_l10 {l r : ℕ → ℝ} (hwidth : ∀ n, r n - l n = (b - a) / 2 ^ n)
    {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, r n - l n < δ := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((b - a) / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
  rw [hwidth n, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n), mul_comm δ]
  exact (div_lt_iff₀ hδ).mp h

abbrev BisectedLengthsEventuallySmall := @p269_l10

theorem p269_l09 {l r : ℕ → ℝ} (hlr : ∀ n, l n < r n)
    (hnest : ∀ n, Icc (l (n + 1)) (r (n + 1)) ⊆ Icc (l n) (r n))
    (hwidth : ∀ n, r n - l n = (b - a) / 2 ^ n) :
    ∃! z : ℝ, ∀ n, z ∈ Icc (l n) (r n) := by
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Icc (l n) (r n)) hnest (fun n => nonempty_Icc.mpr (hlr n).le)
    isCompact_Icc (fun _ => isClosed_Icc)
  have hz' := mem_iInter.mp hz
  refine ⟨z, hz', ?_⟩
  intro y hy
  rcases lt_trichotomy y z with h | h | h
  · obtain ⟨N, hN⟩ := p269_l10 hwidth (sub_pos.mpr h)
    linarith [(hy N).1, (hz' N).2, hN N le_rfl]
  · exact h
  · obtain ⟨N, hN⟩ := p269_l10 hwidth (sub_pos.mpr h)
    linarith [(hz' N).1, (hy N).2, hN N le_rfl]

abbrev UniquePointInBisectedIntervals := @p269_l09

theorem p269_l11 (hab : a < b) (h : Icc a b ∈ C) : ContainsIntervalPartition C a b := by
  refine ⟨1, fun i => if i = 0 then a else b, ⟨Nat.one_pos, rfl, rfl, ?_⟩, ?_⟩
  · intro i hi
    obtain rfl := Nat.lt_one_iff.mp hi
    exact hab
  · intro i hi
    obtain rfl := Nat.lt_one_iff.mp hi
    exact h

abbrev SingleIntervalPartition := @p269_l11

theorem lemma_4_26 (hab : a < b) (hC : CousinCover C a b) :
    ContainsIntervalPartition C a b := by
  by_contra hbad
  obtain ⟨l, r, hl, hr, hlr, hnest, hwidth, hnone⟩ := p269_l06 hab hbad
  have hsub (n : ℕ) : Icc (l n) (r n) ⊆ Icc a b := by
    have hm : Antitone (fun i => Icc (l i) (r i)) := antitone_nat_of_succ_le hnest
    rw [← hl, ← hr]
    exact hm (Nat.zero_le n)
  obtain ⟨z, hz, _⟩ := p269_l09 hlr hnest hwidth
  obtain ⟨δ, hδ, hsmall⟩ := hC.2 z (hsub 0 (hz 0))
  obtain ⟨N, hN⟩ := p269_l10 hwidth hδ
  exact hnone N (p269_l11 (hlr N) (hsmall _ _ (hlr N) (hsub N) (hz N) (hN N le_rfl)))

abbrev CousinLemma := @lemma_4_26

theorem p268_l18 (hab : a < b) (hC : CousinCover C a b) : Icc a b ⊆ ⋃₀ C := by
  obtain ⟨n, x, hp, hmem⟩ := lemma_4_26 hab hC
  apply (p268_l20 _ _).mpr
  rw [(p268_l06 hp).1]
  intro t ht
  obtain ⟨i, hin, hti⟩ := mem_iUnion₂.mp ht
  exact ⟨_, hmem i hin, hti⟩

abbrev CousinCoverCoversInterval := @p268_l18

theorem exercise_4_5_11 (hab : a < b) (hC : CousinCover C a b)
    (hjoin : ∀ α β γ : ℝ, α < β → β < γ →
      Icc α β ∈ C → Icc β γ ∈ C → Icc α γ ∈ C) : Icc a b ∈ C := by
  obtain ⟨n, x, ⟨hn, hx₀, hxn, hx⟩, hmem⟩ := lemma_4_26 hab hC
  have hm : StrictMonoOn x (Iic n) := strictMonoOn_Iic_of_lt_succ hx
  have hprefix : ∀ k : ℕ, 0 < k → k ≤ n → Icc (x 0) (x k) ∈ C := by
    intro k hk hkn
    induction k with
    | zero => exact (lt_irrefl _ hk).elim
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact hmem 0 hkn
      · have hle := (Nat.le_succ k).trans hkn
        exact hjoin _ _ _ (hm (Nat.zero_le n) hle hk') (hx k hkn)
          (ih hk' hle) (hmem k hkn)
  rw [← hx₀, ← hxn]
  exact hprefix n hn le_rfl

abbrev CousinCoverClosedUnderJoining := @exercise_4_5_11

end Bruckner.ElementaryRealAnalysis.Chapter04
