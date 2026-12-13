import Bruckner.ElementaryRealAnalysis.Chapter13.Complete
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsHausdorff

/-! Exercise 13.8.13 and Note 345. In the real-line model of Exercise
13.3.9 each carrier is compact. The closed tail unions stay in that model. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology

abbrev unitCarrier13 (A : ClosedUnitFamily) : Set ℝ := A.val

private theorem nestedUnitIntersection13 (S : ℕ → Set ℝ) (hd : Antitone S)
    (hc : ∀ n, IsClosed (S n)) (hs : S 0 ⊆ Icc 0 1) (hn : ∀ n, (S n).Nonempty) :
    (⋂ n, S n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun i => hd (Nat.le_succ i)) hn (isCompact_Icc.of_isClosed_subset (hc 0) hs) hc

theorem note_345_a (H : ℕ → ClosedUnitFamily)
    (hd : Antitone (fun n => unitCarrier13 (H n))) :
    ∃ K : ClosedUnitFamily, unitCarrier13 K = ⋂ n, unitCarrier13 (H n) ∧
      Tendsto H atTop (𝓝 K) := by
  let S (n : ℕ) := unitCarrier13 (H n)
  have hc (n : ℕ) : IsClosed (S n) := (H n).val.isCompact.isClosed
  have hs : (⋂ n, S n) ⊆ Icc (0 : ℝ) 1 := (iInter_subset S 0).trans (H 0).property
  have hn := nestedUnitIntersection13 S hd hc (H 0).property (fun n => (H n).val.nonempty)
  obtain ⟨K, hK⟩ := (p832_l07_iff _).mpr ⟨hn, isClosed_iInter hc, hs⟩
  have hsub (n : ℕ) : unitCarrier13 K ⊆ S n := by
    rw [unitCarrier13, hK]
    exact iInter_subset S n
  refine ⟨K, hK, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let bad := {x : ℝ | ε / 2 ≤ infDist x (unitCarrier13 K)}
  have hb : IsClosed bad := isClosed_le continuous_const (continuous_infDist_pt (unitCarrier13 K))
  have hN : ∃ N, ¬ (S N ∩ bad).Nonempty := by
    by_contra hnone
    have hall (n : ℕ) : (S n ∩ bad).Nonempty := not_not.mp fun hn => hnone ⟨n, hn⟩
    obtain ⟨x, hx⟩ := nestedUnitIntersection13 (fun n => S n ∩ bad)
      (fun _ _ h _ hx => ⟨hd h hx.1, hx.2⟩) (fun n => (hc n).inter hb)
      (inter_subset_left.trans (H 0).property) hall
    have hxK : x ∈ unitCarrier13 K := by
      change x ∈ (K.val : Set ℝ)
      rw [hK]
      exact mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
    have hbad : ε / 2 ≤ infDist x (unitCarrier13 K) := (mem_iInter.mp hx 0).2
    exact (half_pos hε).not_ge (hbad.trans_eq (infDist_zero_of_mem hxK))
  obtain ⟨N, hN⟩ := hN
  filter_upwards [eventually_ge_atTop N] with n hn'
  change hausdorffDist (S n) (unitCarrier13 K) < ε
  refine (hausdorffDist_le_of_infDist (half_pos hε).le ?_ ?_).trans_lt (half_lt_self hε)
  · intro x hx
    exact le_of_not_ge fun hx' => hN ⟨x, hd hn' hx, hx'⟩
  · intro x hx
    exact (infDist_zero_of_mem (hsub n hx)).trans_le (half_pos hε).le

abbrev NestedClosedUnitSetsConvergeToIntersection := note_345_a

def closedTail13 (A : ℕ → ClosedUnitFamily) (n : ℕ) : ClosedUnitFamily := by
  let S := ⋃ k ≥ n, unitCarrier13 (A k)
  have hs : S ⊆ Icc (0 : ℝ) 1 := iUnion_subset fun k => iUnion_subset fun _ => (A k).property
  have hcs := closure_minimal hs isClosed_Icc
  have hne : S.Nonempty := (A n).val.nonempty.mono fun _ hx =>
    mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  exact ⟨⟨⟨closure S, isCompact_Icc.of_isClosed_subset isClosed_closure hcs⟩, hne.closure⟩, hcs⟩

theorem note_345_b (A : ℕ → ClosedUnitFamily) :
    (∀ n, unitCarrier13 (closedTail13 A n) = closure (⋃ k ≥ n, unitCarrier13 (A k))) ∧
    Antitone (fun n => unitCarrier13 (closedTail13 A n)) ∧
      ∃ K : ClosedUnitFamily, unitCarrier13 K = ⋂ n, unitCarrier13 (closedTail13 A n) ∧
        Tendsto (closedTail13 A) atTop (𝓝 K) := by
  have hd : Antitone (fun n => unitCarrier13 (closedTail13 A n)) := by
    intro m n hmn
    change closure (⋃ k ≥ n, unitCarrier13 (A k)) ⊆ closure (⋃ k ≥ m, unitCarrier13 (A k))
    apply closure_mono
    refine iUnion_subset fun k => iUnion_subset fun hk => ?_
    exact fun _ hx => mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hk, hx⟩⟩
  exact ⟨fun _ => rfl, hd, note_345_a _ hd⟩

abbrev ClosedTailUnionsShrinkToNonemptyClosedLimit := note_345_b

private theorem closedTailApprox13 {A : ℕ → ClosedUnitFamily} (ha : CauchySeq A)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, dist (A n) (closedTail13 A n) ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  let S := ⋃ k ≥ n, unitCarrier13 (A k)
  change hausdorffDist (unitCarrier13 (A n)) (closure S) ≤ ε
  rw [hausdorffDist_closure₂]
  apply hausdorffDist_le_of_infDist hε.le
  · intro x hx
    have hx' : x ∈ S := mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
    exact (infDist_zero_of_mem hx').trans_le hε.le
  · intro x hx
    obtain ⟨k, hx'⟩ := mem_iUnion.mp hx
    obtain ⟨hk, hxk⟩ := mem_iUnion.mp hx'
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
      (A k).val.nonempty (A n).val.nonempty (A k).val.isCompact.isBounded
      (A n).val.isCompact.isBounded
    exact (infDist_le_hausdorffDist_of_mem hxk hfin).trans (hN k (hn.trans hk) n hn).le

theorem note_345_c {A : ℕ → ClosedUnitFamily} (ha : CauchySeq A) :
    ∃ K : ClosedUnitFamily, unitCarrier13 K = ⋂ n, unitCarrier13 (closedTail13 A n) ∧
      Tendsto A atTop (𝓝 K) := by
  obtain ⟨K, hK, ht⟩ := (note_345_b A).2.2
  refine ⟨K, hK, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [closedTailApprox13 ha _ (half_pos hε),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n h₁ h₂
  exact (dist_triangle _ (closedTail13 A n) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε))

abbrev CauchyClosedUnitSetsConvergeToClosedTailIntersection := @note_345_c

theorem exercise_13_8_13 : CompleteSpace ClosedUnitFamily := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro A ha
  obtain ⟨K, _, ht⟩ := note_345_c ha
  exact ⟨K, ht⟩

abbrev HausdorffSpaceOfClosedUnitSetsIsComplete := exercise_13_8_13

end Bruckner.ElementaryRealAnalysis.Chapter13
