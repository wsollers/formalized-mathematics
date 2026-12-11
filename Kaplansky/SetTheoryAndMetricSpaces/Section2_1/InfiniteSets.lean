import Kaplansky.SetTheoryAndMetricSpaces.Section2_1.DenseOrders
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_1
universe u
variable {α : Type u}
open Set

theorem exercise_10 [Infinite α] (S : Set α) (hS : S.Finite) : Nonempty (α ≃ ↥(Sᶜ)) := by
  letI : Finite S := Set.finite_coe_iff.mpr hS
  apply Cardinal.eq.mp
  exact (Cardinal.mk_compl_of_infinite S
    (Cardinal.mk_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α))).symm
abbrev InfiniteSetEquinumerousWithFiniteComplement := @exercise_10

theorem exercise_11 [Uncountable α] (S : Set α) (hS : S.Countable) : Nonempty (α ≃ ↥(Sᶜ)) := by
  apply Cardinal.eq.mp
  exact (Cardinal.mk_compl_of_infinite S
    (hS.le_aleph0.trans_lt (Cardinal.aleph0_lt_mk_iff.mpr inferInstance))).symm
abbrev UncountableSetEquinumerousWithCountableComplement := @exercise_11

theorem exercise_12 [Countable α] [Infinite α] : Nonempty (ℝ ↪o Set α) := by
  let e : α ≃ ℚ := Classical.choice inferInstance
  let F : ℝ → Set α := fun x => {a | (e a : ℝ) < x}
  have hiff (x y : ℝ) : F x ⊆ F y ↔ x ≤ y := by
    constructor
    · intro h
      by_contra hn
      obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn (lt_of_not_ge hn)
      have hmem : e.symm q ∈ F x := by simpa [F] using hqx
      have hqy : (q : ℝ) < y := by simpa [F] using h hmem
      exact (not_lt_of_ge hyq.le) hqy
    · intro h a ha
      exact lt_of_lt_of_le ha h
  refine ⟨{ toFun := F, inj' := ?_, map_rel_iff' := hiff _ _ }⟩
  intro x y h
  exact le_antisymm ((hiff x y).mp h.le) ((hiff y x).mp h.ge)
abbrev RealChainInCountablePowerset := @exercise_12

theorem exercise_13 [Countable α] [Infinite α] :
    ∃ A : ℝ → Set α, Function.Injective A ∧ (∀ x, (A x).Infinite) ∧
      ∀ x y, x ≠ y → (A x ∩ A y).Finite := by
  classical
  choose u hm hlt ht using Real.exists_seq_rat_strictMono_tendsto
  let e : ℚ ≃ α := Classical.choice inferInstance
  let A : ℝ → Set α := fun x => Set.range (fun n => e (u x n))
  have hinf (x : ℝ) : (A x).Infinite :=
    Set.infinite_range_of_injective (e.injective.comp (hm x).injective)
  have hinter (x y : ℝ) (hxy : x < y) : (A x ∩ A y).Finite := by
    have hev := (ht y).eventually (Ioi_mem_nhds hxy)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    apply ((Finset.range N).finite_toSet.image (fun n => e (u y n))).subset
    rintro z ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
    refine ⟨n, ?_, hn⟩
    have heq := e.injective hn
    have hnlt : n < N := by
      by_contra hnN
      have hh := hN n (Nat.le_of_not_gt hnN)
      have hmx := hlt x m
      rw [heq] at hh
      exact (not_lt_of_ge hh.le) hmx
    exact Finset.mem_range.mpr hnlt
  have hall (x y : ℝ) (hne : x ≠ y) : (A x ∩ A y).Finite := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hinter x y h
    · simpa [Set.inter_comm] using hinter y x h
  refine ⟨A, ?_, hinf, hall⟩
  intro x y h
  by_contra hn
  have hf := hall x y hn
  rw [h, inter_self] at hf
  exact hinf y hf
abbrev ContinuumManyAlmostDisjointSubsets := @exercise_13

theorem exercise_14 [PartialOrder α]
    (hbound : ∀ C : Set α, C.Countable → IsChain (· ≤ ·) C → BddAbove C)
    (S : Set α) (hS : S.Countable) (hd : DirectedOn (· ≤ ·) S) : BddAbove S := by
  classical
  by_cases hn : S.Nonempty
  · letI : Countable S := Set.countable_coe_iff.mpr hS
    letI : Encodable S := Classical.choice (nonempty_encodable S)
    letI : Inhabited S := ⟨⟨hn.some, hn.some_mem⟩⟩
    have hf : Directed (· ≤ ·) (fun a : S => a.val) := by
      intro a b
      obtain ⟨c, hc, hac, hbc⟩ := hd a.val a.property b.val b.property
      exact ⟨⟨c, hc⟩, hac, hbc⟩
    let f : ℕ → α := (fun a : S => a.val) ∘ hf.sequence (fun a : S => a.val)
    obtain ⟨b, hb⟩ := hbound (Set.range f) (Set.countable_range f) hf.sequence_mono.isChain_range
    refine ⟨b, ?_⟩
    intro a ha
    exact (hf.rel_sequence ⟨a, ha⟩).trans (hb ⟨_, rfl⟩)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he]
    exact hbound ∅ Set.countable_empty (by simp [IsChain])
abbrev CountableDirectedSubsetHasUpperBound := @exercise_14
end Kaplansky.SetTheoryAndMetricSpaces.Section2_1

