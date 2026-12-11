import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Zorn

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace
open scoped Topology
universe u

theorem exercise_5 {α : Type u} [MetricSpace α] [SeparableSpace α]
    (C : Set (Set α)) (hC : C.Nonempty) (hc : ∀ A ∈ C, IsClosed A)
    (hs : ∀ A : ℕ → Set α, (∀ n, A n ∈ C) → Antitone A → (⋂ n, A n) ∈ C) :
    ∃ A, Minimal (· ∈ C) A := by
  classical
  haveI : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  obtain ⟨A₀, hA₀⟩ := hC
  suffices H : ∀ D ⊆ C, IsChain (· ⊆ ·) D → D.Nonempty →
      ∃ B ∈ C, ∀ A ∈ D, B ⊆ A by
    obtain ⟨M, _, hM⟩ := zorn_superset_nonempty C H A₀ hA₀
    exact ⟨M, hM⟩
  intro D hDC hchain hD
  obtain ⟨d₀, hd₀⟩ := hD
  let U : D → Set α := fun A => (A : Set α)ᶜ
  obtain ⟨J, hJ, hcover⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ A : D, U A)).elim_countable_subcover
    U (fun A => (hc A (hDC A.property)).isOpen_compl) (Subset.refl _)
  let K : Set D := insert ⟨d₀, hd₀⟩ J
  have hK : K.Countable := hJ.insert _
  letI : _root_.Countable K := hK.to_subtype
  letI : Nonempty K := ⟨⟨⟨d₀, hd₀⟩, mem_insert _ _⟩⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat K
  let b : ℕ → D := fun n => (a n).val
  have htotal (x y : D) : (x : Set α) ⊆ y ∨ (y : Set α) ⊆ x :=
    hchain.total x.property y.property
  let meet (x y : D) : D := if (x : Set α) ⊆ y then x else y
  have hm1 (x y : D) : (meet x y : Set α) ⊆ x := by
    dsimp [meet]; split_ifs with h
    · exact Subset.rfl
    · exact (htotal x y).resolve_left h
  have hm2 (x y : D) : (meet x y : Set α) ⊆ y := by
    dsimp [meet]; split_ifs with h
    · exact h
    · exact Subset.rfl
  let f : ℕ → D := fun n => Nat.rec (b 0) (fun k prev => meet prev (b (k + 1))) n
  have hfstep (n : ℕ) : (f (n + 1)).val ⊆ (f n).val := by
    exact hm1 (f n) (b (n + 1))
  have hfb (n : ℕ) : (f n).val ⊆ (b n).val := by
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact hm2 (f n) (b (n + 1))
  let B : Set α := ⋂ n, (f n).val
  refine ⟨B, hs (fun n => (f n).val) (fun n => hDC (f n).property)
    (antitone_nat_of_succ_le hfstep), ?_⟩
  intro A hAD x hx
  by_contra hxA
  have hxU : x ∈ ⋃ A : D, U A := mem_iUnion.mpr ⟨⟨A, hAD⟩, hxA⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcover hxU)
  obtain ⟨n, hn⟩ := ha ⟨j, mem_insert_of_mem _ hj⟩
  have hxb : x ∈ (b n).val := hfb n (mem_iInter.mp hx n)
  have hb : b n = j := congrArg Subtype.val hn
  exact hxj (hb ▸ hxb)
abbrev DescendingClosedFamilyMinimal := @exercise_5

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
