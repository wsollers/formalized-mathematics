import Halmos.NaiveSetTheory.Section22.Ancestry
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable

namespace Halmos.NaiveSetTheory.Section23
open Set Function Section22
open scoped Cardinal
universe u v w

noncomputable abbrev definition_P098L006 (X : Type u) (Y : Type v) :=
  Cardinal.lift.{v} #X < Cardinal.lift.{u} #Y
noncomputable abbrev StrictlyDominatedBy := definition_P098L006

theorem StrictDominationBridge (X : Type u) (Y : Type v) :
    StrictlyDominatedBy X Y ↔ DominatedBy X Y ∧ ¬ DominatedBy Y X := by
  change _ < _ ↔ _
  rw [lt_iff_le_not_ge,Cardinal.lift_mk_le',Cardinal.lift_mk_le']

theorem StrictDominationEquivalenceBridge (X : Type u) (Y : Type v) :
    StrictlyDominatedBy X Y ↔ DominatedBy X Y ∧ ¬ Nonempty (X ≃ Y) := by
  rw [StrictDominationBridge]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨e⟩ => hn ⟨e.symm.toEmbedding⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k => hn (SchroderBernstein h k)⟩

theorem theorem_P098L013 {X : Type u} {Y : Type v} [Finite Y] (h : DominatedBy X Y) : Finite X := by
  obtain ⟨f⟩ := h
  exact Finite.of_injective f f.injective
abbrev DominatedByFiniteIsFinite := @theorem_P098L013

theorem prose_candidate_P098L020 (X : Type u) : Infinite X ↔ DominatedBy ℕ X := by
  constructor
  · intro h
    exact ⟨Infinite.natEmbedding X⟩
  · rintro ⟨e⟩
    exact Infinite.of_injective e e.injective
abbrev InfiniteIffDominatesOmega := prose_candidate_P098L020

theorem theorem_P098L023 {X : Type u} {Y : Type v} {Z : Type w}
    (h : DominatedBy X Y) (k : DominatedBy Y Z)
    (hs : StrictlyDominatedBy X Y ∨ StrictlyDominatedBy Y Z) : StrictlyDominatedBy X Z := by
  apply (StrictDominationBridge X Z).mpr
  refine ⟨DominationTransitive h k,?_⟩
  intro l
  rcases hs with hs | hs
  · exact ((StrictDominationBridge X Y).mp hs).2 (DominationTransitive k l)
  · exact ((StrictDominationBridge Y Z).mp hs).2 (DominationTransitive l h)
abbrev StrictDominationMixedTransitive := @theorem_P098L023

theorem prose_candidate_P098L021 (X : Type u) : Finite X ↔ StrictlyDominatedBy X ℕ := by
  rw [StrictDominationBridge,← prose_candidate_P098L020]
  constructor
  · intro h
    exact ⟨countable_iff_nonempty_embedding.mp inferInstance,Finite.not_infinite h⟩
  · exact fun h => not_infinite_iff_finite.mp h.2
abbrev FiniteIffStrictlyBelowOmega := prose_candidate_P098L021

abbrev prose_candidate_P099L009 := Countable
abbrev CountableSet := prose_candidate_P099L009

theorem CountabilityDominationBridge (X : Type u) : CountableSet X ↔ DominatedBy X ℕ :=
  countable_iff_nonempty_embedding

abbrev definition_P099L010 (X : Type u) := Nonempty (X ≃ ℕ)
abbrev CountablyInfiniteSet := definition_P099L010

theorem theorem_P099L010O02 (X : Type u) [Countable X] : Finite X ∨ CountablyInfiniteSet X := by
  rcases finite_or_infinite X with h | h
  · exact Or.inl h
  · exact Or.inr (inferInstance : Nonempty (X ≃ ℕ))
abbrev CountableFiniteOrCountablyInfinite := theorem_P099L010O02

theorem theorem_P099L014 (S : Set ℕ) : S.Countable := to_countable S
abbrev SubsetOfOmegaCountable := theorem_P099L014

theorem theorem_P099L015 {X : Type u} {A B : Set X} (h : A ⊆ B) (hB : B.Countable) :
    A.Countable := hB.mono h
abbrev SubsetOfCountableCountable := @theorem_P099L015

theorem theorem_P099L017 {X : Type u} (f : ℕ → X) (hf : Surjective f) : Countable X :=
  hf.countable
abbrev SurjectiveOmegaImageCountable := @theorem_P099L017

theorem exercise_P099L024 {X : Type u} (f : ℕ → X) (hf : Surjective f) :
    ∃ g : X → ℕ, (∀ x, f (g x) = x ∧ ∀ n < g x, f n ≠ x) ∧ Injective g ∧
      ∃ G : Set (X × ℕ), ∀ x n, (x,n) ∈ G ↔ n = g x := by
  classical
  let g := fun x => Nat.find (hf x)
  have hfg : LeftInverse f g := fun x => Nat.find_spec (hf x)
  refine ⟨g,fun x => ⟨hfg x,fun n hn => Nat.find_min (hf x) hn⟩,hfg.injective,
    {p | p.2 = g p.1},fun _ _ => Iff.rfl⟩
abbrev LeastPreimageSectionWithoutChoice := @exercise_P099L024

theorem prose_candidate_P099L028 (X : Type u) :
    Countable X ↔ ∃ D : Type u, Countable D ∧ ∃ f : D → X, Surjective f := by
  constructor
  · intro h
    exact ⟨X,h,id,surjective_id⟩
  · rintro ⟨D,h,f,hf⟩
    exact hf.countable
abbrev CountableIffCountableSurjectiveSource := prose_candidate_P099L028

theorem theorem_P099L030 (X : Type u) (Y : Type v) [Nonempty X] (e : Y ≃ ℕ) :
    Countable X ↔ ∃ f : Y → X, Surjective f := by
  rw [countable_iff_exists_surjective]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f ∘ e,hf.comp e.surjective⟩
  · rintro ⟨f,hf⟩
    exact ⟨f ∘ e.symm,hf.comp e.symm.surjective⟩
abbrev NonemptyCountableIffInfiniteCountableSurjection := theorem_P099L030

theorem prose_candidate_P099L033 : BijOn (fun n : ℕ => 2*n) univ {n | Even n} ∧
    CountablyInfiniteSet {n : ℕ | Even n} := by
  have hb : BijOn (fun n : ℕ => 2*n) univ {n | Even n} := by
    refine ⟨fun n _ => even_two_mul n,fun x _ y _ h => by dsimp at h; omega,?_⟩
    intro y hy
    obtain ⟨n,hn⟩ := even_iff_exists_two_mul.mp hy
    exact ⟨n,mem_univ n,hn.symm⟩
  exact ⟨hb,⟨(hb.equiv _).symm.trans (Equiv.Set.univ ℕ)⟩⟩
abbrev EvenNaturalsCountablyInfinite := prose_candidate_P099L033

abbrev prose_candidate_P099L035 := Odd (α := ℕ)
abbrev OddNatural := prose_candidate_P099L035

theorem OddNaturalBridge (m : ℕ) : OddNatural m ↔ ∃ n, m=2*n+1 := odd_iff_exists_bit1

theorem theorem_P099L035O02 : BijOn (fun n : ℕ => 2*n+1) univ {n | Odd n} ∧
    CountablyInfiniteSet {n : ℕ | Odd n} := by
  have hb : BijOn (fun n : ℕ => 2*n+1) univ {n | Odd n} := by
    refine ⟨fun n _ => odd_iff_exists_bit1.mpr ⟨n,rfl⟩,fun x _ y _ h => by dsimp at h; omega,?_⟩
    intro y hy
    obtain ⟨n,hn⟩ := odd_iff_exists_bit1.mp hy
    exact ⟨n,mem_univ n,hn.symm⟩
  exact ⟨hb,⟨(hb.equiv _).symm.trans (Equiv.Set.univ ℕ)⟩⟩
abbrev OddNaturalsCountablyInfinite := theorem_P099L035O02

theorem theorem_P099L037 {α : Type u} (X Y : Set α)
    (hX : X.Countable) (hY : Y.Countable) (nX : X.Nonempty) (nY : Y.Nonempty) :
    ∃ f g h : ℕ → α, range f = X ∧ range g = Y ∧
      (∀ n, h (2*n) = f n) ∧ (∀ n, h (2*n+1) = g n) ∧ range h = X ∪ Y := by
  classical
  obtain ⟨f,hf⟩ := hX.exists_eq_range nX
  obtain ⟨g,hg⟩ := hY.exists_eq_range nY
  let h := fun n => if n % 2 = 0 then f (n/2) else g (n/2)
  have he : ∀ n, h (2*n) = f n := by intro n; simp [h]
  have ho : ∀ n, h (2*n+1) = g n := by intro n; simp [h,Nat.add_div]
  refine ⟨f,g,h,hf.symm,hg.symm,he,ho,?_⟩
  rw [hf,hg]
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    by_cases hn : n%2=0
    · exact Or.inl ⟨n/2,by simp [h,hn]⟩
    · exact Or.inr ⟨n/2,by simp [h,hn]⟩
  · rintro (⟨n,rfl⟩ | ⟨n,rfl⟩)
    · exact ⟨2*n,he n⟩
    · exact ⟨2*n+1,ho n⟩
abbrev ParityEnumerationsCombine := @theorem_P099L037

theorem theorem_P099L038 {α : Type u} {X Y : Set α} (hX : X.Countable) (hY : Y.Countable) :
    (X ∪ Y).Countable := hX.union hY
abbrev BinaryUnionOfCountableSets := @theorem_P099L038

theorem theorem_P099L039 {α : Type u} (C : Set (Set α)) (hC : C.Finite)
    (h : ∀ X ∈ C, X.Countable) : (⋃₀ C).Countable := hC.countable.sUnion h
abbrev FiniteUnionOfCountableSets := @theorem_P099L039

end Halmos.NaiveSetTheory.Section23
