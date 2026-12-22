import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter10

open Cardinal
universe u

theorem exercise_1_1 {A B : Type*} (f : A → B) (Y Z : Set B) :
    f ⁻¹' (Y ∪ Z) = f ⁻¹' Y ∪ f ⁻¹' Z ∧ f ⁻¹' (Y ∩ Z) = f ⁻¹' Y ∩ f ⁻¹' Z := ⟨rfl, rfl⟩
abbrev BinaryPreimages := @exercise_1_1

theorem exercise_1_2 {A B ι : Type*} (f : A → B) (Y : ι → Set B) :
    (f ⁻¹' ⋃ i, Y i) = (⋃ i, f ⁻¹' Y i) ∧ (f ⁻¹' ⋂ i, Y i) = (⋂ i, f ⁻¹' Y i) :=
  ⟨Set.preimage_iUnion, Set.preimage_iInter⟩
abbrev IndexedPreimages := @exercise_1_2

theorem exercise_1_3 {A B : Type*} {f : A → B} (hf : Function.Surjective f) :
    ∃ g : B → A, Function.Injective g ∧ Function.RightInverse g f :=
  ⟨Function.surjInv hf, Function.injective_surjInv hf, Function.rightInverse_surjInv hf⟩
abbrev ChooseASection := @exercise_1_3

theorem p368_l37 {A : Type*} [PartialOrder A] [Nonempty A]
    (h : ∀ c : Set A, IsChain (· ≤ ·) c → c.Nonempty → BddAbove c) : ∃ x : A, IsMax x :=
  zorn_le_nonempty h
abbrev ZornPrinciple := @p368_l37

theorem theorem_2_1 (R : Type*) [CommRing R] [Nontrivial R] : ∃ M : Ideal R, M.IsMaximal := Ideal.exists_maximal R
abbrev MaximalIdealExistence := @theorem_2_1

theorem theorem_2_2 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    ∃ s : Set V, Nonempty (Module.Basis s K V) := Module.Basis.exists_basis K V
abbrev BasisExistence := @theorem_2_2

theorem exercise_2_5 (A B : Type*) : Nonempty (A ↪ B) ∨ ∃ s : Set A, Nonempty (s ≃ B) := by
  rcases Function.Embedding.total A B with forward | backward
  · exact Or.inl forward
  · obtain ⟨e⟩ := backward
    exact Or.inr ⟨Set.range e, ⟨(Equiv.ofInjective e e.injective).symm⟩⟩
abbrev CompareByEmbedding := @exercise_2_5

abbrev p371_l08 (A B : Type*) := Nonempty (A ≃ B)
abbrev Equinumerous := @p371_l08

abbrev p371_l12 (A B : Type*) := Nonempty (A ↪ B)
abbrev Embeddable := @p371_l12

theorem p371_l14 {A B C : Type*} (h : p371_l12 A B) (k : p371_l12 B C) : p371_l12 A C := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨f.trans g⟩
abbrev EmbeddingTransitivity := @p371_l14

theorem p371_l17 {A B C : Type*} (h : p371_l08 A B) (k : p371_l08 B C) : p371_l08 A C := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨f.trans g⟩
abbrev EquinumerousTransitivity := @p371_l17

theorem p371_l21 (A B : Type*) : p371_l12 A B ∨ p371_l12 B A := Function.Embedding.total A B
abbrev CardinalComparison := @p371_l21

abbrev p371_l25 (D : Type*) := #D = ℵ₀
abbrev Denumerable := @p371_l25

theorem theorem_3_1 {D : Type*} [Countable D] (S : Set D) [Infinite S] : #S = ℵ₀ := mk_eq_aleph0 S
abbrev DenumerableSubset := @theorem_3_1

theorem theorem_3_2 {D : Type*} (h : #D = ℵ₀) : #(D × D) = ℵ₀ := by
  change #D * #D = ℵ₀
  rw [h, Cardinal.mul_eq_self le_rfl]
abbrev DenumerableSquare := @theorem_3_2

theorem corollary_3_3 {D : Type} (h : #D = ℵ₀) {n : ℕ} (hn : 1 ≤ n) : #(Fin n → D) = ℵ₀ := by
  change #D ^ #(Fin n) = ℵ₀
  rw [h, mk_fin, power_natCast, power_nat_eq le_rfl hn]
abbrev DenumerableFinitePower := @corollary_3_3

theorem corollary_3_4 {A : Type*} (D : ℕ → Set A) (h : ∀ i, #(D i) = ℵ₀) : #(⋃ i, D i) = ℵ₀ := by
  apply le_antisymm
  · exact le_aleph0_iff_set_countable.mpr (Set.countable_iUnion fun i =>
      le_aleph0_iff_set_countable.mp (h i).le)
  · exact (h 0).symm.le.trans (mk_le_mk_of_subset (Set.subset_iUnion D 0))
abbrev DenumerableUnion := @corollary_3_4

theorem theorem_3_5 {A B : Type*} {f : A → B} {g : B → A} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : A → B, Function.Bijective e := Function.Embedding.schroeder_bernstein hf hg
abbrev SchroederBernstein := @theorem_3_5

theorem theorem_3_7 {A D : Type u} [Infinite A] (hd : #D = ℵ₀) : #(A × D) = #A := by
  change #A * #D = #A
  rw [hd]
  exact Cardinal.mul_eq_left (aleph0_le_mk A) (aleph0_le_mk A) aleph0_ne_zero
abbrev AbsorbDenumerableProduct := @theorem_3_7

theorem corollary_3_8 (A B : Type u) [Infinite A] [Finite B] [Nonempty B] : #(A × B) = #A :=
  Cardinal.mul_eq_left (aleph0_le_mk A) (mk_lt_aleph0.le.trans (aleph0_le_mk A)) (mk_ne_zero B)
abbrev AbsorbFiniteProduct := @corollary_3_8

theorem corollary_3_9 {X : Type*} (A B : Set X) [Infinite A] (h : #B ≤ #A) : #(A ∪ B : Set X) = #A :=
  le_antisymm ((mk_union_le A B).trans_eq (Cardinal.add_eq_left (aleph0_le_mk A) h))
    (mk_le_mk_of_subset Set.subset_union_left)
abbrev AbsorbSmallerUnion := @corollary_3_9

theorem theorem_3_10 (A : Type*) [Infinite A] : #(A × A) = #A := Cardinal.mul_eq_self (aleph0_le_mk A)
abbrev InfiniteSquare := @theorem_3_10

theorem corollary_3_11 (A : Type) [Infinite A] {n : ℕ} (hn : 1 ≤ n) : #(Fin n → A) = #A := by
  change #A ^ #(Fin n) = #A
  rw [mk_fin, power_natCast, power_nat_eq (aleph0_le_mk A) hn]
abbrev PositiveFinitePower := @corollary_3_11

theorem corollary_3_13 (A : Type*) [Infinite A] : #(Finset A) = #A := mk_finset_of_infinite A
abbrev FiniteSubsets := @corollary_3_13

theorem theorem_3_14 (A : Type) : #A < #(A → Bool) := by
  change #A < #Bool ^ #A
  rw [mk_bool]
  exact Cardinal.cantor _
abbrev BinaryFunctionsLarger := @theorem_3_14

theorem corollary_3_15 (A : Type*) : #A < #(Set A) := by rw [mk_set]; exact Cardinal.cantor _
abbrev PowerSetLarger := @corollary_3_15

theorem exercise_3_6 (A : Type*) : #A ≤ #(Set A) ∧ #A ≠ #(Set A) :=
  ⟨(corollary_3_15 A).le, (corollary_3_15 A).ne⟩
abbrev PowerSetComparison := @exercise_3_6

theorem exercise_3_11_a {n : ℕ} (hn : 2 ≤ n) : #(ℕ → Fin n) = 𝔠 := by
  change #(Fin n) ^ #ℕ = 𝔠
  rw [mk_fin, mk_nat, nat_power_aleph0 hn]
abbrev FiniteAlphabetSequences := @exercise_3_11_a

theorem exercise_3_11_b : #(ℕ → Fin 2) = 𝔠 := exercise_3_11_a le_rfl
abbrev BinarySequences := @exercise_3_11_b

theorem exercise_3_11_c : #(Set.Ico (0 : ℝ) 1) = 𝔠 := mk_Ico_real zero_lt_one
abbrev HalfOpenInterval := @exercise_3_11_c

theorem exercise_3_11_d : #ℝ = 𝔠 := mk_real
abbrev RealCardinality := @exercise_3_11_d

theorem exercise_3_12 : #(ℕ → ℕ) = #ℝ := by
  change #ℕ ^ #ℕ = #ℝ
  rw [mk_nat, mk_real, aleph0_power_aleph0]
abbrev NaturalSequences := @exercise_3_12

theorem exercise_3_13 : #(ℕ → ℝ) = #ℝ ∧ #(ℕ → ℕ) = #ℝ := by
  refine ⟨?_, exercise_3_12⟩
  change #ℝ ^ #ℕ = #ℝ
  rw [mk_nat, mk_real, continuum_power_aleph0]
abbrev RealSequences := @exercise_3_13

theorem theorem_4_1 (A : Type*) : ∃ (_ : LinearOrder A), WellFoundedLT A := exists_wellFoundedLT A
abbrev WellOrdering := @theorem_4_1

theorem p365_l07 {A B ι : Type*} (X : ι → Set A) (Z : Set B) :
    (⋃ i, X i) ×ˢ Z = ⋃ i, X i ×ˢ Z := Set.iUnion_prod_const
abbrev ProductOfIndexedUnion := @p365_l07

theorem p365_l13 {A B ι : Type*} {X : ι → Set A} (h : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (Z : Set B) :
    ∀ i j, i ≠ j → Disjoint (X i ×ˢ Z) (X j ×ˢ Z) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (h i j hij) hx.1 hy.1
abbrev DisjointProductFamily := @p365_l13

theorem p365_l18 {A B : Type*} (X Y : Set A) (Z : Set B) :
    (X ∩ Y) ×ˢ Z = X ×ˢ Z ∩ Y ×ˢ Z := Set.inter_prod
abbrev ProductOfIntersection := @p365_l18

theorem p365_l24 {A : Type*} (Y Z : Set A) : (Y ∪ Z)ᶜ = Yᶜ ∩ Zᶜ ∧ (Y ∩ Z)ᶜ = Yᶜ ∪ Zᶜ :=
  ⟨compl_sup, compl_inf⟩
abbrev BinaryDeMorgan := @p365_l24

theorem p365_l38_union {A ι : Type*} (Y : ι → Set A) : (⋃ i, Y i)ᶜ = ⋂ i, (Y i)ᶜ := Set.compl_iUnion Y
abbrev ComplementOfFamilyUnion := @p365_l38_union

theorem p365_l38_inter {A ι : Type*} (Y : ι → Set A) : (⋂ i, Y i)ᶜ = ⋃ i, (Y i)ᶜ := Set.compl_iInter Y
abbrev ComplementOfFamilyIntersection := @p365_l38_inter

end Lang.UndergraduateAlgebra.Chapter10
