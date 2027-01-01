import Mathlib.Data.Set.Lattice.Image
import Mathlib.Logic.Equiv.Set

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set Function

variable {X Y Z ι : Type*}

theorem p008_l28 (belongs : X → X → Prop) :
    ¬ ∀ predicate : X → Prop, ∃ set : X, ∀ x, belongs x set ↔ predicate x := by
  intro comprehension
  obtain ⟨diagonal, specification⟩ := comprehension (fun x => ¬ belongs x x)
  have contradiction := specification diagonal
  have absent : ¬ belongs diagonal diagonal := fun present => contradiction.mp present present
  exact absent (contradiction.mpr absent)
abbrev NoUnrestrictedComprehension := @p008_l28

theorem p009_l01 (predicate : X → Prop) (x y : X) :
    (x ∈ {z | predicate z} ↔ predicate x) ∧ (x ∈ ({y} : Set X) ↔ x = y) ∧
    x ∉ (∅ : Set X) := ⟨Iff.rfl, Iff.rfl, id⟩
abbrev SetMembership := @p009_l01

theorem p009_l02 {n : ℕ} (entries : Fin n → X) (x : X) :
    x ∈ range entries ↔ ∃ i, entries i = x := Iff.rfl
abbrev ListedSetMembership := @p009_l02

theorem p009_l07 (A B : Set X) :
    (A ⊆ B ↔ ∀ x ∈ A, x ∈ B) ∧ (A ⊆ B → B ⊆ A → A = B) ∧
    (A ⊂ B ↔ A ⊆ B ∧ A ≠ B) ∧ ∅ ⊆ A := by
  refine ⟨⟨fun incl x => @incl x, fun incl {_} => incl _⟩,
    fun forward reverse => Subset.antisymm forward reverse, ?_, empty_subset _⟩
  exact lt_iff_le_and_ne
abbrev InclusionLaws := @p009_l07

theorem p009_l17 (A B : Set X) (x : X) :
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) :=
  ⟨Iff.rfl, Iff.rfl⟩
abbrev BinarySetOperations := @p009_l17

theorem p009_l20 (family : ι → Set X) (x : X) :
    (x ∈ ⋃ i, family i ↔ ∃ i, x ∈ family i) ∧
    (x ∈ ⋂ i, family i ↔ ∀ i, x ∈ family i) := ⟨mem_iUnion, mem_iInter⟩
abbrev IndexedSetOperations := @p009_l20

abbrev p009_l46 (family : ι → Set X) := Pairwise fun i j => Disjoint (family i) (family j)
abbrev PairwiseSeparated := @p009_l46

theorem p009_l48 (A B : Set X) (x : X) :
    (x ∈ A \ B ↔ x ∈ A ∧ x ∉ B) ∧ (x ∈ Bᶜ ↔ x ∉ B) := ⟨Iff.rfl, Iff.rfl⟩
abbrev RelativeAndAmbientComplements := @p009_l48

theorem p010_l03 (family : ι → Set X) :
    (⋃ i, family i)ᶜ = (⋂ i, (family i)ᶜ) ∧
    (⋂ i, family i)ᶜ = ⋃ i, (family i)ᶜ :=
  ⟨compl_iUnion family, compl_iInter family⟩
abbrev IndexedDeMorgan := @p010_l03

abbrev p010_l22 {n : ℕ} (factor : Fin n → Type*) := (i : Fin n) → factor i
abbrev CartesianTuple := @p010_l22

theorem p010_l24 (f : X → Y) (A : Set X) (B : Set Y) (x : X) (y : Y) :
    (y ∈ f '' A ↔ ∃ a ∈ A, f a = y) ∧ (x ∈ f ⁻¹' B ↔ f x ∈ B) :=
  ⟨Iff.rfl, Iff.rfl⟩
abbrev ImageAndPreimage := @p010_l24

theorem p010_l32 : ∃ B : Set Bool, B.Nonempty ∧ (fun _ : Unit => false) ⁻¹' B = ∅ := by
  refine ⟨{true}, ⟨true, rfl⟩, ?_⟩
  ext point
  simp
abbrev MissedNonemptySet := p010_l32

theorem p010_l33 (f : X → Y) :
    (Surjective f ↔ range f = univ) ∧
    (Injective f ↔ ∀ y, (f ⁻¹' {y}).Subsingleton) ∧
    (Bijective f ↔ Injective f ∧ Surjective f) := by
  refine ⟨⟨fun onto => eq_univ_of_forall onto, fun full y => show y ∈ range f by
    rw [full]; exact mem_univ _⟩, ⟨?_, ?_⟩, Iff.rfl⟩
  · intro injective y x first z second
    exact injective ((show f x = y from first).trans (show f z = y from second).symm)
  · intro unique x z equal
    exact unique (f z) equal rfl
abbrev MapClassifications := @p010_l33

def p010_l36 (f : X → Y) (injective : Injective f) : range f ≃ X :=
  (Equiv.ofInjective f injective).symm
abbrev InverseOnRange := @p010_l36

theorem p010_l38 (f : X → Y) (family : ι → Set X) :
    f '' (⋃ i, family i) = ⋃ i, f '' family i := image_iUnion
abbrev ImageOfUnion := @p010_l38

theorem p010_l50_counterexample :
    let f := fun _ : Bool => ()
    let family := fun i : Bool => ({i} : Set Bool)
    f '' (⋂ i, family i) ≠ ⋂ i, f '' family i := by
  intro f family equality
  have common : () ∈ ⋂ i, f '' family i := mem_iInter.mpr fun i => ⟨i, rfl, rfl⟩
  rw [← equality] at common
  obtain ⟨x, both, _⟩ := common
  have first : x = false := mem_iInter.mp both false
  have second : x = true := mem_iInter.mp both true
  exact Bool.false_ne_true (first.symm.trans second)
abbrev ConstantMapMergesSingletons := p010_l50_counterexample

-- Only one inclusion, because of Errata Vasudeva-001.
theorem p010_l50_corrected (f : X → Y) (family : ι → Set X) :
    f '' (⋂ i, family i) ⊆ ⋂ i, f '' family i :=
  image_iInter_subset family f
abbrev ImageOfIntersectionInclusion := @p010_l50_corrected

theorem p010_l60 (f : X → Y) (family : ι → Set Y) :
    f ⁻¹' (⋃ i, family i) = (⋃ i, f ⁻¹' family i) ∧
    f ⁻¹' (⋂ i, family i) = ⋂ i, f ⁻¹' family i :=
  ⟨preimage_iUnion, preimage_iInter⟩
abbrev PreimageOfUnionAndIntersection := @p010_l60

theorem p011_l01 (f : X → Y) (A B : Set Y) :
    f ⁻¹' (A \ B) = (f ⁻¹' A) \ (f ⁻¹' B) := rfl
abbrev PreimageOfDifference := @p011_l01

theorem p011_l03 (f : X → Y) (g : Y → Z) (x : X) : (g ∘ f) x = g (f x) := rfl
abbrev CompositionValue := @p011_l03

end Vasudeva.MetricSpaces.Chapter00
