import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.Quotient.Defs

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Function

variable {X Y : Type*} (f : X → Y)

theorem exercise_1_2_13_a (A B : Set X) : f '' (A ∪ B) = f '' A ∪ f '' B :=
  image_union f A B
abbrev DirectUnion := @exercise_1_2_13_a

theorem exercise_1_2_13_a_prime (A B : Set Y) : f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B := rfl
abbrev InverseUnion := @exercise_1_2_13_a_prime

theorem exercise_1_2_13_b :
    (∀ A B, f '' (A ∩ B) = f '' A ∩ f '' B) ↔ Injective f := by
  refine ⟨fun h x y he => ?_, fun h _ _ => image_inter h⟩
  have hm : f y ∈ f '' ({x} ∩ {y}) := by
    rw [h]; exact ⟨⟨x,rfl,he⟩,⟨y,rfl,rfl⟩⟩
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := hm
  exact (show z = x from hz).symm.trans hz'
abbrev DirectIntersectionCriterion := @exercise_1_2_13_b

theorem exercise_1_2_13_b_prime (A B : Set Y) : f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := rfl
abbrev InverseIntersection := @exercise_1_2_13_b_prime

theorem exercise_1_2_13_c :
    (∀ A, f '' Aᶜ = (f '' A)ᶜ) ↔ Bijective f := by
  refine ⟨fun h => ⟨fun x y he => ?_, fun y => ?_⟩, fun h _ => image_compl_eq h⟩
  · by_contra hne
    have hm : f y ∈ f '' ({y} : Set X)ᶜ := ⟨x,hne,he⟩
    rw [h] at hm
    exact hm ⟨y,rfl,rfl⟩
  · have hm : y ∈ f '' (∅ : Set X)ᶜ := by rw [h]; simp
    obtain ⟨x,_,hx⟩ := hm
    exact ⟨x,hx⟩
abbrev DirectComplementCriterion := @exercise_1_2_13_c

theorem exercise_1_2_13_c_prime (A : Set Y) : f ⁻¹' Aᶜ = (f ⁻¹' A)ᶜ := rfl
abbrev InverseComplement := @exercise_1_2_13_c_prime

theorem exercise_1_2_13_d :
    (∀ A, f ⁻¹' (f '' A) ⊆ A) ↔ Injective f :=
  ⟨fun h x y he => h {y} (show x ∈ f ⁻¹' (f '' {y}) from ⟨y,rfl,he.symm⟩),
    fun h A => (preimage_image_eq A h).subset⟩
abbrev SaturationCriterion := @exercise_1_2_13_d

theorem exercise_1_2_13_d_prime (A : Set Y) : f '' (f ⁻¹' A) ⊆ A := image_preimage_subset f A
abbrev FibreImageContained := @exercise_1_2_13_d_prime

theorem exercise_1_2_13_e (A : Set X) : A ⊆ f ⁻¹' (f '' A) := subset_preimage_image f A
abbrev SaturationExtensive := @exercise_1_2_13_e

theorem exercise_1_2_13_e_prime :
    (∀ A, A ⊆ f '' (f ⁻¹' A)) ↔ Surjective f := by
  refine ⟨fun h y => ?_, fun h A => (image_preimage_eq A h).symm.subset⟩
  obtain ⟨x,_,hx⟩ := h univ (mem_univ y)
  exact ⟨x,hx⟩
abbrev FibreImageCriterion := @exercise_1_2_13_e_prime

theorem exercise_1_2_13_witness : ∃ f : Bool → Bool,
    (∃ A B, f '' (A ∩ B) ≠ f '' A ∩ f '' B) ∧
    (∃ A, f '' Aᶜ ≠ (f '' A)ᶜ) ∧ (∃ A, ¬ f ⁻¹' (f '' A) ⊆ A) ∧
    (∃ B, ¬ B ⊆ f '' (f ⁻¹' B)) := by
  refine ⟨fun _ => false, ⟨{true},{false},?_⟩, ⟨∅,?_⟩, ⟨{true},?_⟩, ⟨{true},?_⟩⟩
  · intro h
    have hm : false ∈ (fun _ : Bool => false) '' ({true} ∩ {false}) := by rw [h]; simp
    simp at hm
  · intro h
    have hm := Set.ext_iff.mp h true
    simp at hm
  · intro h
    have := h (show false ∈ (fun _ : Bool => false) ⁻¹' ((fun _ : Bool => false) '' {true})
      from ⟨true,rfl,rfl⟩)
    contradiction
  · intro h
    obtain ⟨_,_,he⟩ := h (mem_singleton true)
    contradiction
abbrev ConstantBooleanFailures := exercise_1_2_13_witness

variable {A : Type*} [CommRing A]

theorem exercise_1_2_14_root (P : PrimeSpectrum A) (a : A) :
    Ideal.Quotient.mk P.asIdeal a = 0 ↔ a ∈ P.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem
abbrev ResidueVanishing := @exercise_1_2_14_root

theorem exercise_1_2_14_locus (S : Set A) :
    PrimeSpectrum.zeroLocus S = ⋂ a ∈ S, {P : PrimeSpectrum A | a ∈ P.asIdeal} := by
  ext P
  simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]
abbrev CommonPrimeRoots := @exercise_1_2_14_locus

theorem exercise_1_2_14 (U : Set (PrimeSpectrum A)) :
    IsOpen U ↔ ∃ S : Set A, U = (PrimeSpectrum.zeroLocus S)ᶜ := by
  rw [PrimeSpectrum.isOpen_iff]
  refine exists_congr fun S => ?_
  exact ⟨fun h => by rw [← h,compl_compl], fun h => by rw [h,compl_compl]⟩
abbrev ZariskiOpenFamily := @exercise_1_2_14

end Laures.ABasicCourseInTopology.Chapter01
