import Laures.ABasicCourseInTopology.Chapter08.Counting
import Mathlib.GroupTheory.IndexNormal

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter07 CategoryTheory

def handleCharacters (genus : ℕ) : (HandleGroup genus →* Parity) ≃ (Pairs genus → Parity) where
  toFun character generator := character (PresentedGroup.of generator)
  invFun values := PresentedGroup.toGroup (f := values) (by
    intro relation member
    rw [Set.mem_singleton_iff.mp member]
    exact p157_l18 genus _)
  left_inv _ := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of _
  right_inv _ := funext fun _ => PresentedGroup.toGroup.of _

variable {G : Type*} [Group G]
abbrev DoubleSubgroups (G : Type*) [Group G] := {H : Subgroup G // H.index = 2}
abbrev NontrivialCharacters (G : Type*) [Group G] := {character : G →* Parity // character ≠ 1}

def parityKernels : NontrivialCharacters G ≃ DoubleSubgroups G := by
  have paritySize : Nat.card Parity = 2 := by simp [Parity,Nat.card_eq_fintype_card]
  have kernelIndex (character : NontrivialCharacters G) : character.val.ker.index = 2 := by
    have onto : character.val.range = ⊤ :=
      ((example_8_5_4_involution paritySize).1 character.val.range).resolve_left
        (mt MonoidHom.range_eq_bot_iff.mp character.property)
    rw [Subgroup.index_ker,onto,Subgroup.card_top,paritySize]
  let kernel : NontrivialCharacters G → DoubleSubgroups G :=
    fun character => ⟨character.val.ker,kernelIndex character⟩
  refine Equiv.ofBijective kernel ⟨?_,?_⟩
  · intro first second equal
    have sameKernel : first.val.ker = second.val.ker := congrArg Subtype.val equal
    apply Subtype.ext
    ext g
    have determined : ∀ a b : Parity, (a = 1 ↔ b = 1) → a = b := by decide
    exact determined _ _ (show g ∈ first.val.ker ↔ g ∈ second.val.ker by rw [sameKernel])
  rintro ⟨H,indexTwo⟩
  letI := Subgroup.normal_of_index_eq_two indexTwo
  let identify : (G ⧸ H) ≃* Parity := mulEquivOfPrimeCardEq indexTwo paritySize
  let character := identify.toMonoidHom.comp (QuotientGroup.mk' H)
  have kernelEquation : character.ker = H := by
    ext g
    change identify (QuotientGroup.mk' H g) = 1 ↔ g ∈ H
    rw [← map_one identify,identify.injective.eq_iff]
    exact QuotientGroup.eq_one_iff g
  have nontrivial : character ≠ 1 := by
    intro trivial
    have indexOne := Subgroup.index_eq_one.mpr
      (kernelEquation.symm.trans (MonoidHom.ker_eq_top_iff.mpr trivial))
    omega
  exact ⟨⟨character,nontrivial⟩,Subtype.ext kernelEquation⟩

-- The count is for the presentation. Identifying it with the geometric
-- surface group is a separate Chapter 7 obligation.
theorem p189_l12 (genus : ℕ) :
    Nat.card (DoubleSubgroups (HandleGroup genus)) = 2 ^ (2 * genus) - 1 ∧
    ∀ H K : DoubleSubgroups (HandleGroup genus),
      Nonempty (cosets H.val ≅ cosets K.val) ↔ H = K := by
  classical
  constructor
  · letI : Fintype (HandleGroup genus →* Parity) := Fintype.ofEquiv _ (handleCharacters genus).symm
    rw [← Nat.card_congr (parityKernels (G := HandleGroup genus))]
    unfold NontrivialCharacters
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun character => character = 1),
      Fintype.card_congr (handleCharacters genus)]
    simp [Pairs,Parity,Fintype.card_fun,mul_comm]
  intro H K
  letI := Subgroup.normal_of_index_eq_two H.property
  letI := Subgroup.normal_of_index_eq_two K.property
  constructor
  · rintro ⟨iso⟩
    exact Subtype.ext (le_antisymm (cosetMapInclusion iso.hom) (cosetMapInclusion iso.inv))
  rintro rfl
  exact ⟨Iso.refl _⟩
abbrev CountDoubleCoverOrbits := p189_l12

theorem p189_l12_genus_two : Nat.card (DoubleSubgroups (HandleGroup 2)) = 15 :=
  (p189_l12 2).1.trans (by decide)
abbrev FifteenDoubleCoverOrbits := p189_l12_genus_two

end Laures.ABasicCourseInTopology.Chapter08
