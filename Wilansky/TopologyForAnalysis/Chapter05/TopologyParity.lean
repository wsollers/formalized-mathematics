import Wilansky.TopologyForAnalysis.Chapter05.ConnectedConstructions

namespace Wilansky.TopologyForAnalysis.Chapter05
open Chapter02
variable {n : ℕ}

private theorem pairedCard {A : Type*} [DecidableEq A] (pair : A → A)
    (involution : Function.Involutive pair) (pool : Finset A)
    (stable : ∀ a ∈ pool, pair a ∈ pool) (moves : ∀ a ∈ pool, pair a ≠ a) :
    Even pool.card := by
  induction pool using Finset.strongInductionOn with
  | _ pool smaller =>
    rcases pool.eq_empty_or_nonempty with rfl | ⟨a,member⟩
    · exact ⟨0,rfl⟩
    have partner := Finset.mem_erase.mpr ⟨moves a member,stable a member⟩
    let rest := (pool.erase a).erase (pair a)
    have subset : rest ⊆ pool :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have proper : rest ⊂ pool :=
      ⟨subset,fun all => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (all member))) rfl⟩
    have closed : ∀ b ∈ rest, pair b ∈ rest := by
      intro b inside
      obtain ⟨different,other⟩ := Finset.mem_erase.mp inside
      obtain ⟨distinct,belongs⟩ := Finset.mem_erase.mp other
      refine Finset.mem_erase.mpr ⟨involution.injective.ne distinct,Finset.mem_erase.mpr
        ⟨?_,stable b belongs⟩⟩
      intro equal
      exact different ((involution b).symm.trans (congrArg pair equal))
    obtain ⟨k,twice⟩ := smaller rest proper closed (fun b hit => moves b (subset hit))
    refine ⟨k+1,?_⟩
    have first := Finset.card_erase_add_one member
    have second : rest.card + 1 = (pool.erase a).card := Finset.card_erase_add_one partner
    omega

private def dual (family : FamilyCode n) : FamilyCode n :=
  Finset.univ.filter fun U => Uᶜ ∈ family

private theorem dualMember {family : FamilyCode n} {U : Finset (Fin n)} :
    U ∈ dual family ↔ Uᶜ ∈ family := by simp [dual]

private theorem doubleDual : Function.Involutive (dual (n := n)) := by
  intro family
  ext U
  simp only [dualMember,compl_compl]

private theorem connectedDual {family : FamilyCode n}
    (valid : passesTopologyTest family) (connected : noProperClopen family) :
    passesTopologyTest (dual family) ∧ noProperClopen (dual family) := by
  refine ⟨⟨dualMember.mpr (by rw [Finset.compl_empty]; exact valid.2.1),
    dualMember.mpr (by rw [Finset.compl_univ]; exact valid.1),?_⟩,?_⟩
  · intro U left V right
    have both := valid.2.2 _ (dualMember.mp left) _ (dualMember.mp right)
    rw [dualMember,dualMember,Finset.compl_inter,Finset.compl_union]
    exact both.symm
  · intro U left right
    exact connected U (by simpa using dualMember.mp right) (dualMember.mp left)

private def trivialFamily (n : ℕ) : FamilyCode n := {∅,Finset.univ}

private theorem onlyFixedFamily {family : FamilyCode n}
    (valid : passesTopologyTest family) (connected : noProperClopen family)
    (fixed : dual family = family) : family = trivialFamily n := by
  ext U
  simp only [trivialFamily,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨fun member => connected U member (dualMember.mp (fixed.symm ▸ member)),?_⟩
  rintro (rfl | rfl)
  · exact valid.1
  · exact valid.2.1

theorem problem_5_2_205_e (n : ℕ) : Odd (ConnectedTopologyCount n) := by
  let pool := Finset.univ.filter fun family : FamilyCode n =>
    passesTopologyTest family ∧ noProperClopen family
  have member : trivialFamily n ∈ pool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by simp [trivialFamily],
      by simp [trivialFamily],?_⟩,?_⟩
    · simp [trivialFamily]
    · intro U hit _
      simpa [trivialFamily] using hit
  have stable : ∀ family ∈ pool.erase (trivialFamily n),
      dual family ∈ pool.erase (trivialFamily n) := by
    intro family inside
    obtain ⟨different,belongs⟩ := Finset.mem_erase.mp inside
    obtain ⟨_,valid,connected⟩ := Finset.mem_filter.mp belongs
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,connectedDual valid connected⟩⟩
    intro equal
    have trivialDual : dual (trivialFamily n) = trivialFamily n := by
      ext U
      simp [dualMember,trivialFamily,or_comm]
    exact different ((doubleDual family).symm.trans ((congrArg dual equal).trans trivialDual))
  have moves : ∀ family ∈ pool.erase (trivialFamily n), dual family ≠ family := by
    intro family inside fixed
    obtain ⟨different,belongs⟩ := Finset.mem_erase.mp inside
    obtain ⟨_,valid,connected⟩ := Finset.mem_filter.mp belongs
    exact different (onlyFixedFamily valid connected fixed)
  obtain ⟨k,twice⟩ := pairedCard dual doubleDual _ stable moves
  change Odd pool.card
  exact ⟨k,by have := Finset.card_erase_add_one member; omega⟩
abbrev ConnectedTopologyCountOdd := problem_5_2_205_e

theorem problem_5_2_205_f (n : ℕ) (enough : 2 ≤ n) : Even (ConnectedKolmogorovCount n) := by
  apply pairedCard dual doubleDual
  · intro family inside
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at inside ⊢
    obtain ⟨valid,connected,separate⟩ := inside
    obtain ⟨legal,whole⟩ := connectedDual valid connected
    refine ⟨legal,whole,?_⟩
    intro x y different
    obtain ⟨U,member,distinguishes⟩ := separate x y different
    refine ⟨Uᶜ,dualMember.mpr (by simpa using member),?_⟩
    simpa only [Finset.mem_compl,not_iff_not] using distinguishes
  · intro family inside fixed
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at inside
    obtain ⟨valid,connected,separate⟩ := inside
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    obtain ⟨U,member,different⟩ := separate x y (by simp [x,y])
    rw [onlyFixedFamily valid connected fixed] at member
    simp only [trivialFamily,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> simp at different
abbrev ConnectedKolmogorovCountEven := problem_5_2_205_f

end Wilansky.TopologyForAnalysis.Chapter05
