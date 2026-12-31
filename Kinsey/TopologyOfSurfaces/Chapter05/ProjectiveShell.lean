import Kinsey.TopologyOfSurfaces.Chapter05.ProjectiveMinimum
import Kinsey.TopologyOfSurfaces.Chapter05.Pyramids

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter02 Chapter04 Finset

namespace ProjectiveShell

abbrev Edge := ↥(sides mesh₃)

def boundary (i : Fin 10) : Finset Edge := univ.filter fun e => e.val ⊆ mesh₃ i

private lemma three (i : Fin 10) : (boundary i).card = 3 := by
  have image : (boundary i).image Subtype.val = (mesh₃ i).powersetCard 2 := by
    ext e
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨a,member,rfl⟩
      exact ⟨(mem_filter.mp member).2,((in_sides mesh₃ _).mp a.property).1⟩
    · rintro ⟨sub,size⟩
      exact ⟨⟨e,(in_sides mesh₃ e).mpr ⟨size,i,sub⟩⟩,mem_filter.mpr ⟨mem_univ _,sub⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,image,card_powersetCard,
    exercise_4_12_3.1 i]
  decide

private lemma five : ∀ v : Fin 6, (univ.filter fun i => v ∈ mesh₃ i).card = 5 := by
  decide

def shell : Shell (Fin 6) Edge (Fin 10) where
  corners := mesh₃
  sides := boundary
  paired := by
    intro e
    obtain ⟨size,i,hit⟩ := (in_sides mesh₃ _).mp e.property
    obtain ⟨a,b,ne,pair⟩ := exercise_4_12_3.2.2.1 e.val size ⟨i,hit⟩
    refine card_eq_two.mpr ⟨a,b,ne,?_⟩
    ext j
    simpa [boundary,edgeStar] using Set.ext_iff.mp pair j
  same := fun i => (exercise_4_12_3.1 i).trans (three i).symm
  polygon := fun i => Pyramid.polygonOrder (exercise_4_12_3.1 i).ge
  link := fun v => Pyramid.polygonOrder (by rw [five v]; decide)

end ProjectiveShell

-- Transport the tetrahedron, not an Euler number whose invariance would
-- require a comparison of arbitrary cell structures.
theorem p109_l29 :
    RegularPolyhedron ProjectiveShell.shell 3 5 ∧
    ClosedSurfaceIncidence ProjectiveShell.shell.corners ∧
    Nonempty (MeshSpace ProjectiveShell.shell.corners ≃ₜ ProjectivePlane) ∧
    ¬ Nonempty (MeshSpace ProjectiveShell.shell.corners ≃ₜ UnitTwoSphere) := by
  refine ⟨⟨ProjectiveShell.three,ProjectiveShell.five⟩,exercise_4_12_3,exercise_4_13_3,?_⟩
  rintro ⟨sphere⟩
  obtain ⟨plane⟩ := exercise_4_13_3
  obtain ⟨tetrahedron⟩ := tetraSphere
  let T := triangulateMesh exercise_5_15_3_incidence.1
    (tetrahedron.trans (sphere.symm.trans plane))
  have lower : 10 ≤ Fintype.card (Fin 4) :=
    (exercise_5_15_2_projective.1 T exercise_5_15_3_incidence.1).2.2
  exact (by decide : ¬ 10 ≤ Fintype.card (Fin 4)) lower
abbrev RegularNonsphericalProjectiveShell := p109_l29

end Kinsey.TopologyOfSurfaces.Chapter05
