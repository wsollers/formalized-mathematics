import Kinsey.TopologyOfSurfaces.Chapter04.RadialMeshes

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter02 Function Set
noncomputable section

private def block : Bool → Fin 4 → Fin 8
  | false => ![0,1,2,3]
  | true => ![4,5,6,7]

private lemma block_inj (b : Bool) : Injective (block b) := by
  intro i j
  revert i j
  cases b <;> decide

private lemma listBlocks : ∀ i, ∃ b j, mesh₄ i = (tetraFaces j).image (block b) := by decide
private lemma allBlocks : ∀ b j, ∃ i, mesh₄ i = (tetraFaces j).image (block b) := by decide

private def pack (b : Bool) (w : Fin 4 → ℝ) : Fin 8 → ℝ :=
  if b then ![0,0,0,0,w 0,w 1,w 2,w 3] else ![w 0,w 1,w 2,w 3,0,0,0,0]

private lemma unpack (b : Bool) (w : Fin 4 → ℝ) (v : Fin 4) :
    pack b w (block b v) = w v := by cases b <;> fin_cases v <;> rfl

private lemma otherBlock (b : Bool) (w : Fin 4 → ℝ) (v : Fin 4) :
    pack b w (block (!b) v) = 0 := by cases b <;> fin_cases v <;> rfl

private lemma blocksCover : ∀ b v, (∃ j, block b j = v) ∨ (∃ j, block (!b) j = v) := by
  decide

private lemma blockMass (b : Bool) (w : Fin 8 → ℝ)
    (zero : ∀ j, w (block (!b) j) = 0) : ∑ j, w (block b j) = ∑ v, w v := by
  rw [← Finset.sum_image (f := w) (s := Finset.univ) (g := block b)
    (block_inj b).injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ missing
  rcases blocksCover b v with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact (missing (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  · exact zero j

private def place (b : Bool) (p : MeshSpace tetraFaces) : MeshSpace mesh₄ := by
  refine ⟨pack b p.val,?_,?_,?_⟩
  · intro v
    rcases blocksCover b v with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [unpack]; exact p.property.1 j
    · rw [otherBlock]
  · obtain ⟨j,off⟩ := p.property.2.1
    obtain ⟨i,eq⟩ := allBlocks b j
    refine ⟨i,fun v missing => ?_⟩
    rw [eq] at missing
    rcases blocksCover b v with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact (unpack b p.val k).trans (off k fun hit => missing (Finset.mem_image_of_mem _ hit))
    · exact otherBlock b p.val k
  · rw [← blockMass b _ (otherBlock b p.val)]
    simp only [unpack,p.property.2.2]

private lemma place_cont (b : Bool) : Continuous (place b) := by
  suffices Continuous (fun p : MeshSpace tetraFaces => pack b p.val) from this.subtype_mk _
  apply continuous_pi
  intro v
  rcases blocksCover b v with ⟨k,rfl⟩|⟨k,rfl⟩
  · simp only [unpack]
    exact (continuous_apply k).comp continuous_subtype_val
  · simp only [otherBlock]
    exact continuous_const

private lemma place_inj (b : Bool) : Injective (place b) := by
  intro p q eq
  apply Subtype.ext
  funext j
  exact (unpack b p.val j).symm.trans
    ((congrFun (congrArg Subtype.val eq) (block b j)).trans (unpack b q.val j))

private lemma separateBlocks (p q : MeshSpace tetraFaces) : place false p ≠ place true q := by
  intro eq
  have zero (j) : p.val j = 0 :=
    (unpack false p.val j).symm.trans
      ((congrFun (congrArg Subtype.val eq) (block false j)).trans (otherBlock true q.val j))
  have total := p.property.2.2
  simp [zero] at total

private lemma place_cover (w : MeshSpace mesh₄) : ∃ b p, place b p = w := by
  obtain ⟨i,off⟩ := w.property.2.1
  obtain ⟨b,j,eq⟩ := listBlocks i
  rw [eq] at off
  have apart : ∀ c k l, block c k ≠ block (!c) l := by decide
  have zero (l) : w.val (block (!b) l) = 0 := by
    apply off
    intro hit
    obtain ⟨k,_,same⟩ := Finset.mem_image.mp hit
    exact apart b k l same
  have support : OnMesh tetraFaces (w.val ∘ block b) := by
    refine ⟨j,fun k missing => off _ ?_⟩
    intro hit
    obtain ⟨l,member,same⟩ := Finset.mem_image.mp hit
    exact missing (block_inj b same ▸ member)
  let p : MeshSpace tetraFaces := ⟨w.val ∘ block b,fun k => w.property.1 _,support,
    (blockMass b w.val zero).trans w.property.2.2⟩
  refine ⟨b,p,Subtype.ext ?_⟩
  funext v
  rcases blocksCover b v with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact unpack b p.val k
  · exact (otherBlock b p.val k).trans (zero k).symm

theorem exercise_4_13_4 : Nonempty (MeshSpace mesh₄ ≃ₜ (UnitTwoSphere ⊕ UnitTwoSphere)) := by
  letI := meshSpace_compact tetraFaces
  let f := Sum.elim (place false) (place true)
  have bij : Bijective f := by
    constructor
    · rintro (p|p) (q|q) same
      · exact congrArg Sum.inl (place_inj false same)
      · exact (separateBlocks p q same).elim
      · exact (separateBlocks q p same.symm).elim
      · exact congrArg Sum.inr (place_inj true same)
    · intro w
      obtain ⟨b,p,eq⟩ := place_cover w
      cases b
      · exact ⟨.inl p,eq⟩
      · exact ⟨.inr p,eq⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    ((place_cont false).sumElim (place_cont true))
  obtain ⟨sphere⟩ := tetraSphere
  exact ⟨e.symm.trans (sphere.sumCongr sphere)⟩
abbrev TwoTetrahedralShellsAreTwoSpheres := exercise_4_13_4

end
end Kinsey.TopologyOfSurfaces.Chapter04
