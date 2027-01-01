import Laures.ABasicCourseInTopology.Chapter08.SurfaceCharacters
import Laures.ABasicCourseInTopology.Chapter07.SurfaceGroups

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter06 Chapter07 CategoryTheory Topology Set

section
variable {X : Type*} [TopologicalSpace X]

/-- Plane charts make a space locally path connected. -/
theorem chartedLocalPaths (s : Charted X) : LocallyPathConnectedSpace X := by
  apply p118_l12.mpr
  intro x W hW
  obtain ⟨c,hc,rfl⟩ := s x
  obtain ⟨V,hV,joined,inside⟩ := p118_l12.mp (inferInstance : LocallyPathConnectedSpace ℂ) 0
    (c ⁻¹' W) (c.continuous.continuousAt.preimage_mem_nhds hW)
  exact ⟨c '' V,hc.isOpenMap.image_mem_nhds hV,joined.image c.continuous,image_subset_iff.mpr inside⟩

/-- Plane charts make a space semilocally simply connected. -/
theorem chartedSemilocal (s : Charted X) : Semilocal X := by
  apply example_8_4_5
  intro x
  obtain ⟨c,hc,rfl⟩ := s x
  refine ⟨range c,mem_range_self _,hc.isOpen_range,?_⟩
  rw [← image_univ]
  apply hc.isEmbedding.isSimplyConnected_image.mpr
  letI : ContractibleSpace ↥(univ : Set ℂ) := convex_univ.contractibleSpace ⟨0,trivial⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(univ : Set ℂ))
end

universe u
variable {B : Type u} [TopologicalSpace B]

/-- Path connected coverings with exactly two sheets over every point. -/
abbrev DoubleCover (B : Type u) [TopologicalSpace B] :=
  {P : Cover.{u,u} B // PathConnectedSpace P.total ∧ ∀ b, Nat.card (Fiber P.p b) = 2}

/-- Isomorphism of coverings over the base. -/
def sameCover (B : Type u) [TopologicalSpace B] : Setoid (DoubleCover B) where
  r P Q := Nonempty (P.val ≅ Q.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

theorem sheetCount [PathConnectedSpace B] (P : Cover.{u,u} B) (a b : B) :
    Nat.card (Fiber P.p a) = Nat.card (Fiber P.p b) := by
  let q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := ⟦PathConnectedSpace.somePath a b⟧
  exact Nat.card_congr (((Monodromy.{u,u} B).obj P).mapIso (asIso q)).toEquiv

/-- Two-sheeted path connected coverings correspond to subgroups of index two. -/
theorem countDoubleCovers [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    (semilocal : Semilocal B) (b : B) :
    Nat.card (Quotient (sameCover B)) = Nat.card (DoubleSubgroups (FundamentalGroup B b)) := by
  letI := corollary_8_5_1 semilocal b
  have local' (P : Cover.{u,u} B) : LocallyPathConnectedSpace P.total := p177_l30 P.covering
  let orbit (H : Subgroup (FundamentalGroup B b)) :
      cosets H ≅ (fiberAt b).obj (fromCosets b H).val :=
    ((fiberAt b).objObjPreimageIso (cosets H)).symm
  let make (H : DoubleSubgroups (FundamentalGroup B b)) : DoubleCover B :=
    ⟨(fromCosets b H.val).val,by
      letI := (fromCosets b H.val).property
      letI := local' (fromCosets b H.val).val
      exact .of_locallyPathConnectedSpace,fun a =>
      (sheetCount _ a b).trans ((Nat.card_congr
        ((orbit H.val).app (SingleObj.star _)).toEquiv).symm.trans H.property)⟩
  refine (Nat.card_congr (Equiv.ofBijective (fun H => (⟦make H⟧ : Quotient (sameCover B))) ⟨?_,?_⟩)).symm
  · intro H K same
    obtain ⟨f⟩ : Nonempty ((make H).val ≅ (make K).val) := Quotient.exact same
    letI := Subgroup.normal_of_index_eq_two H.property
    letI := Subgroup.normal_of_index_eq_two K.property
    let iso : cosets H.val ≅ cosets K.val := orbit H.val ≪≫ (fiberAt b).mapIso f ≪≫ (orbit K.val).symm
    exact Subtype.ext (le_antisymm (cosetMapInclusion iso.hom) (cosetMapInclusion iso.inv))
  · intro q
    induction q using Quotient.ind with | _ P
    letI := P.property.1
    obtain ⟨x⟩ : Nonempty (Fiber P.val.p b) :=
      (Nat.card_pos_iff.mp (by rw [P.property.2 b]; norm_num)).1
    have iso := p181_l29 P.val x
    refine ⟨⟨imageAt P.val.covering x,?_⟩,Quotient.sound ⟨?_⟩⟩
    · exact (Nat.card_congr (iso.app (SingleObj.star _)).toEquiv).trans (P.property.2 b)
    · exact (fiberAt b).preimageIso ((orbit _).symm ≪≫ iso)

theorem doubleSubgroupsAlong {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    Nat.card (DoubleSubgroups G) = Nat.card (DoubleSubgroups K) :=
  Nat.card_congr (e.mapSubgroup.toEquiv.subtypeEquiv fun H => by
    change H.index = 2 ↔ (H.map e.toMonoidHom).index = 2
    rw [Subgroup.index_map_of_bijective e.bijective])

theorem exercise_8_5_147 (n : Neck Torus Torus) :
    Nat.card (Quotient (sameCover (DoubleTorus n))) = 15 := by
  have S := doubleTorusShape n
  obtain ⟨x⟩ : Nonempty (DoubleTorus n) := handleNonempty (.attach .torus n)
  letI : Nonempty (DoubleTorus n) := ⟨x⟩
  letI := S.connected
  letI := chartedLocalPaths S.charts
  obtain ⟨φ⟩ := p157_l10 (.attach .torus n) x
  exact (countDoubleCovers (chartedSemilocal S.charts) x).trans
    ((doubleSubgroupsAlong φ).trans p189_l12_genus_two)
abbrev FifteenPretzelDoubles := @exercise_8_5_147
end Laures.ABasicCourseInTopology.Chapter08
