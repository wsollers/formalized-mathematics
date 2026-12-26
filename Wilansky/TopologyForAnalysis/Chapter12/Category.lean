import Wilansky.TopologyForAnalysis.Chapter12.OpenImages
import Wilansky.TopologyForAnalysis.Chapter07.Maximality
import Wilansky.TopologyForAnalysis.Chapter09.Applications
import Wilansky.TopologyForAnalysis.Chapter06.Products

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace Filter
open scoped Pointwise

private theorem locallyMeagre {X : Type*} [TopologicalSpace X]
    (localSmall : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsMeagre V) :
    IsMeagre (univ : Set X) := by
  let allowed (family : Set (Set X)) :=
    (∀ U ∈ family, IsOpen U ∧ IsMeagre U) ∧ family.Pairwise Disjoint
  have character : Chapter07.FiniteCharacter allowed := by
    intro family
    constructor
    · exact fun valid subset inside _ =>
        ⟨fun _ member => valid.1 _ (inside member),valid.2.mono inside⟩
    intro valid
    refine ⟨fun U member => (valid _ (singleton_subset_iff.mpr member)
      (finite_singleton U)).1 U rfl,?_⟩
    intro U first V second different
    have pair := valid {U,V} (insert_subset first (singleton_subset_iff.mpr second))
      ((finite_singleton V).insert U)
    exact pair.2 (by simp) (by simp) different
  obtain ⟨family,maximal⟩ := Chapter07.problem_7_3_201 character ⟨∅,by simp [allowed]⟩
  let D := ⋃₀ family
  have opened : IsOpen D := isOpen_sUnion fun _ member => (maximal.1.1 _ member).1
  have dense : Dense D := by
    apply dense_iff_inter_open.mpr
    intro U openU inhabited
    by_contra absent
    obtain ⟨x,member⟩ := inhabited
    obtain ⟨V,openV,hit,small⟩ := localSmall x
    have disjoint (W : Set X) (belongs : W ∈ family) : Disjoint (U ∩ V) W :=
      disjoint_left.mpr fun y inside both =>
        absent ⟨y,inside.1,mem_sUnion.mpr ⟨W,belongs,both⟩⟩
    have enlarge : allowed (insert (U ∩ V) family) := by
      constructor
      · rintro _ (rfl|belongs)
        · exact ⟨openU.inter openV,small.mono inter_subset_right⟩
        exact maximal.1.1 _ belongs
      intro A first B second different
      rcases first with rfl|first <;> rcases second with rfl|second
      · exact (different rfl).elim
      · exact disjoint _ second
      · exact (disjoint _ first).symm
      exact maximal.1.2 first second different
    have belongs := maximal.2 enlarge (subset_insert _ _) (mem_insert _ _)
    exact disjoint_left.mp (disjoint _ belongs) ⟨member,hit⟩ ⟨member,hit⟩
  let pieces (i : family) := (Subtype.val : D → X) ⁻¹' i.val
  have cover : ⋃ i, pieces i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨U,belongs,inside⟩ := mem_sUnion.mp x.property
    exact mem_iUnion.mpr ⟨⟨U,belongs⟩,inside⟩
  have apart : Pairwise fun i j => Disjoint (pieces i) (pieces j) :=
    fun i j different => disjoint_left.mpr fun _ first second =>
      disjoint_left.mp (maximal.1.2 i.property j.property (mt Subtype.ext different)) first second
  have openPiece (i : family) : IsOpen (pieces i) :=
    (maximal.1.1 _ i.property).1.preimage continuous_subtype_val
  have clopen (i : family) : IsClopen (pieces i) := by
    refine ⟨isOpen_compl_iff.mp ?_,openPiece i⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x outside
    obtain ⟨j,hit⟩ := iUnion_eq_univ_iff.mp cover x
    have different : i ≠ j := fun same => outside (same.symm ▸ hit)
    exact mem_of_superset ((openPiece j).mem_nhds hit) (fun y member both =>
      disjoint_left.mp (apart different) both member)
  have small := Chapter09.problem_9_3_124 pieces apart cover clopen (fun i =>
    (maximal.1.1 _ i.property).2.preimage_of_isOpenMap continuous_subtype_val
      opened.isOpenMap_subtype_val)
  have thin : IsMeagre D := by simpa using (Chapter09.problem_9_3_7 opened univ).mp small
  have negligible : IsNowhereDense Dᶜ :=
    (isClosed_isNowhereDense_iff_compl.mpr (by simpa using And.intro opened dense)).2
  simpa using thin.union negligible.isMeagre

variable {G : Type*} [Group G]
theorem problem_12_1_118 {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalGroup (A i)] :
    @IsTopologicalGroup (∀ i, A i) (Chapter06.BoxTopology A) _ := by
  letI : TopologicalSpace (∀ i, A i) := Chapter06.BoxTopology A
  apply problem_12_1_4
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨sides,opened,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ member
  have rectangles (i : ι) : ∃ U ∈ 𝓝 (x i), ∃ V ∈ 𝓝 (y i),
      U ×ˢ V ⊆ (fun p : A i × A i => p.1 * p.2⁻¹) ⁻¹' sides i :=
    mem_nhds_prod_iff.mp ((continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
      ((opened i).mem_nhds (member i trivial)))
  choose U left V right small using rectangles
  have near (z : ∀ i, A i) (W : ∀ i, Set (A i)) (around : ∀ i, W i ∈ 𝓝 (z i)) :
      Chapter06.Box (fun i => interior (W i)) ∈ 𝓝 z :=
    (show IsOpen (Chapter06.Box (fun i => interior (W i))) from
      isOpen_generateFrom_of_mem ⟨_,fun _ => isOpen_interior,rfl⟩).mem_nhds
        (fun i _ => mem_interior_iff_mem_nhds.mpr (around i))
  exact mem_nhds_prod_iff.mpr ⟨_,near x U left,_,near y V right,fun p hit i _ =>
    small i (show (p.1 i,p.2 i) ∈ U i ×ˢ V i from
      ⟨interior_subset (hit.1 i trivial),interior_subset (hit.2 i trivial)⟩)⟩
abbrev BoxProductsPreserveGroupOperations := @problem_12_1_118 -- 270:45-46

theorem problem_12_1_203 {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Nontrivial A] :
    ∃ S : Subgroup (ℕ → A), S ≠ ⊤ ∧ IsOpen (S : Set (ℕ → A)) ∧ IsCompact (S : Set (ℕ → A)) := by
  let S : Subgroup (ℕ → A) := {
    carrier := {x | x 0 = 1}
    one_mem' := rfl
    mul_mem' := fun {x y} hx hy => show x 0 * y 0 = 1 by rw [hx,hy,one_mul]
    inv_mem' := fun {x} hx => show (x 0)⁻¹ = 1 by rw [hx,inv_one] }
  refine ⟨S,?_,(isOpen_discrete {1}).preimage (continuous_apply 0),
    (isClosed_singleton.preimage (continuous_apply 0)).isCompact⟩
  obtain ⟨a,ne⟩ := exists_ne (1 : A)
  intro all
  exact ne (show (fun _ : ℕ => a) ∈ S by rw [all]; trivial)
abbrev CompactOpenProperSubgroupOfBinaryPower := @problem_12_1_203 -- 271:23

theorem problem_12_1_115 [TopologicalSpace G] [IsTopologicalGroup G] :
    BaireSpace G ↔ ¬ IsMeagre (univ : Set G) := by
  refine ⟨fun _ => not_isMeagre_of_isOpen isOpen_univ univ_nonempty,fun large =>
    Chapter09.theorem_9_3_3.mpr ?_⟩
  rintro U opened ⟨u,member⟩ small
  apply large
  apply locallyMeagre
  intro x
  let shift := Homeomorph.mulLeft (x*u⁻¹)
  exact ⟨shift '' U,shift.isOpenMap _ opened,⟨u,member,inv_mul_cancel_right x u⟩,
    shift.isInducing.isMeagre_image small⟩
abbrev BaireGroupsByCategoryOfWholeSpace := @problem_12_1_115 -- 270:31-35

theorem problem_12_2_118 {s t : TopologicalSpace G} (first : @IsTopologicalGroup G s _)
    (second : @IsTopologicalGroup G t _) (fine : s ≤ t)
    (firstLC : @LocallyCompactSpace G s) (_firstT2 : @T2Space G s) (secondT2 : @T2Space G t)
    (firstSep : @SeparableSpace G s) (_secondSep : @SeparableSpace G t)
    (large : ¬ @IsMeagre G t univ) : s = t := by
  have baire := (@problem_12_1_115 G _ t second).mpr large
  have opened : @IsOpenMap G G s t id :=
    @problem_12_2_117_a G G _ _ t second s first (MonoidHom.id G) firstLC firstSep secondT2
      baire (continuous_id_of_le fine) Function.surjective_id
  exact le_antisymm fine (fun U openU => by simpa using opened U openU)
abbrev ComparableLocallyCompactAndBaireTopologies := @problem_12_2_118 -- 279:62-65

end Wilansky.TopologyForAnalysis.Chapter12
