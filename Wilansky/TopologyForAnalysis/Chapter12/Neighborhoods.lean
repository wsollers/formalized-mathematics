import Wilansky.TopologyForAnalysis.Chapter12.GroupStructures
import Mathlib.Topology.Algebra.FilterBasis

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter TopologicalSpace Chapter03
open scoped Pointwise
variable {G : Type*} [Group G]

def p261_l43 (U : Set G) := U⁻¹ = U
abbrev SymmetricSubset := @p261_l43 -- 261:41-43

section
variable [TopologicalSpace G] [IsTopologicalGroup G]
abbrev p261_l05 (a : G) := Homeomorph.mulLeft a
abbrev LeftTranslation := @p261_l05 -- 261:4-11 =Homeomorph.mulLeft
abbrev p261_l06 (a : G) := Homeomorph.mulRight a
abbrev RightTranslation := @p261_l06 -- 261:6-11 =Homeomorph.mulRight

theorem p261_l12 (x : G) (N : Set G) : N ∈ 𝓝 x ↔ LeftTranslate x⁻¹ N ∈ 𝓝 (1 : G) := by
  have same : LeftTranslate x⁻¹ N = (x * ·) ⁻¹' N := by
    ext y
    constructor
    · rintro ⟨z,hit,rfl⟩
      simpa using hit
    exact fun hit => ⟨x*y,hit,inv_mul_cancel_left _ _⟩
  rw [same,← map_mul_left_nhds_one x]
  rfl
abbrev MoveNeighborhoodToUnit := @p261_l12 -- 261:12-17 map_mul_left_nhds_one

theorem p261_l18 (x : G) : (𝓝 x).HasBasis (fun U => U ∈ 𝓝 (1 : G)) (LeftTranslate x) := by
  rw [← map_mul_left_nhds_one x]
  exact (𝓝 (1 : G)).basis_sets.map (x * ·)
abbrev UnitTranslatesFormLocalBase := @p261_l18 -- 261:17-28

theorem p261_l29 {ι : Type*} {F : Filter ι} {u : ι → G} {x : G} :
    Tendsto u F (𝓝 x) ↔ Tendsto (fun i => x⁻¹*u i) F (𝓝 1) :=
  ⟨fun limit => by simpa using limit.const_mul x⁻¹,fun limit => by
    simpa using limit.const_mul x⟩
abbrev ConvergenceByLeftDifferences := @p261_l29 -- 261:28-36

abbrev p261_l37 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  Homeomorph.inv G
abbrev InversionHomeomorphism := p261_l37 -- 261:37-38 =Homeomorph.inv
theorem p261_l40 {U : Set G} (near : U ∈ 𝓝 1) :
    U ∩ U⁻¹ ∈ 𝓝 (1 : G) ∧ SymmetricSubset (U ∩ U⁻¹) := by
  refine ⟨inter_mem near (inv_mem_nhds_one G near), ?_⟩
  ext x
  change x⁻¹ ∈ U ∧ x⁻¹⁻¹ ∈ U ↔ x ∈ U ∧ x⁻¹ ∈ U
  simp [and_comm]
abbrev SymmetrizeNeighborhood := @p261_l40 -- 261:38-43
theorem p261_l44 : (𝓝 (1 : G)).HasBasis (fun U => U ∈ 𝓝 (1 : G) ∧ SymmetricSubset U) id :=
  ⟨fun _ => ⟨fun near => ⟨_, p261_l40 near, inter_subset_left⟩,
    fun ⟨_,valid,sub⟩ => mem_of_superset valid.1 sub⟩⟩
abbrev SymmetricUnitBasis := @p261_l44 -- 261:43-44

theorem equation_12_1_1 {ι : Type*} {F : Filter ι} {u : ι → G}
    (limit : Tendsto u F (𝓝 1)) (a : G) : Tendsto (fun i => a*u i*a⁻¹) F (𝓝 1) := by
  simpa using (limit.const_mul a).mul_const a⁻¹
abbrev InnerConjugationPreservesUnitLimit := @equation_12_1_1 -- 265:15-20
theorem equation_12_1_2 {ι : Type*} {F : Filter ι} {u : ι → G} {x : G} :
    (Tendsto u F (𝓝 x) ↔ Tendsto (fun i => x⁻¹*u i) F (𝓝 1)) ∧
    (Tendsto u F (𝓝 x) ↔ Tendsto (fun i => u i*x⁻¹) F (𝓝 1)) :=
  ⟨p261_l29,fun limit => by simpa using limit.mul_const x⁻¹,
    fun limit => by simpa using limit.mul_const x⟩
abbrev ConvergenceByEitherDifference := @equation_12_1_2 -- 265:22-36

theorem problem_12_1_3_a (a : G) :
    (fun x => a*x*a⁻¹) = LeftTranslation a ∘ RightTranslation a⁻¹ ∧
    (fun x => a*x*a⁻¹) = RightTranslation a⁻¹ ∘ LeftTranslation a :=
  ⟨funext fun x => mul_assoc a x _,rfl⟩
abbrev ConjugationAsTranslations := @problem_12_1_3_a -- 267:41-42
theorem problem_12_1_3_b (a : G) : TopologicalAutomorphism (MulAut.conj a).toMonoidHom :=
  ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).isHomeomorph
abbrev ConjugationIsTopologicalAutomorphism := @problem_12_1_3_b -- 267:42-43
theorem problem_12_1_3_c {A : Type*} [CommGroup A] (a x : A) : a*x*a⁻¹ = x := by
  simp [mul_right_comm]
abbrev AbelianConjugationIsIdentity := @problem_12_1_3_c -- 267:43-44

theorem problem_12_1_6 {U : Set G} (opened : IsOpen U) (A : Set G) :
    IsOpen (U*A) ∧ IsOpen (A*U) := ⟨opened.mul_right,opened.mul_left⟩
abbrev OpenFactorMakesProductOpen := @problem_12_1_6 -- 267:57-58 IsOpen.mul_right IsOpen.mul_left
theorem problem_12_1_16_a (A : Set G) : closure (A⁻¹) = (closure A)⁻¹ := (inv_closure A).symm
abbrev InversionCommutesWithClosure := @problem_12_1_16_a -- 268:54 inv_closure
theorem problem_12_1_16_b {A : Set G} (symmetry : SymmetricSubset A) :
    SymmetricSubset (closure A) := (inv_closure A).trans (congrArg closure symmetry)
abbrev SymmetricClosure := @problem_12_1_16_b -- 268:54-55

theorem problem_12_1_17 : (𝓝 (1 : G)).HasBasis
    (fun U => U ∈ 𝓝 (1 : G) ∧ IsClosed U ∧ SymmetricSubset U) id := by
  refine ⟨fun U => ⟨fun near => ?_, fun ⟨_,valid,sub⟩ => mem_of_superset valid.1 sub⟩⟩
  obtain ⟨V,member,closed,symm,small⟩ := exists_closed_nhds_one_inv_eq_mul_subset near
  exact ⟨V,⟨member,closed,symm⟩,fun x hit => small ⟨x,hit,1,mem_of_mem_nhds member,mul_one x⟩⟩
abbrev ClosedSymmetricUnitBasis := @problem_12_1_17 -- 268:56-58 exists_closed_nhds_one_inv_eq_mul_subset
end

theorem problem_12_1_15 {t s : TopologicalSpace G} (first : @IsTopologicalGroup G t _)
    (second : @IsTopologicalGroup G s _) :
    t ≤ s ↔ @nhds G t 1 ≤ @nhds G s 1 := by
  refine ⟨fun finer => nhds_mono finer, fun finer => le_of_nhds_le_nhds fun x => ?_⟩
  have translate (top : TopologicalSpace G) (law : @IsTopologicalGroup G top _) :
      map (x * ·) (@nhds G top 1) = @nhds G top x := by
    letI := top
    exact map_mul_left_nhds_one x
  rw [← translate t first,← translate s second]
  exact map_mono finer
abbrev GroupTopologyOrderAtUnit := @problem_12_1_15 -- 268:50-53

section
variable [TopologicalSpace G]
theorem lemma_12_1_1_inv :
    ContinuousAt (Inv.inv : G → G) 1 ↔ ∀ U ∈ 𝓝 (1 : G), U⁻¹ ∈ 𝓝 (1 : G) := by
  rw [ContinuousAt,inv_one,tendsto_def]
  rfl
abbrev InversionTestAtUnit := @lemma_12_1_1_inv -- 261:49-53
theorem lemma_12_1_1_mul :
    ContinuousAt (fun pair : G × G => pair.1 * pair.2) (1,1) ↔
    ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V*V ⊆ U := by
  simp only [ContinuousAt,one_mul,nhds_prod_eq,tendsto_def,Filter.mem_prod_iff]
  constructor
  · intro continuous U near
    obtain ⟨V,left,W,right,small⟩ := continuous U near
    refine ⟨_,inter_mem left right,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact small (show (x,y) ∈ V ×ˢ W from ⟨hx.1,hy.2⟩)
  intro squares U near
  obtain ⟨V,member,small⟩ := squares U near
  exact ⟨V,member,V,member,fun _ pair => small (mul_mem_mul pair.1 pair.2)⟩
abbrev MultiplicationTestAtUnit := @lemma_12_1_1_mul -- 261:54-262:8

def ConjugationRefines (B : Set (Set G)) :=
  ∀ a : G, ∀ U ∈ B, ∃ V ∈ B, ∀ x ∈ V, a*x*a⁻¹ ∈ U

theorem theorem_12_1_5 : IsTopologicalGroup G ↔
    (∀ a : G, IsOpenMap (a * ·)) ∧ (∀ U ∈ 𝓝 (1 : G), U⁻¹ ∈ 𝓝 (1 : G)) ∧
    (∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), V*V ⊆ U) ∧ ConjugationRefines (𝓝 (1 : G)).sets := by
  constructor
  · intro law
    refine ⟨isOpenMap_mul_left,fun _ => inv_mem_nhds_one G,
      lemma_12_1_1_mul.mp continuous_mul.continuousAt,fun a U near => ?_⟩
    exact ⟨_,equation_12_1_1 (tendsto_id : Tendsto id (𝓝 (1 : G)) (𝓝 1)) a near,
      fun _ hit => hit⟩
  rintro ⟨opened,inverse,square,conjugate⟩
  apply IsTopologicalGroup.of_nhds_one
  · change Tendsto (fun pair : G × G => pair.1 * pair.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1)
    simpa only [ContinuousAt,nhds_prod_eq,one_mul] using lemma_12_1_1_mul.mpr square
  · exact fun U near => inverse U near
  · intro a
    let translation : G ≃ₜ G :=
      (Equiv.mulLeft a).toHomeomorphOfContinuousOpen
        (continuous_def.mpr fun U openU => by
          rw [show (Equiv.mulLeft a) ⁻¹' U = LeftTranslate a⁻¹ U by
            ext x
            exact ⟨fun hit => ⟨_,hit,inv_mul_cancel_left a x⟩,by
              rintro ⟨y,member,rfl⟩; change a*(a⁻¹*y) ∈ U; simpa⟩]
          exact opened _ _ openU) (opened a)
    simpa [translation] using (translation.map_nhds_eq 1).symm
  · intro a
    rw [tendsto_def]
    intro U near
    obtain ⟨V,member,small⟩ := conjugate a U near
    exact mem_of_superset member (fun x hit => small x hit)
abbrev FourUnitNeighborhoodTests := @theorem_12_1_5 -- 264:41-265:48 IsTopologicalGroup.of_nhds_one

theorem problem_12_1_4 (difference : Continuous (fun pair : G × G => pair.1 * pair.2⁻¹)) :
    IsTopologicalGroup G := by
  have inverse : Continuous (Inv.inv : G → G) := by
    simpa [Function.comp_def] using difference.comp
      ((continuous_const (y := (1 : G))).prodMk (continuous_id (X := G)))
  exact { continuous_inv := inverse
          continuous_mul := by
            simpa [Function.comp_def] using difference.comp
              (continuous_fst.prodMk (inverse.comp continuous_snd)) }
abbrev ContinuousDifferenceSuffices := @problem_12_1_4 -- 267:37-50
end

theorem p266_l03 {B : Set (Set G)} (base : IsFilterBase B)
    (symmetric : ∀ U ∈ B, SymmetricSubset U) (squares : ∀ U ∈ B, ∃ V ∈ B, V*V ⊆ U) :
    ∀ U ∈ B, (1 : G) ∈ U := by
  intro U member
  obtain ⟨V,inside,small⟩ := squares U member
  obtain ⟨x,hit⟩ := base.nonempty V inside
  have inverted : x⁻¹ ∈ V := show x ∈ V⁻¹ from (symmetric V inside).symm ▸ hit
  exact small ⟨x,hit,x⁻¹,inverted,mul_inv_cancel x⟩
abbrev BasisUnitMembershipAutomatic := @p266_l03 -- 266:3-6

theorem theorem_12_1_6 {B : Set (Set G)} (base : IsFilterBase B)
    (symmetric : ∀ U ∈ B, SymmetricSubset U) (squares : ∀ U ∈ B, ∃ V ∈ B, V*V ⊆ U)
    (conjugate : ConjugationRefines B) :
    ∃! t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧
      (@nhds G t 1).HasBasis (fun U => U ∈ B) id := by
  let data : GroupFilterBasis G := {
    sets := B
    nonempty := base.inhabited
    inter_sets := fun first second => base.refines _ first _ second
    one' := fun member => p266_l03 base symmetric squares _ member
    mul' := fun member => squares _ member
    inv' := fun {U} member => ⟨U,member,show U ⊆ U⁻¹ from (symmetric U member).ge⟩
    conj' := fun a {U} member => by
      obtain ⟨V,inside,small⟩ := conjugate a U member
      exact ⟨V,inside,fun _ hit => small _ hit⟩ }
  refine ⟨data.topology,⟨data.isTopologicalGroup,data.nhds_one_hasBasis⟩,?_⟩
  rintro t ⟨law,localBase⟩
  have same := localBase.eq_of_same_basis data.nhds_one_hasBasis
  exact le_antisymm ((problem_12_1_15 law data.isTopologicalGroup).mpr same.le)
    ((problem_12_1_15 data.isTopologicalGroup law).mpr same.ge)
abbrev UniqueGroupTopologyFromSymmetricBasis := @theorem_12_1_6 -- 265:53-266:30 GroupFilterBasis.topology

theorem p265_l56 {A : Type*} [CommGroup A] (B : Set (Set A)) : ConjugationRefines B :=
  fun a U member => ⟨U,member,fun x hit => by simpa [mul_right_comm] using hit⟩
abbrev AbelianConjugationConditionAutomatic := @p265_l56 -- 264:44-265:56

end Wilansky.TopologyForAnalysis.Chapter12
