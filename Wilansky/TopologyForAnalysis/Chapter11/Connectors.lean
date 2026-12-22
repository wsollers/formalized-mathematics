import Wilansky.TopologyForAnalysis.Chapter03.Filters
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X : Type*} {U V : SetRel X X}

abbrev p220_l04 (X : Type*) [PseudoMetricSpace X] : UniformSpace X := inferInstance
abbrev SemimetricUniformStructure := @p220_l04 -- 220:4-6 =PseudoMetricSpace.toUniformSpace

def definition_11_1_1 (neighborhoods : X → Set X) := ∀ x, x ∈ neighborhoods x
abbrev ConnectorAssignment := @definition_11_1_1 -- 220:24-30

def p221_l04 [PseudoMetricSpace X] (radius : ℝ) : SetRel X X :=
  {pair | dist pair.1 pair.2 < radius}
abbrev DistanceStrip := @p221_l04 -- 221:4-5

theorem p221_l06 (family : X → Set X) :
    ConnectorAssignment family ↔ diagonal X ⊆ {pair : X × X | pair.2 ∈ family pair.1} := by
  constructor
  · rintro centered ⟨x,y⟩ (same : x = y)
    subst y
    exact centered x
  · exact fun contains x => contains (show (x,x) ∈ diagonal X from rfl)
abbrev AssignmentContainsDiagonal := @p221_l06 -- 221:6-13

abbrev p221_l13 (U : SetRel X X) (x : X) := ball x U
abbrev ConnectorSection := @p221_l13 -- 221:13-16 =UniformSpace.ball

abbrev p221_l19 (U : SetRel X X) := Prod.swap ⁻¹' U
abbrev ConverseRelation := @p221_l19 -- 221:19-20 =Set.preimage

def p221_l21 (U : SetRel X X) (A : Set X) := ⋃ x ∈ A, ball x U
abbrev Expansion := @p221_l21 -- 221:20-21

-- Mathlib's relation composition follows the path from left to right.
abbrev p221_l22 (U V : SetRel X X) := V ○ U
abbrev ConnectorComposition := @p221_l22 -- 221:21-24 =SetRel.comp

theorem p221_l23 (U V : SetRel X X) (x : X) :
    ball x (ConnectorComposition U V) = Expansion U (ball x V) := by
  ext y
  simp [Expansion,p221_l21,ball,ConnectorComposition,p221_l22,SetRel.comp]
abbrev CompositionSection := @p221_l23 -- 221:22-24

structure definition_11_1_2 (F : Filter (X × X)) : Prop where
  proper : F.NeBot
  reflexive : ∀ U ∈ F, ∀ x, (x,x) ∈ U
  reverse : ∀ U ∈ F, ConverseRelation U ∈ F
  square : ∀ U ∈ F, ∃ V ∈ F, V ○ V ⊆ U
abbrev UniformityLaws := @definition_11_1_2 -- 221:27-35

structure p221_l36 (B : Set (SetRel X X)) : Prop where
  base : Chapter03.IsFilterBase B
  reflexive : ∀ U ∈ B, ∀ x, (x,x) ∈ U
  reverse : ∀ U ∈ B, ∃ V ∈ B, ConverseRelation V ⊆ U
  square : ∀ U ∈ B, ∃ V ∈ B, V ○ V ⊆ U
abbrev UniformBasisLaws := @p221_l36 -- 221:36-43

abbrev p221_l44 (X : Type*) := {u : UniformSpace X // (𝓤[u]).NeBot}
abbrev ProperUniformStructure := p221_l44 -- 221:44

def toSpace {F : Filter (X × X)} (laws : UniformityLaws F) : UniformSpace X :=
  .ofCore (.mk' F laws.reflexive laws.reverse laws.square)

abbrev p222_l12 (u : UniformSpace X) (B : Set (SetRel X X)) :=
  (𝓤[u]).HasBasis (· ∈ B) id
abbrev IsUniformBasis := @p222_l12 -- 222:12-13 =Filter.HasBasis

theorem lemma_11_1_1 {B : Set (SetRel X X)} (laws : UniformBasisLaws B) :
    UniformityLaws (Chapter03.BaseFilter laws.base) ∧
    (Chapter03.BaseFilter laws.base).HasBasis (· ∈ B) id := by
  refine ⟨⟨Chapter03.baseProper laws.base,?_,?_,?_⟩,⟨fun _ => Iff.rfl⟩⟩
  · rintro U ⟨V,member,inside⟩ x
    exact inside (laws.reflexive V member x)
  · rintro U ⟨V,member,inside⟩
    obtain ⟨W,basic,reversed⟩ := laws.reverse V member
    refine ⟨W,basic,?_⟩
    rintro ⟨x,y⟩ hit
    exact inside (reversed (show (y,x) ∈ ConverseRelation W from hit))
  · rintro U ⟨V,member,inside⟩
    obtain ⟨W,basic,small⟩ := laws.square V member
    exact ⟨W,⟨W,basic,Subset.rfl⟩,small.trans inside⟩
abbrev GenerateUniformity := @lemma_11_1_1 -- 221:45-50

theorem lemma_11_1_1_converse [Nonempty X] {u : UniformSpace X}
    {B : Set (SetRel X X)} (basis : IsUniformBasis u B) : UniformBasisLaws B := by
  letI := u
  have member : ∀ U ∈ B, U ∈ 𝓤 X := fun _ basic => basis.mem_of_mem basic
  obtain ⟨U,basic,_⟩ := basis.mem_iff.mp univ_mem
  refine ⟨⟨⟨U,basic⟩,fun V known => nonempty_of_mem (member V known),
    fun V first W second => basis.mem_iff.mp (inter_mem (member V first) (member W second))⟩,
    fun V known _ => refl_mem_uniformity (member V known),?_,?_⟩
  · intro V known
    obtain ⟨W,chosen,small⟩ := basis.mem_iff.mp (symm_le_uniformity (member V known))
    refine ⟨W,chosen,?_⟩
    rintro ⟨x,y⟩ hit
    exact small (show (y,x) ∈ W from hit)
  · intro V known
    obtain ⟨W,chosen,small⟩ := comp_mem_uniformity_sets (member V known)
    obtain ⟨Z,found,inside⟩ := basis.mem_iff.mp chosen
    exact ⟨Z,found,(SetRel.comp_subset_comp inside inside).trans small⟩
abbrev CofinalEntouragesAreBasis := @lemma_11_1_1_converse -- 221:51-222:10

variable [UniformSpace X]

abbrev p222_l16 (U : SetRel X X) := U ∈ 𝓤 X
abbrev UniformConnector := @p222_l16 -- 222:16-19 =uniformity

theorem p222_l14 (member : U ∈ 𝓤 X) : ConnectorAssignment (ConnectorSection U) :=
  fun _ => refl_mem_uniformity member
abbrev EntouragesAreCentered := @p222_l14 -- 222:14-15

theorem p222_l20 (member : U ∈ 𝓤 X) : ∃ V ∈ 𝓤 X, V ○ V ⊆ U :=
  comp_mem_uniformity_sets member
abbrev SquareRefinement := @p222_l20 -- 222:20-27 =comp_mem_uniformity_sets

theorem p222_l58 (G : Set X) :
    IsOpen G ↔ ∀ x ∈ G, ∃ U ∈ 𝓤 X, ball x U ⊆ G := isOpen_iff_ball_subset
abbrev OpenBySections := @p222_l58 -- 222:58-223:13 =isOpen_iff_ball_subset

def p223_l35 (u v : UniformSpace X) := u ≤ v
abbrev UniformlyStronger := @p223_l35 -- 223:35-36
def p223_l42 (u v : UniformSpace X) := u.toTopologicalSpace ≤ v.toTopologicalSpace
abbrev TopologicallyStronger := @p223_l42 -- 223:42-46
def p223_l47 (u v : UniformSpace X) := u.toTopologicalSpace = v.toTopologicalSpace
abbrev EquivalentUniformities := @p223_l47 -- 223:46-47
abbrev p223_l50 (U : SetRel X X) := SetRel.IsSymm U
abbrev SymmetricConnector := @p223_l50 -- 223:50-53 =SetRel.IsSymm

theorem theorem_11_1_1 :
    (𝓤 X).HasBasis (fun U => U ∈ 𝓤 X ∧ SetRel.IsSymm U) id :=
  UniformSpace.hasBasis_symmetric
abbrev SymmetricBasis := @theorem_11_1_1 -- 223:54-224:10 =UniformSpace.hasBasis_symmetric

variable {ι : Type*} {p : ι → Prop} {E : ι → SetRel X X}

theorem theorem_11_1_2 (basis : (𝓤 X).HasBasis p E) (x : X) :
    (𝓝 x).HasBasis p (fun i => ball x (E i)) := nhds_basis_uniformity' basis
abbrev SectionBasis := @theorem_11_1_2 -- 224:11-28 =nhds_basis_uniformity'

theorem theorem_11_1_3 (basis : (𝓤 X).HasBasis p E) (A : Set X) :
    closure A = ⋂ i, ⋂ (_ : p i), Expansion (E i) A :=
  (basis.biInter_biUnion_ball A).symm
abbrev ClosureByExpansions := @theorem_11_1_3 -- 224:32-48 Filter.HasBasis.biInter_biUnion_ball

theorem theorem_11_1_4 : RegularSpace X ∧ (T0Space X ↔ T3Space X) ∧
    (T0Space X ↔ (𝓤 X).ker = diagonal X) :=
  ⟨inferInstance,RegularSpace.t3Space_iff_t0Space.symm,t0Space_iff_ker_uniformity⟩
abbrev RegularityAndSeparation := @theorem_11_1_4 -- 225:14-31 t0Space_iff_ker_uniformity

abbrev p225_l32 (X : Type*) [UniformSpace X] := T0Space X
abbrev SeparatedUniformSpace := p225_l32 -- 225:32-34 =T0Space

theorem p225_l35 [T0Space X] : T2Space X := inferInstance
abbrev SeparatedIsHausdorff := @p225_l35 -- 225:35 =T2Space

def p225_l43 (U : SetRel X X) := U ∈ 𝓤 X ∧ IsClosed U
abbrev ClosedConnector := @p225_l43 -- 225:43-45

theorem theorem_11_1_5 (basis : (𝓤 X).HasBasis p E) (U : SetRel X X) :
    closure U = ⋂ i, ⋂ (_ : p i), E i ○ (U ○ E i) := by
  rw [closure_eq_inter_uniformity]
  apply Subset.antisymm
  · exact subset_iInter₂ fun i basic => iInter₂_subset _ (basis.mem_of_mem basic)
  · apply subset_iInter₂
    intro V member
    obtain ⟨i,basic,small⟩ := basis.mem_iff.mp member
    exact (iInter₂_subset i basic).trans
      (SetRel.comp_subset_comp small (SetRel.comp_subset_comp Subset.rfl small))
abbrev ProductClosureBySandwiches := @theorem_11_1_5 -- 225:46-226:19 closure_eq_inter_uniformity

theorem theorem_11_1_6 :
    (𝓤 X).HasBasis (fun U => U ∈ 𝓤 X ∧ IsClosed U ∧ SetRel.IsSymm U) id := by
  apply hasBasis_self.mpr
  intro U member
  obtain ⟨V,⟨entourage,closed⟩,small⟩ := uniformity_hasBasis_closed.mem_iff.mp member
  exact ⟨SetRel.symmetrize V, symmetrize_mem_uniformity entourage,
    ⟨closed.inter (closed.preimage continuous_swap), inferInstance⟩,
    SetRel.symmetrize_subset_self.trans small⟩
abbrev ClosedSymmetricBasis := @theorem_11_1_6 -- 226:20-36 uniformity_hasBasis_closed

end Wilansky.TopologyForAnalysis.Chapter11
