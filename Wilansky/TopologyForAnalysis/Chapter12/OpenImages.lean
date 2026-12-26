import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Wilansky.TopologyForAnalysis.Chapter09.AlmostOpen
import Mathlib.Algebra.Group.Graph
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace Filter
open scoped Pointwise
open scoped Uniformity

section CountableCovers
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {f : G →* H}

theorem globalAlmostOpen (atUnit : AlmostOpenAtUnit f) : Chapter04.AlmostOpen f := by
  intro x U near
  let translation := Homeomorph.mulLeft (f x)
  have shifted : (x * ·) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa)
  have large := translation.isOpenMap.image_mem_nhds (atUnit _ shifted)
  rw [translation.image_closure] at large
  have centered : translation 1 = f x := mul_one _
  rw [centered] at large
  refine mem_of_superset large (closure_mono ?_)
  rintro _ ⟨_,⟨a,member,rfl⟩,rfl⟩
  exact ⟨x*a,member,map_mul f x a⟩

private theorem almostByCover [BaireSpace H] (onto : Function.Surjective f)
    (cover : ∀ U ∈ 𝓝 (1 : G), ∃ D : Set G, D.Countable ∧ ∀ x : G, ∃ a ∈ D, a⁻¹*x ∈ U) :
    Chapter04.AlmostOpen f := by
  apply globalAlmostOpen
  apply problem_12_2_112
  intro U near
  obtain ⟨D,countable,covered⟩ := cover U near
  haveI := countable.to_subtype
  let shift (a : D) := Homeomorph.mulLeft (f a.val)
  have all : ⋃ a : D, shift a '' closure (f '' U) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨a,member,hit⟩ := covered x
    exact mem_iUnion.mpr ⟨⟨a,member⟩,_,subset_closure ⟨a⁻¹*x,hit,rfl⟩,
      show f a * f (a⁻¹*x) = f x by simp⟩
  obtain ⟨a,inside⟩ := nonempty_interior_of_iUnion_of_closed
    (fun a => (shift a).isClosedMap _ isClosed_closure) all
  rwa [← (shift a).image_interior,image_nonempty] at inside

theorem problem_12_2_114 [SeparableSpace G] [BaireSpace H] (onto : Function.Surjective f) :
    Chapter04.AlmostOpen f := by
  apply almostByCover onto
  intro U near
  obtain ⟨D,countable,dense⟩ := exists_countable_dense G
  refine ⟨D,countable,fun x => ?_⟩
  have shifted : (fun a : G => a⁻¹*x) ⁻¹' U ∈ 𝓝 x :=
    (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨a,hit,member⟩ := mem_closure_iff_nhds.mp (dense x) _ shifted
  exact ⟨a,member,hit⟩
abbrev SeparableDomainBaireTargetAlmostOpen := @problem_12_2_114 -- 279:42-47
theorem problem_12_2_115 [LindelofSpace G] [BaireSpace H] (onto : Function.Surjective f) :
    Chapter04.AlmostOpen f := by
  apply almostByCover onto
  intro U near
  let V (a : G) := (a⁻¹ * ·) ⁻¹' interior U
  have cover : (univ : Set G) ⊆ ⋃ a, V a := by
    intro x _
    exact mem_iUnion.mpr ⟨x,show x⁻¹*x ∈ interior U by
      simpa using mem_interior_iff_mem_nhds.mpr near⟩
  obtain ⟨D,countable,subcover⟩ := isLindelof_univ.elim_countable_subcover V
    (fun _ => isOpen_interior.preimage (continuous_const.mul continuous_id)) cover
  refine ⟨D,countable,fun x => ?_⟩
  obtain ⟨a,member,hit⟩ := mem_iUnion₂.mp (subcover (mem_univ x))
  exact ⟨a,member,interior_subset hit⟩
abbrev LindelofDomainBaireTargetAlmostOpen := @problem_12_2_115 -- 279:48-49

theorem problem_12_2_121 {s t : TopologicalSpace G} (first : @IsTopologicalGroup G s _)
    (second : @IsTopologicalGroup G t _) (fine : s ≤ t)
    (firstLC : @LocallyCompactSpace G s) (secondLC : @LocallyCompactSpace G t)
    (firstT2 : @T2Space G s) (secondT2 : @T2Space G t)
    (firstSep : @SeparableSpace G s) (_secondSep : @SeparableSpace G t) : s = t := by
  have baire : @BaireSpace G t := by letI := t; infer_instance
  have opened : @IsOpenMap G G s t id :=
    @problem_12_2_117_a G G _ _ t second s first (MonoidHom.id G) firstLC firstSep secondT2
      baire (continuous_id_of_le fine) Function.surjective_id
  exact le_antisymm fine (fun U openU => by simpa using opened U openU)
abbrev ComparableLocallyCompactGroupTopologiesAgree := @problem_12_2_121 -- 280:19-20

theorem problem_12_2_207_a {s t : TopologicalSpace G} (first : @IsTopologicalGroup G s _)
    (second : @IsTopologicalGroup G t _) (same : ∀ S : Set G, @Dense G s S ↔ @Dense G t S) :
    s = t := by
  have finer (a b : TopologicalSpace G) (ga : @IsTopologicalGroup G a _)
      (gb : @IsTopologicalGroup G b _) (agree : ∀ S : Set G, @Dense G a S ↔ @Dense G b S) :
      a ≤ b := by
    apply continuous_id_iff_le.mp
    apply @problem_12_2_113_b G G _ _ b gb a ga (MonoidHom.id G)
    intro S large
    change (@interior G a S).Nonempty
    rw [nonempty_iff_ne_empty]
    intro empty
    rw [interior_eq_empty_iff_dense_compl] at empty
    apply large.ne_empty
    rw [interior_eq_empty_iff_dense_compl]
    exact (agree Sᶜ).mp empty
  exact le_antisymm (finer s t first second same)
    (finer t s second first (fun S => (same S).symm))
abbrev DenseFamiliesDetermineGroupTopology := @problem_12_2_207_a -- 281:39-44
def problem_12_2_207_def (S : Set G) :=
  ∀ K : Subgroup G, IsClosed (K : Set G) → S ⊆ K → K = ⊤
abbrev FundamentalSubset := @problem_12_2_207_def -- 281:45-46
end CountableCovers

variable {G H : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [SeparableSpace G]
theorem problem_12_2_123 [CompleteSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [BaireSpace H] (f : G →* H)
    (regular : Continuous f) (bijective : Function.Bijective f) : IsHomeomorph f := by
  have embedding := Chapter09.problem_9_1_118 bijective.1 regular
    (problem_12_2_114 (f := f) bijective.2)
  exact ⟨regular,(embedding.isInducing.isOpenQuotientMap_of_surjective bijective.2).isOpenMap,
    bijective⟩
abbrev CompleteMetricBaireInverseMapping := @problem_12_2_123 -- 280:33-38

theorem problem_12_3_101 {X Y : Type*} [Group X] [PseudoMetricSpace X]
    [IsTopologicalGroup X] [SeparableSpace X] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [BaireSpace Y]
    (complete : @CompleteSpace X (LeftStructure X)) (f : X →* Y)
    (regular : Continuous f) (onto : Function.Surjective f) : IsOpenMap f := by
  haveI : T2Space (X ⧸ f.ker) :=
    (theorem_12_3_2_subgroup f.ker).mpr (isClosed_singleton.preimage regular)
  haveI : SeparableSpace (X ⧸ f.ker) := (QuotientGroup.isQuotientMap_mk f.ker).separableSpace
  haveI : IsCompletelyMetrizableSpace (X ⧸ f.ker) := by
    letI := LeftStructure (X ⧸ f.ker)
    haveI : CompleteSpace (X ⧸ f.ker) := theorem_12_3_5 f.ker complete
    haveI : IsCountablyGenerated (𝓤 (X ⧸ f.ker)) := by
      change IsCountablyGenerated (comap (fun p : (X ⧸ f.ker) × (X ⧸ f.ker) => p.1⁻¹*p.2) (𝓝 1))
      infer_instance
    infer_instance
  obtain ⟨g,continuousG,injective,agrees⟩ := theorem_12_3_6 (f := f) regular
  have surjective : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨QuotientGroup.mk x,agrees x⟩
  letI := upgradeIsCompletelyMetrizable (X ⧸ f.ker)
  have openG := (problem_12_2_123 g continuousG ⟨injective,surjective⟩).isOpenMap
  have equal : (f : X → Y) = g ∘ QuotientGroup.mk := (funext agrees).symm
  rw [equal]
  exact openG.comp (QuotientGroup.isOpenQuotientMap_mk (N := f.ker)).isOpenMap
abbrev LeftCompleteSeparableQuotientOpenMapping := @problem_12_3_101 -- 285:47-53

theorem problem_12_2_123_comparable {X : Type*} [Group X] {s t : TopologicalSpace X}
    (first : @IsTopologicalGroup X s _) (second : @IsTopologicalGroup X t _) (fine : s ≤ t)
    (complete : @IsCompletelyMetrizableSpace X s) (separable : @SeparableSpace X s)
    (separated : @T2Space X t) (baire : @BaireSpace X t) : s = t := by
  letI := s
  obtain ⟨_,opened,_⟩ := @problem_12_2_123 X X _ (completelyMetrizableMetric X) first separable
    (complete_completelyMetrizableMetric X) _ t second separated baire
    (MonoidHom.id X) (continuous_id_of_le fine) Function.bijective_id
  change @IsOpenMap X X s t id at opened
  exact le_antisymm fine (fun U openU => by simpa using opened U openU)
abbrev ComparableCompleteMetricAndBaireGroupTopologies := @problem_12_2_123_comparable -- 280:37-38
theorem problem_12_2_123_complete {X : Type*} [Group X] {s t : TopologicalSpace X}
    (first : @IsTopologicalGroup X s _) (second : @IsTopologicalGroup X t _) (fine : s ≤ t)
    (complete : @IsCompletelyMetrizableSpace X s) (separable : @SeparableSpace X s)
    (target : @IsCompletelyMetrizableSpace X t) (_targetSep : @SeparableSpace X t) : s = t := by
  have separated : @T2Space X t := by letI := t; letI := upgradeIsCompletelyMetrizable X; infer_instance
  have baire : @BaireSpace X t := by letI := t; letI := upgradeIsCompletelyMetrizable X; infer_instance
  exact problem_12_2_123_comparable first second fine complete separable separated baire
abbrev ComparableSeparableCompleteMetricTopologies := @problem_12_2_123_complete -- 280:37-38

theorem problem_12_2_122 [LocallyCompactSpace G] [Group H] [MetricSpace H]
    [IsTopologicalGroup H] [SeparableSpace H] [LocallyCompactSpace H] (f : G →* H)
    (closed : Chapter06.ClosedGraph f) : Continuous f := by
  let graph : Subgroup (G × H) := {
    carrier := Chapter06.Graph f
    one_mem' := (map_one f).symm
    mul_mem' := fun {p q} hp hq => by
      change p.2 = f p.1 at hp
      change q.2 = f q.1 at hq
      change p.2*q.2 = f (p.1*q.1)
      rw [hp,hq,map_mul]
    inv_mem' := fun {p} hp => by
      change p.2 = f p.1 at hp
      change p.2⁻¹ = f p.1⁻¹
      rw [hp,map_inv] }
  have closedGraph : IsClosed (graph : Set (G × H)) := closed
  haveI : LocallyCompactSpace graph := closedGraph.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let first := (MonoidHom.fst G H).comp graph.subtype
  have regular : Continuous first := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective first := fun x => ⟨⟨(x,f x),rfl⟩,rfl⟩
  have quotient := (problem_12_2_117_a (f := first) regular onto).isQuotientMap regular onto
  apply quotient.continuous_iff.mpr
  have same : f ∘ first = fun p : graph => p.val.2 := funext fun p => Eq.symm p.property
  rw [same]
  exact continuous_snd.comp continuous_subtype_val
abbrev LocallyCompactSeparableClosedGraph := @problem_12_2_122 -- 280:24-32

theorem problem_12_2_123_graph [CompleteSpace G] [Group H] [MetricSpace H]
    [IsTopologicalGroup H] [SeparableSpace H] [CompleteSpace H] (f : G →* H)
    (closed : Chapter06.ClosedGraph f) : Continuous f := by
  let graph : Subgroup (G × H) := {
    carrier := Chapter06.Graph f
    one_mem' := (map_one f).symm
    mul_mem' := fun {p q} hp hq => by
      change p.2 = f p.1 at hp
      change q.2 = f q.1 at hq
      change p.2*q.2 = f (p.1*q.1)
      rw [hp,hq,map_mul]
    inv_mem' := fun {p} hp => by
      change p.2 = f p.1 at hp
      change p.2⁻¹ = f p.1⁻¹
      rw [hp,map_inv] }
  have closedGraph : IsClosed (graph : Set (G × H)) := closed
  haveI : CompleteSpace graph := closedGraph.isComplete.completeSpace_coe
  let first := (MonoidHom.fst G H).comp graph.subtype
  have regular : Continuous first := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective first := fun x => ⟨⟨(x,f x),rfl⟩,rfl⟩
  have injective : Function.Injective first := by
    intro p q same
    exact Subtype.ext (Prod.ext same (p.property.trans ((congrArg f same).trans q.property.symm)))
  have opened := (problem_12_2_123 first regular ⟨injective,onto⟩).isOpenMap
  apply (opened.isQuotientMap regular onto).continuous_iff.mpr
  rw [show f ∘ first = fun p : graph => p.val.2 from funext fun p => Eq.symm p.property]
  exact continuous_snd.comp continuous_subtype_val
abbrev SeparableCompleteMetricGroupClosedGraph := @problem_12_2_123_graph -- 280:37-38

end Wilansky.TopologyForAnalysis.Chapter12
