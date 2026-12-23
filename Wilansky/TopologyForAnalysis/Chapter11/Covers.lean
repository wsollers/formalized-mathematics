import Wilansky.TopologyForAnalysis.Chapter11.Expansions
import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X Y Z : Type*}

theorem theorem_11_2_1_a (u v : UniformSpace X) :
    UniformlyStronger u v ↔ UniformContinuous[u,v] id := le_iff_uniformContinuous_id
abbrev IdentityUniformComparison := @theorem_11_2_1_a -- 230:3-6 =le_iff_uniformContinuous_id
theorem theorem_11_2_1_b (u v : UniformSpace X) :
    TopologicallyStronger u v ↔ Continuous[u.toTopologicalSpace,v.toTopologicalSpace] id :=
  Chapter04.theorem_4_2_5 _ _
abbrev IdentityTopologicalComparison := @theorem_11_2_1_b -- 230:6-7

theorem problem_11_2_1 [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    UniformContinuous f ↔ ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < ε := Metric.uniformContinuous_iff
abbrev UniformDistanceCriterion := @problem_11_2_1 -- 231:40-41 =Metric.uniformContinuous_iff
theorem example_11_2_1 [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (uniform : UniformContinuous f) (ε : ℝ) (positive : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < ε :=
  (problem_11_2_1 f).mp uniform ε positive
abbrev EntourageGivesUniformDelta := @example_11_2_1 -- 229:32-51

theorem problem_11_2_7 (u v : UniformSpace X) [compact : @CompactSpace X u.toTopologicalSpace]
    (stronger : TopologicallyStronger u v) : u ≤ v :=
  (theorem_11_2_1_a u v).mpr (@CompactSpace.uniformContinuous_of_continuous X X u v compact id
    ((theorem_11_2_1_b u v).mp stronger))
abbrev CompactTopologyComparison := @problem_11_2_7 -- 232:15-18 CompactSpace.uniformContinuous_of_continuous
theorem corollary_11_2_2 {u v : UniformSpace X} [compact : @CompactSpace X u.toTopologicalSpace]
    (same : EquivalentUniformities u v) : u = v := by
  have equal : u.toTopologicalSpace = v.toTopologicalSpace := same
  letI : @CompactSpace X v.toTopologicalSpace := equal ▸ compact
  exact le_antisymm (problem_11_2_7 u v equal.le) (problem_11_2_7 v u equal.ge)
abbrev UniqueCompatibleCompactUniformity := @corollary_11_2_2 -- 231:31-38
theorem problem_11_2_8 (d e : PseudoMetricSpace X)
    [@CompactSpace X d.toUniformSpace.toTopologicalSpace]
    (same : d.toUniformSpace.toTopologicalSpace = e.toUniformSpace.toTopologicalSpace) :
    d.toUniformSpace = e.toUniformSpace :=
  corollary_11_2_2 (u := d.toUniformSpace) (v := e.toUniformSpace) same
abbrev CompactEquivalentSemimetrics := @problem_11_2_8 -- 232:19-20
theorem problem_11_2_108 :
    ∃ u v : UniformSpace ℕ, TopologicallyStronger u v ∧ ¬ u ≤ v := by
  obtain ⟨u,discrete,different⟩ := problem_11_1_15
  exact ⟨u,⊥,discrete.le,fun smaller => different (bot_unique smaller)⟩
abbrev NoncompactComparisonFails := problem_11_2_108 -- 232:43-45
theorem p230_l18 :
    ∃ u v : UniformSpace ℕ, EquivalentUniformities u v ∧ UniformContinuous[u,u] id ∧
      ¬ UniformContinuous[u,v] id := by
  obtain ⟨u,discrete,different⟩ := problem_11_1_15
  exact ⟨u,⊥,discrete,uniformContinuous_id,fun uniform =>
    different (bot_unique (le_iff_uniformContinuous_id.mpr uniform))⟩
abbrev UniformContinuityNotTopological := p230_l18 -- 230:18-27

theorem problem_11_2_202_forward {u v : UniformSpace X} (finer : u ≤ v) (A : Set X) :
    closure[u.toTopologicalSpace] A ⊆ closure[v.toTopologicalSpace] A := by
  have uniform := (theorem_11_2_1_a u v).mp finer
  have continuous := @UniformContinuous.continuous X X u v id uniform
  exact closure.mono ((theorem_11_2_1_b u v).mpr continuous)
abbrev UniformRefinementShrinksClosures := @problem_11_2_202_forward -- 232:62

theorem problem_11_2_202 :
    ∃ u v : UniformSpace ℕ, (∀ A, closure[u.toTopologicalSpace] A ⊆ closure[v.toTopologicalSpace] A)
      ∧ ¬ u ≤ v := by
  obtain ⟨u,v,smaller,notFiner⟩ := problem_11_2_108
  exact ⟨u,v,fun A => closure.mono smaller,notFiner⟩
abbrev ClosureComparisonMissesUniformOrder := problem_11_2_202 -- 232:62

section
variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z] {f : X → Y}

theorem problem_11_2_5 (f : X → Y) :
    UniformContinuous f ↔ ∀ V ∈ 𝓤 Y, Prod.map f f ⁻¹' V ∈ 𝓤 X := Iff.rfl
abbrev PairPreimageCriterion := @problem_11_2_5 -- 232:9-13

theorem p229_l27 (f : X → Y) :
    UniformContinuous f ↔ ∀ V ∈ 𝓤 Y, ∃ U ∈ 𝓤 X, ∀ x, f '' ball x U ⊆ ball (f x) V := by
  rw [problem_11_2_5]
  constructor
  · intro uniform V member
    refine ⟨_,uniform V member,?_⟩
    rintro x _ ⟨y,close,rfl⟩
    exact close
  · intro image V member
    obtain ⟨U,known,small⟩ := image V member
    exact mem_of_superset known fun ⦃pair⦄ close => small pair.1 ⟨pair.2,close,rfl⟩
abbrev UniformContinuityBySections := @p229_l27 -- 229:27-31

abbrev p230_l28 (f : X → Y) := IsUniformEmbedding f
abbrev UniformHomeomorphismInto := @p230_l28 -- 230:28-31 =IsUniformEmbedding
abbrev p230_l29 (X Y : Type*) [UniformSpace X] [UniformSpace Y] := X ≃ᵤ Y
abbrev UniformHomeomorphismOnto := p230_l29 -- 230:28-31 =UniformEquiv

def p230_l39 (C : Set (Set X)) := ∃ U ∈ 𝓤 X, ∀ x : X, ∃ A ∈ C, ball x U ⊆ A
abbrev UniformCover := @p230_l39 -- 230:39-41

theorem p230_l42 {C : Set (Set X)} (cover : UniformCover C) :
    ∃ U ∈ 𝓤 X, SetRel.IsSymm U ∧ ∀ x : X, ∃ A ∈ C, ball x U ⊆ A := by
  obtain ⟨V,member,localCover⟩ := cover
  obtain ⟨U,known,symm,small⟩ := symm_of_uniformity member
  refine ⟨U,known,symm,fun x => ?_⟩
  obtain ⟨A,inCover,inside⟩ := localCover x
  exact ⟨A,inCover,(ball_mono small x).trans inside⟩
abbrev UniformCoverSymmetricWitness := @p230_l42 -- 230:41-43 symm_of_uniformity

theorem lemma_11_2_1 (f : X → Y) :
    UniformContinuous f ↔ ∀ V ∈ 𝓤 Y, UniformCover (range fun y => f ⁻¹' ball y V) := by
  constructor
  · intro uniform V member
    exact ⟨_,(problem_11_2_5 f).mp uniform V member,fun x => ⟨_,⟨f x,rfl⟩,Subset.rfl⟩⟩
  · intro covers
    apply (problem_11_2_5 f).mpr
    intro W known
    obtain ⟨V,member,reverse,small⟩ := comp_symm_of_uniformity known
    obtain ⟨U,entourage,cover⟩ := covers V member
    apply mem_of_superset entourage
    rintro ⟨x,z⟩ close
    obtain ⟨_,⟨y,rfl⟩,inside⟩ := cover x
    exact small ⟨y,reverse (inside (refl_mem_uniformity entourage)),inside close⟩
abbrev UniformityByPulledBackCovers := @lemma_11_2_1 -- 230:44-63 comp_symm_of_uniformity

theorem problem_11_2_6 {C D : Set (Set X)} (uniform : UniformCover D)
    (refines : ∀ A ∈ D, ∃ B ∈ C, A ⊆ B) : UniformCover C := by
  obtain ⟨U,known,cover⟩ := uniform
  refine ⟨U,known,fun x => ?_⟩
  obtain ⟨A,member,inside⟩ := cover x
  obtain ⟨B,found,small⟩ := refines A member
  exact ⟨B,found,inside.trans small⟩
abbrev CoarseningUniformCover := @problem_11_2_6 -- 232:14

theorem theorem_11_2_2 [CompactSpace X] {C : Set (Set X)}
    (opened : ∀ A ∈ C, IsOpen A) (cover : univ ⊆ ⋃₀ C) : UniformCover C := by
  obtain ⟨U,member,localCover⟩ := lebesgue_number_lemma_sUnion isCompact_univ opened cover
  exact ⟨U,member,fun x => localCover x trivial⟩
abbrev CompactOpenCoverUniform := @theorem_11_2_2 -- 231:3-15 lebesgue_number_lemma_sUnion

theorem p231_l16 [CompactSpace X] {C : Set (Set X)}
    (cover : ∀ x, ∃ A ∈ C, A ∈ 𝓝 x) : UniformCover C := by
  apply problem_11_2_6 (D := interior '' C)
  · apply theorem_11_2_2
    · rintro _ ⟨A,_,rfl⟩; exact isOpen_interior
    · intro x _
      obtain ⟨A,member,near⟩ := cover x
      exact mem_sUnion.mpr ⟨_,⟨A,member,rfl⟩,mem_interior_iff_mem_nhds.mpr near⟩
  · rintro _ ⟨A,member,rfl⟩; exact ⟨A,member,interior_subset⟩
abbrev CompactInteriorCoverUniform := @p231_l16 -- 231:16-22

theorem corollary_11_2_1 [CompactSpace X] (continuous : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous continuous
abbrev CompactHeineCantor := @corollary_11_2_1 -- 231:23-30 =CompactSpace.uniformContinuous_of_continuous
theorem problem_11_2_2 (uniform : UniformContinuous f) : Continuous f := uniform.continuous
abbrev UniformContinuityGivesTopologicalContinuity := @problem_11_2_2 -- 231:42-45 =UniformContinuous.continuous
theorem problem_11_2_9 {g : Y → Z} (first : UniformContinuous f) (second : UniformContinuous g) :
    UniformContinuous (g ∘ f) := second.comp first
abbrev UniformComposition := @problem_11_2_9 -- 232:21-22 =UniformContinuous.comp
def problem_11_2_110 (f : X → Y) :=
  ∀ U ∈ 𝓤 X, ∃ V ∈ 𝓤 Y, ∀ x, ball (f x) V ⊆ f '' ball x U
abbrev UniformlyOpen := @problem_11_2_110 -- 232:51
theorem problem_11_2_112 {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {F : ι → X → Y} (limit : EntourageUniformNetLimit F f) (uniform : ∀ i, UniformContinuous (F i)) :
    UniformContinuous f := by
  have converges : TendstoUniformly F f atTop := by
    intro V member
    obtain ⟨start,tail⟩ := limit (ConverseRelation V) (symm_le_uniformity member)
    exact (eventually_ge_atTop start).mono fun i later x => tail i later x
  exact converges.uniformContinuous (Eventually.of_forall uniform).frequently
abbrev UniformLimitOfUniformMaps := @problem_11_2_112 -- 232:55-56 TendstoUniformly.uniformContinuous
end

theorem problem_11_2_111 [MetricSpace X] [CompactSpace X] {C : Set (Set X)}
    (opened : ∀ A ∈ C, IsOpen A) (cover : univ ⊆ ⋃₀ C) :
    ∃ r > (0:ℝ), ∀ x : X, ∃ A ∈ C, Metric.ball x r ⊆ A := by
  obtain ⟨U,member,localCover⟩ := theorem_11_2_2 opened cover
  obtain ⟨r,positive,small⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
  refine ⟨r,positive,fun x => ?_⟩
  obtain ⟨A,known,inside⟩ := localCover x
  rw [← p221_l05]
  exact ⟨A,known,(ball_mono small x).trans inside⟩
abbrev CompactMetricCoverRadius := @problem_11_2_111 -- 232:52-54

end Wilansky.TopologyForAnalysis.Chapter11
