import Wilansky.TopologyForAnalysis.Chapter13.UniformExamples
import Wilansky.TopologyForAnalysis.Chapter04.RegularOpens
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter Chapter08
open scoped Uniformity
variable {X : Type*} [TopologicalSpace X]

def CompactCobase (X : Type*) [TopologicalSpace X] :=
  ∃ family : Set (Set X), family.Countable ∧ Cobase {K | IsCompact K} family

theorem p305_l41 (hemi : CompactCobase X) : IsCountablyGenerated (𝓤 C(X,ℝ)) := by
  obtain ⟨family,countable,compact,cofinal⟩ := hemi
  letI := countable.to_subtype
  obtain ⟨V,basis⟩ := (𝓤 ℝ).exists_antitone_basis
  let test (p : family × ℕ) := TestRelation (fun f : C(X,ℝ) => ⇑f) p.1.val (V p.2)
  have generates : (𝓤 C(X,ℝ)).HasBasis (fun _ : family × ℕ => True) test := by
    constructor
    intro E
    rw [ContinuousMap.mem_compactConvergence_entourage_iff]
    constructor
    · rintro ⟨K,U,hK,hU,small⟩
      obtain ⟨L,member,inside⟩ := cofinal K hK
      obtain ⟨n,refines⟩ := basis.mem_iff.mp hU
      exact ⟨(⟨L,member⟩,n),trivial,fun pair near =>
        small (fun x point => refines (near x (inside point)))⟩
    · rintro ⟨⟨L,n⟩,_,small⟩
      exact ⟨L.val,V n,compact L.property,basis.mem n,small⟩
  exact generates.isCountablyGenerated
abbrev CompactCobaseGivesCountableUniformity := @p305_l41 -- 305:37-45 | Pair cofinal compact supports with a countable real entourage base. | ContinuousMap.mem_compactConvergence_entourage_iff
-- The cobase is for all compact sets because of Errata Wilansky-084.
theorem lemma_13_2_1_corrected (hemi : CompactCobase X) : MetrizableSpace C(X,ℝ) := by
  letI := p305_l41 hemi
  infer_instance
abbrev CountablyCofinalCompactTestsMetrize := @lemma_13_2_1_corrected -- 305:33-45 | Countable cofinality among all compact sets gives metrizability. | UniformSpace.metrizableSpace
theorem theorem_13_2_4 [T35Space X] : MetrizableSpace C(X,ℝ) ↔ Hemicompact X := by
  refine ⟨fun metric => lemma_13_1_3,fun hemi => ?_⟩
  obtain ⟨family,countable,compact,cofinal⟩ := hemi
  exact lemma_13_2_1_corrected ⟨family,countable,fun _ member => (compact member).2,
    fun K hK => cofinal K ⟨IsCompact.isClosed hK,hK⟩⟩
abbrev TychonoffCompactOpenMetrization := @theorem_13_2_4 -- 305:50-306:4 | For Tychonoff spaces real compact-open metrizability characterizes hemicompactness.

def initialSegments : TopologicalSpace ℕ where
  IsOpen S := ∀ n ∈ S, ∀ m ≤ n, m ∈ S
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ first second := fun n h m less =>
    ⟨first n h.1 m less,second n h.2 m less⟩
  isOpen_sUnion _ members := by
    rintro n ⟨A,member,point⟩ m less
    exact ⟨A,member,members A member n point m less⟩

theorem initialSegmentModel (Z : Type*) [TopologicalSpace Z] :
    letI := initialSegments
    FirstCountableTopology ℕ ∧ Hemicompact (Z × ℕ) ∧
      Nonempty (C(Z,ℝ) ≃ₜ C(Z × ℕ,ℝ)) := by
  letI := initialSegments
  refine ⟨⟨fun n => ?_⟩,?_,?_⟩
  · have least : 𝓝 n = Filter.principal (Iic n) := by
      apply Filter.ext
      intro S
      rw [mem_principal]
      constructor
      · intro near
        obtain ⟨U,inside,opened,hit⟩ := mem_nhds_iff.mp near
        exact fun m h => inside (opened n hit m h)
      · intro inside
        have opened : IsOpen (Iic n) := fun _ smaller _ less => less.trans smaller
        exact mem_of_superset (opened.mem_nhds (mem_Iic.mpr le_rfl)) inside
    rw [least]
    infer_instance
  · refine ⟨{∅},countable_singleton _,singleton_subset_iff.mpr ⟨isClosed_empty,isCompact_empty⟩,
      fun K conditions => ⟨∅,rfl,?_⟩⟩
    rintro ⟨q,n⟩ member
    have opens (m : ℕ) : IsOpen (Iic m) := fun _ smaller _ less => less.trans smaller
    obtain ⟨indices,covered⟩ := (conditions.2.image continuous_snd).elim_finite_subcover
      Iic opens (fun m _ => mem_iUnion.mpr ⟨m,mem_Iic.mpr le_rfl⟩)
    let large := indices.sup id + n + 1
    have hit : (q,large) ∈ K := by
      by_contra missing
      have opened : IsOpen {m : ℕ | (q,m) ∉ K} :=
        conditions.1.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
      exact opened large missing n (by unfold large; omega) member
    obtain ⟨m,chosen,bound⟩ := mem_iUnion₂.mp (covered (mem_image_of_mem Prod.snd hit))
    have lower : m ≤ indices.sup id := Finset.le_sup (f := id) chosen
    change large ≤ m at bound
    unfold large at bound
    omega
  · let projection : C(Z × ℕ,Z) := ⟨Prod.fst,continuous_fst⟩
    let sectionMap : C(Z,Z × ℕ) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
    let lift := fun f : C(Z,ℝ) => f.comp projection
    have embeds : IsEmbedding lift := by
      have left : Function.LeftInverse (fun f : C(Z × ℕ,ℝ) => f.comp sectionMap) lift :=
        fun f => by ext; rfl
      exact left.isEmbedding (ContinuousMap.continuous_precomp sectionMap)
        (ContinuousMap.continuous_precomp projection)
    refine ⟨embeds.toHomeomorphOfSurjective ?_⟩
    intro f
    refine ⟨f.comp sectionMap,?_⟩
    apply ContinuousMap.ext
    rintro ⟨z,n⟩
    have below : (0 : ℕ) ⤳ n :=
      specializes_iff_forall_open.mpr fun _ opened hit => opened n hit 0 (Nat.zero_le n)
    exact (below.map (f.continuous.comp (continuous_const.prodMk continuous_id :
      Continuous (fun m : ℕ => (z,m))))).eq

theorem lemma_13_2_1_counterexample :
    letI := initialSegments
    Hemicompact (Chapter05.RationalCopy × ℕ) ∧
      ¬ MetrizableSpace C(Chapter05.RationalCopy × ℕ,ℝ) := by
  letI := initialSegments
  obtain ⟨_,hemi,⟨maps⟩⟩ := initialSegmentModel Chapter05.RationalCopy
  exact ⟨hemi,fun metric =>
    problem_8_1_112_c.2 (theorem_13_2_4.mp maps.isEmbedding.metrizableSpace)⟩
abbrev ClosedCompactCobaseAloneFails := lemma_13_2_1_counterexample -- 305:33-36 | The rational line times initial-segment naturals has only the empty closed compact but a nonmetrizable retract of its function space.

theorem problem_13_2_111 (x : X) (constant : ∀ f : C(X,ℝ), ∀ y, f y = f x) :
    let read := fun f : C(X,ℝ) => ⇑f
    let eval := fun f : C(X,ℝ) => f x
    Function.Injective eval ∧
      ContinuousMap.compactOpen = PointTopology read ∧
      TestTopology read {univ} = PointTopology read ∧
      PointTopology read = induced eval inferInstance := by
  let read := fun f : C(X,ℝ) => ⇑f
  let eval := fun f : C(X,ℝ) => f x
  have faithful : Function.Injective eval := by
    intro f g equal
    ext y
    exact (constant f y).trans (equal.trans (constant g y).symm)
  have point : PointTopology read ≤ induced eval inferInstance := by
    letI := PointTopology read
    have coordinates : Continuous read := continuous_induced_dom
    exact ((continuous_apply x).comp coordinates).le_induced
  have compact : CompactTests read ≤ PointTopology read := p299_l33 read
  have uniform : TestTopology read {univ} ≤ CompactTests read := by
    rw [← theorem_13_2_3 (read := read) (fun f => f.continuous)]
    exact UniformSpace.toTopologicalSpace_mono (problem_13_2_3 _
      (fun _ _ => ⟨univ,rfl,subset_univ _⟩))
  have reverse : induced eval inferInstance ≤ TestTopology read {univ} := by
    apply continuous_id_iff_le.mp
    apply (@continuous_iff_continuousAt C(X,ℝ) C(X,ℝ) (induced eval inferInstance)
      (TestTopology read {univ}) id).mpr
    intro f
    apply (wholeLimit (read := read) (family := id) (f := f)).mpr
    intro V entourage
    letI : TopologicalSpace C(X,ℝ) := induced eval inferInstance
    have regular : Continuous eval := continuous_induced_dom
    filter_upwards [(regular.tendsto f).eventually_mem
      (UniformSpace.ball_mem_nhds (eval f) entourage)] with g close y
    change (f y,g y) ∈ V
    rw [constant f y,constant g y]
    exact close
  exact ⟨faithful,le_antisymm compact (point.trans (reverse.trans uniform)),
    le_antisymm (uniform.trans compact) (point.trans reverse),
    le_antisymm point (reverse.trans (uniform.trans compact))⟩
abbrev ConstantsHaveOneEvaluationTopology := @problem_13_2_111 -- 307:65-71 | On constant continuous functions pointwise, compact-open and uniform convergence are all induced by one real evaluation.
theorem problem_13_2_111_distance (x : X) (constant : ∀ f : C(X,ℝ), ∀ y, f y = f x) :
    ∃ m : MetricSpace C(X,ℝ),
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = ContinuousMap.compactOpen ∧
      ∀ f g, @dist _ m.toPseudoMetricSpace.toDist f g = |f x - g x| := by
  obtain ⟨faithful,compact,_,same⟩ := problem_13_2_111 x constant
  exact ⟨MetricSpace.induced _ faithful inferInstance,(compact.trans same).symm,
    fun _ _ => Real.dist_eq _ _⟩
abbrev ConstantsEvaluationDistance := @problem_13_2_111_distance -- 307:68-71 | The absolute difference at an arbitrary argument supplies a compatible metric. | MetricSpace.induced

theorem p305_l46 (Z : Type*) [Uncountable Z] (x : Z) :
    letI := Chapter02.CocountableTopology Z
    MetrizableSpace C(Z,ℝ) ∧ ¬ Hemicompact Z := by
  letI := Chapter02.CocountableTopology Z
  have constant (f : C(Z,ℝ)) (y : Z) : f y = f x := by
    by_contra different
    obtain ⟨U,V,openU,openV,first,second,apart⟩ := t2_separation different
    obtain ⟨z,left,right⟩ := Chapter04.cocountableMeet
      (openU.preimage f.continuous) (openV.preimage f.continuous) ⟨y,first⟩ ⟨x,second⟩
    exact disjoint_left.mp apart left right
  obtain ⟨faithful,compact,_,point⟩ := problem_13_2_111 x constant
  have embeds : IsEmbedding (fun f : C(Z,ℝ) => f x) := ⟨⟨compact.trans point⟩,faithful⟩
  refine ⟨embeds.metrizableSpace,?_⟩
  rintro ⟨family,countable,valid,dominates⟩
  have small := countable.sUnion fun K member =>
    (Chapter05.problem_5_4_106_f Z K (valid member).2).countable
  apply not_countable_univ (α := Z)
  apply small.mono
  intro y _
  obtain ⟨K,member,contains⟩ := dominates {y}
    ⟨Chapter05.problem_5_4_106_g Z _ isCompact_singleton,isCompact_singleton⟩
  exact mem_sUnion.mpr ⟨K,member,contains rfl⟩
abbrev MetrizableRealMapsNeedNotImplyHemicompact := @p305_l46 -- 305:46-49 | An uncountable cocountable space admits only constant continuous real maps and has no countable closed compact cobase.

end Wilansky.TopologyForAnalysis.Chapter13
