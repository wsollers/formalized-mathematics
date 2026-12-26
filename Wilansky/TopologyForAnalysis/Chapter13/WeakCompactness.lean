import Wilansky.TopologyForAnalysis.Chapter13.DoubleLimits

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
variable {X Y Z : Type*} [TopologicalSpace X]

section
variable [TopologicalSpace Y] [T2Space Y] {S : Set (X → Y)}
theorem problem_13_4_103 (compact : IsCountablyCompact S) (members : S ⊆ PointwiseMaps X Y)
    {f : X → Y} (target : f ∈ S) {family : ℕ → X → Y} (inside : ∀ n, family n ∈ S)
    {B : Set X} (converges : ∀ x ∈ B, Tendsto (fun n => family n x) atTop (𝓝 (f x))) :
    ∀ x ∈ closure B, Tendsto (fun n => family n x) atTop (𝓝 (f x)) := by
  intro x adherent U near
  by_contra failure
  obtain ⟨indices,increasing,outside⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, family n x ∉ U from not_eventually.mp failure)
  obtain ⟨g,member,cluster⟩ := compact.seq_clusterPt (family ∘ indices)
    (Eventually.of_forall fun n => inside _)
  have agree : EqOn g f B := fun y hy =>
    p315_l25 cluster ((converges y hy).comp increasing.tendsto_atTop)
  have same := agree.closure (members member) (members target) adherent
  have often := (cluster.tendsto_comp ((continuous_apply x).tendsto g)).frequently
    (show ∀ᶠ y in 𝓝 (g x), y ∈ U from same.symm ▸ near)
  obtain ⟨n,hit⟩ := often.exists
  exact outside n hit
abbrev ExtendPointLimitsToArgumentClosure := @problem_13_4_103 -- 318:19-20 | Countable compactness and a Hausdorff target extend pointwise sequence limits to the closure of the tested set.
theorem lemma_13_4_2 (compact : IsCompact S) (members : S ⊆ PointwiseMaps X Y)
    {f : X → Y} (target : f ∈ S) {family : ℕ → X → Y} (inside : ∀ n, family n ∈ S)
    {B : Set X} (converges : ∀ x ∈ B, Tendsto (fun n => family n x) atTop (𝓝 (f x))) :
    ∀ x ∈ closure B, Tendsto (fun n => family n x) atTop (𝓝 (f x)) :=
  problem_13_4_103 compact.isCountablyCompact members target inside converges
abbrev CompactFamilyExtendsPointLimits := @lemma_13_4_2 -- 313:26-38 | A compact continuous family propagates the specified pointwise limit from a set to its closure.
end

def sequentialWitnesses [TopologicalSpace Z] (K : Set Z) :=
  ∀ A ⊆ K, ∀ f ∈ K, f ∈ closure A →
    ∃ u : ℕ → Z, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 f)
lemma witnessesFrechet [TopologicalSpace Z] {K : Set Z} (witness : sequentialWitnesses K) :
    FrechetUrysohnSpace K := by
  constructor
  intro A f adherent
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image] at adherent
  obtain ⟨u,inside,limit⟩ := witness (Subtype.val '' A)
    (by rintro _ ⟨g,_,rfl⟩; exact g.property) f.val f.property adherent
  choose g chosen equal using inside
  exact ⟨g,chosen,tendsto_subtype_rng.mpr (limit.congr (fun n => (equal n).symm))⟩

variable [MetricSpace Y] {S A : Set (X → Y)}
theorem problem_13_4_104 [SeparableSpace X] (compact : IsCountablyCompact S)
    (members : S ⊆ PointwiseMaps X Y) : sequentialWitnesses S := by
  intro A sub f target adherent
  obtain ⟨B,small,dense⟩ := exists_countable_dense X
  letI := small.to_subtype
  let observe := fun g : X → Y => fun x : B => g x
  have regular : Continuous observe := continuous_pi fun _ => continuous_apply _
  obtain ⟨u,inside,limit⟩ := mem_closure_iff_seq_limit.mp
    (mem_closure_image regular.continuousAt adherent)
  choose g chosen equal using inside
  have control : ∀ x ∈ B, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    intro x hit
    exact (tendsto_pi_nhds.mp limit ⟨x,hit⟩).congr
      fun n => (congrFun (equal n) ⟨x,hit⟩).symm
  exact ⟨g,chosen,tendsto_pi_nhds.mpr fun x =>
    problem_13_4_103 compact members target (fun n => sub (chosen n)) control x (dense x)⟩
abbrev SeparableSourceGivesSequentialWitnesses := @problem_13_4_104 -- 318:21-22 | Countably many dense coordinates suffice to choose closure sequences in a countably compact family.

theorem lemma_13_4_3 [CompactSpace X] [PseudoMetrizableSpace X]
    (compact : IsCompact S) (members : S ⊆ PointwiseMaps X Y) :
    FrechetUrysohnSpace S := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact witnessesFrechet (problem_13_4_104 compact.isCountablyCompact members)
abbrev CompactPseudometricSourceFrechetFamilies := @lemma_13_4_3 -- 313:39-57 | Compact pseudometrizable domains are separable, so compact families are Fréchet–Urysohn.

variable [CompactSpace X] [CompactSpace Y]
theorem p316_l09 (members : A ⊆ PointwiseMaps X Y) (countable : A.Countable) :
    @CompactSpace X (weakBy A) ∧ @SecondCountableTopology X (weakBy A) ∧
      @PseudoMetrizableSpace X (weakBy A) := by
  letI := countable.to_subtype
  refine ⟨Chapter05.problem_5_4_4 (weakBy_le members) inferInstance,?_⟩
  letI := weakBy A
  have induce : IsInducing (fun (x : X) (g : A) => g.val x) := IsInducing.induced _
  exact ⟨induce.secondCountableTopology,induce.pseudoMetrizableSpace⟩
abbrev CountableWeakSourceCompactPseudometrizable := @p316_l09 -- 316:6-10 | A countable family induces a coarser compact second-countable pseudometrizable source topology.

lemma compactWitnesses (compact : IsCompact S) (members : S ⊆ PointwiseMaps X Y) :
    sequentialWitnesses S := by
  intro A sub f target adherent
  let inclusion := (Subtype.val : PointwiseMaps X Y → X → Y)
  have inClosure : (⟨f,members target⟩ : PointwiseMaps X Y) ∈ closure (inclusion ⁻¹' A) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have lift : A ⊆ inclusion '' (inclusion ⁻¹' A) :=
      fun g hit => ⟨⟨g,members (sub hit)⟩,hit,rfl⟩
    exact closure_mono lift adherent
  obtain ⟨T,subset,small,support⟩ := theorem_13_4_1 _ _ inClosure
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image] at support
  let B := inclusion '' T
  have inside : B ⊆ A := image_subset_iff.mpr subset
  have second := (p316_l09 ((inside.trans sub).trans members) (small.image inclusion)).2.1
  have regular : closure B ⊆ @PointwiseMaps X Y (weakBy B) _ :=
    fun _ hit => lemma_13_4_4 compact.isCountablyCompact members (inside.trans sub) hit
  letI := weakBy B
  obtain ⟨u,chosen,limit⟩ := problem_13_4_104 isClosed_closure.isCompact.isCountablyCompact
    regular B subset_closure f support support
  exact ⟨u,fun n => inside (chosen n),limit⟩

theorem theorem_13_4_2 (compact : IsCompact S) (members : S ⊆ PointwiseMaps X Y) :
    FrechetUrysohnSpace S := witnessesFrechet (compactWitnesses compact members)
abbrev CompactPointFamiliesAreFrechet := @theorem_13_4_2 -- 315:59-316:16 | Countable support reduces compact continuous families to the separable weak-source argument.

theorem p316_l45 (members : S ⊆ PointwiseMaps X Y) (compact : IsCountablyCompact S) :
    IsClosed S := by
  have regular := problem_13_4_111 members (p315_l55 compact members Subset.rfl)
  apply isClosed_of_closure_subset
  intro f adherent
  obtain ⟨u,inside,limit⟩ := compactWitnesses isClosed_closure.isCompact regular
    S subset_closure f adherent adherent
  obtain ⟨g,member,cluster⟩ := compact.seq_clusterPt u (Eventually.of_forall inside)
  exact uniqueCluster cluster limit ▸ member
abbrev CountablyCompactPointFamilyClosed := @p316_l45 -- 316:42-49 | Sequential witnesses and uniqueness of cluster values make a countably compact family closed in the full product.

lemma sequentialOfWitnesses {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    {K : Set Z} (compact : IsCompact K) (witnesses : sequentialWitnesses K) :
    IsSeqCompact K := by
  intro u inside
  obtain ⟨x,member,cluster⟩ := compact.isCountablyCompact.seq_clusterPt u (Eventually.of_forall inside)
  by_cases repeats : ∃ᶠ n in atTop, u n = x
  · obtain ⟨indices,increasing,equal⟩ := extraction_of_frequently_atTop repeats
    exact ⟨x,member,indices,increasing,tendsto_const_nhds.congr fun n => (equal n).symm⟩
  have adherent : x ∈ closure (range u \ {x}) := by
    apply mem_closure_iff_nhds.mpr
    intro U near
    obtain ⟨n,hit,different⟩ := ((cluster.frequently near).and_eventually
      (not_frequently.mp repeats)).exists
    exact ⟨u n,hit,mem_range_self _,different⟩
  obtain ⟨v,chosen,limit⟩ := witnesses _ (sdiff_subset.trans (range_subset_iff.mpr inside))
    x member adherent
  choose index equal using fun n => (chosen n).1
  have large : Tendsto index atTop atTop := by
    apply tendsto_atTop.mpr
    intro bound
    have outside : x ∉ u '' Iio bound \ {x} := fun h => h.2 rfl
    filter_upwards [limit ((((finite_Iio bound).image u).sdiff).isClosed.isOpen_compl.mem_nhds
      outside)] with n avoids
    exact le_of_not_gt fun small => avoids ⟨⟨index n,small,equal n⟩,(chosen n).2⟩
  obtain ⟨sub,increasing,ordered⟩ := strictMono_subseq_of_tendsto_atTop large
  exact ⟨x,member,_,ordered,(limit.comp increasing.tendsto_atTop).congr
    fun n => (equal (sub n)).symm⟩

theorem theorem_13_4_3_a (members : S ⊆ PointwiseMaps X Y) :
    (IsCompact S ↔ IsCountablyCompact S) ∧ (IsCompact S ↔ IsSeqCompact S) := by
  have reverse := fun compact => (p316_l45 members compact).isCompact
  exact ⟨⟨IsCompact.isCountablyCompact,reverse⟩,
    ⟨fun compact => sequentialOfWitnesses compact (compactWitnesses compact members),
      fun sequential => reverse sequential.isCountablyCompact⟩⟩
abbrev PointwiseEberleinSmulian := @theorem_13_4_3_a -- 316:31-53 | Compactness, countable compactness and sequential compactness coincide for continuous pointwise families.

abbrev p316_l18 [TopologicalSpace Z] (A : Set Z) := IsCompact (closure A)
abbrev CompactRelativeClosure := @p316_l18 -- 316:17-19 | Relative compactness means compactness of the ambient closure.
abbrev p316_l18_countable [TopologicalSpace Z] (A : Set Z) := IsCountablyCompact (closure A)
abbrev CountablyCompactRelativeClosure := @p316_l18_countable -- 316:17-19 | Relative countable compactness tests the ambient closure.
abbrev p316_l18_sequential [TopologicalSpace Z] (A : Set Z) := IsSeqCompact (closure A)
abbrev SequentiallyCompactRelativeClosure := @p316_l18_sequential -- 316:17-19 | Relative sequential compactness tests the ambient closure.
theorem theorem_13_4_3_b (A : Set (X → Y)) :
    (IsCompact (relativeHull A) ↔ IsCountablyCompact (relativeHull A)) ∧
    (IsCompact (relativeHull A) ↔ IsSeqCompact (relativeHull A)) :=
  theorem_13_4_3_a inter_subset_right
abbrev RelativePointwiseEberleinSmulian := @theorem_13_4_3_b -- 316:37-55 | The three relative forms coincide for the closure inside the continuous maps.

end Wilansky.TopologyForAnalysis.Chapter13
