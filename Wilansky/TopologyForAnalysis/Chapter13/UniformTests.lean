import Wilansky.TopologyForAnalysis.Chapter13.JointObstructions
import Wilansky.TopologyForAnalysis.Chapter11.Expansions
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.Uniformizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology Filter TopologicalSpace UniformSpace
open scoped Uniformity SetRel
variable {X Y F D : Type*} (read : F → X → Y) (tests : Set (Set X))

def p303_l42 (S : Set X) (V : SetRel Y Y) : SetRel F F :=
  {p | ∀ x ∈ S, (read p.1 x, read p.2 x) ∈ V}
abbrev TestRelation := @p303_l42 -- 303:36-43 | Compare two maps in one relation throughout the test.
theorem p303_l48 (S : Set X) {V : SetRel Y Y} (refl : ∀ y, (y,y) ∈ V) (f : F) :
    (f,f) ∈ TestRelation read S V := fun x _ => refl _
abbrev ReflexiveTestRelation := @p303_l48 -- 303:48-49 | Reflexivity passes to simultaneous tests.
theorem p303_l49 (S : Set X) {V : SetRel Y Y} (symmetry : ∀ x y, (x,y) ∈ V → (y,x) ∈ V)
    {f g : F} (near : (f,g) ∈ TestRelation read S V) : (g,f) ∈ TestRelation read S V :=
  fun x member => symmetry _ _ (near x member)
abbrev SymmetricTestRelation := @p303_l49 -- 303:49 | Symmetry passes to simultaneous tests.
theorem p303_l50 {A B S : Set X} {U V W : SetRel Y Y}
    (contains : A ∪ B ⊆ S) (smaller : W ⊆ U ∩ V) :
    TestRelation read S W ⊆ TestRelation read A U ∩ TestRelation read B V :=
  fun _ near => ⟨fun x member => (smaller (near x (contains (.inl member)))).1,
    fun x member => (smaller (near x (contains (.inr member)))).2⟩
abbrev CommonTestRefinement := @p303_l50 -- 303:49-50 | Larger sets and smaller entourages yield common refinements.
theorem p303_l51 (S : Set X) {U V : SetRel Y Y} (square : U ○ U ⊆ V) :
    TestRelation read S U ○ TestRelation read S U ⊆ TestRelation read S V := by
  rintro ⟨f,g⟩ ⟨h,left,right⟩ x member
  exact square ⟨read h x,left x member,right x member⟩
abbrev SquareTestRefinement := @p303_l51 -- 303:51-52 | A small relational square works simultaneously throughout a test.
variable [UniformSpace Y]
def p303_l53 := UniformSpace.comap (UniformOnFun.ofFun tests ∘ read) inferInstance
abbrev TestUniformity := @p303_l53 -- 303:52-54 | Pull back uniform convergence on a family of sets. | UniformSpace.comap
abbrev p303_l54 := (TestUniformity read tests).toTopologicalSpace
abbrev TestTopology := @p303_l54 -- 303:54-56 | Topology of uniform convergence on the selected sets.
theorem p303_l47 (present : tests.Nonempty) (directed : DirectedOn (· ⊆ ·) tests) :
    (𝓤[TestUniformity read tests]).HasBasis
      (fun p : Set X × SetRel Y Y => p.1 ∈ tests ∧ p.2 ∈ 𝓤 Y)
      (fun p => TestRelation read p.1 p.2) :=
  (UniformOnFun.hasBasis_uniformity X Y tests present directed).comap
    (Prod.map (UniformOnFun.ofFun tests ∘ read) (UniformOnFun.ofFun tests ∘ read))
abbrev TestUniformityBasis := @p303_l47 -- 303:43-48 | A nonempty upward-directed system gives a single-test entourage basis. | UniformOnFun.hasBasis_uniformity

variable {read tests}
theorem p304_l07 (present : tests.Nonempty) (directed : DirectedOn (· ⊆ ·) tests)
    {f : F} {N : Set F} (near : N ∈ @nhds _ (TestTopology read tests) f) :
    ∃ S ∈ tests, ∃ V ∈ 𝓤 Y, {g | (f,g) ∈ TestRelation read S V} ⊆ N := by
  letI := TestUniformity read tests
  obtain ⟨W,entourage,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  obtain ⟨⟨S,V⟩,⟨member,small⟩,refines⟩ := (p303_l47 read tests present directed).mem_iff.mp entourage
  exact ⟨S,member,V,small,fun _ control => inside (refines control)⟩
abbrev SingleTestNeighborhoodBasis := @p304_l07 -- 304:6-10 | Directed tests allow a neighborhood to be refined to a single support and one entourage. | UniformSpace.mem_nhds_iff

theorem theorem_13_2_1 {family : D → F} {f : F} {l : Filter D} :
    Tendsto family l (@nhds _ (TestTopology read tests) f) ↔
      ∀ S ∈ tests, TendstoUniformlyOn (read ∘ family) (read f) l S := by
  change Tendsto family l (@nhds _ (induced (UniformOnFun.ofFun tests ∘ read) _) f) ↔ _
  rw [nhds_induced,tendsto_comap_iff]
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn
abbrev TestConvergenceCriterion := @theorem_13_2_1 -- 303:57-304:11 | Filter convergence is exactly uniform convergence separately on each test. | UniformOnFun.tendsto_iff_tendstoUniformlyOn

theorem problem_13_2_3 (read : F → X → Y) {larger : Set (Set X)}
    (refinement : ∀ S ∈ tests, ∃ A ∈ larger, S ⊆ A) :
    TestUniformity read larger ≤ TestUniformity read tests := by
  letI := TestUniformity read larger
  have comparison := UniformOnFun.uniformContinuous_ofFun_toFun Y tests larger (by
    intro S member
    obtain ⟨A,chosen,inside⟩ := refinement S member
    exact ⟨{A},singleton_subset_iff.mpr chosen,finite_singleton _,by simpa using inside⟩)
  have lifted : UniformContinuous (UniformOnFun.ofFun larger ∘ read) := uniformContinuous_comap
  have restricted : UniformContinuous (UniformOnFun.ofFun tests ∘ read) := comparison.comp lifted
  exact uniformContinuous_iff_le_comap.mp restricted
abbrev RefinementComparisonForUniformTests := @problem_13_2_3 -- 306:26-30 | Uniform control on larger tests implies control on their refinements. | UniformOnFun.uniformContinuous_ofFun_toFun
theorem problem_13_2_4 (read : F → X → Y) {cofinal : Set (Set X)}
    (basis : Chapter08.Cobase tests cofinal) :
    TestUniformity read cofinal = TestUniformity read tests :=
  le_antisymm (problem_13_2_3 _ basis.2)
    (problem_13_2_3 _ fun S member => ⟨S,basis.1 member,Subset.rfl⟩)
abbrev CofinalTestsGiveSameUniformity := @problem_13_2_4 -- 306:31-32 | A cofinal subcollection induces precisely the same uniformity.

lemma testEval {x : X} (member : x ∈ ⋃₀ tests) :
    Continuous[TestTopology read tests,_] (fun f => read f x) := by
  letI := TestTopology read tests
  have lifted : Continuous (UniformOnFun.ofFun tests ∘ read) := continuous_induced_dom
  exact (UniformOnFun.uniformContinuous_eval_of_mem_sUnion Y tests member).continuous.comp lifted

theorem problem_13_2_5 [T2Space Y] (faithful : Function.Injective read) (cover : ⋃₀ tests = univ) :
    @T2Space F (TestTopology read tests) := by
  letI := TestTopology read tests
  exact T2Space.of_injective_continuous faithful
    (continuous_pi fun x => testEval (read := read) (tests := tests) (x := x) (by rw [cover]; trivial))
abbrev CoveringTestsSeparateMaps := @problem_13_2_5 -- 306:33-36 | A covering system preserves separation.

theorem problem_13_2_101_a (K : Set X) (V : SetRel Y Y) (f g : X → Y)
    (accepted : g ∈ Window id K (Chapter11.Expansion V (f '' K))) {x : X} (member : x ∈ K) :
    ∃ y ∈ K, (f y,g x) ∈ V := by
  obtain ⟨_,⟨y,hy,rfl⟩,near⟩ := Chapter11.expanded.mp (accepted member)
  exact ⟨y,hy,near⟩
abbrev RangeWindowOnlyMatchesSomeArgument := @problem_13_2_101_a -- 306:41-44 | An expanded image test matches a possibly different argument.
theorem problem_13_2_101_b :
    let diagonal := {p : ℕ × ℕ | p.1 = p.2}
    let K := ({0,1} : Set ℕ)
    IsCompact K ∧ diagonal ∈ 𝓤 ℕ ∧
    (fun _ : ℕ => 0) ∈ Window id K (Chapter11.Expansion diagonal (id '' K)) ∧
    (id,fun _ : ℕ => 0) ∉ TestRelation id K diagonal := by
  refine ⟨(finite_singleton _).insert _ |>.isCompact,?_,
    fun _ _ => Chapter11.expanded.mpr ⟨0,mem_image_of_mem id (by simp),rfl⟩,
    fun near => Nat.one_ne_zero (near 1 (by simp))⟩
  refine mem_of_superset (Metric.dist_mem_uniformity (α := ℕ) zero_lt_one) ?_
  rintro ⟨m,n⟩ h
  change dist m n < 1 at h
  rw [Nat.dist_eq,abs_lt] at h
  change m = n
  have upper : m < n + 1 := by exact_mod_cast (sub_lt_iff_lt_add'.mp h.2)
  have lower : n < m + 1 := by
    have : (n : ℝ) < m + 1 := by linarith [h.1]
    exact_mod_cast this
  omega
abbrev RangeWindowMissesPointwiseControl := problem_13_2_101_b -- 306:44-45 | A constant passes the expanded two-point range test but fails diagonal control.

theorem problem_13_2_102
    (uniform : ∀ f S, S ∈ tests → ∀ G ∈ 𝓝ˢ (read f '' S), Chapter11.UniformNeighborhood (read f '' S) G) :
    TestTopology read tests ≤ SetOpen read tests := by
  letI := TestTopology read tests
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨S,member,G,opened,rfl⟩
  change IsOpen G at opened
  change IsOpen (Window read S G)
  apply isOpen_iff_mem_nhds.mpr
  intro f maps
  change MapsTo (read f) S G at maps
  obtain ⟨V,entourage,inside⟩ := uniform f S member G
    (opened.mem_nhdsSet.mpr maps.image_subset)
  have limit := (theorem_13_2_1 (read := read) (tests := tests) (family := id)
    (l := 𝓝 f) (f := f)).mp tendsto_id
  filter_upwards [limit S member V entourage] with g near x hx
  exact inside (Chapter11.expanded.mpr ⟨read f x,mem_image_of_mem _ hx,near x hx⟩)
abbrev UniformImageNeighborhoodsDominateWindows := @problem_13_2_102 -- 306:46-53 | Uniform neighborhoods of tested images make every open window open for uniform convergence.

variable [TopologicalSpace X]
theorem problem_13_2_1 (members : ∀ f S, S ∈ tests → ContinuousOn (read f) S)
    {S : Set X} (member : S ∈ tests) : Joint read (TestTopology read tests) S := by
  apply p299_l44.mpr
  intro family l f limit points x approach
  have uniform := theorem_13_2_1.mp limit S member
  have continuous := continuousOn_iff_continuous_restrict.mp (members f S member)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp uniform |>.tendsto_comp
    (continuous.continuousAt) approach
abbrev JointWithOnlyRestrictedContinuity := @problem_13_2_1 -- 306:20-23 | Continuity on the tests themselves suffices for joint evaluation.
theorem theorem_13_2_2 (members : ∀ f, Continuous (read f))
    {S : Set X} (member : S ∈ tests) : Joint read (TestTopology read tests) S :=
  problem_13_2_1 (fun f _ _ => (members f).continuousOn) member
abbrev UniformTestsGiveJointEvaluation := @theorem_13_2_2 -- 304:14-34 | Uniform convergence on a test makes evaluation jointly continuous there.
theorem problem_13_2_6 [T2Space Y] (faithful : Function.Injective read)
    (members : ∀ f, Continuous (read f)) (dense : Dense (⋃₀ tests)) :
    @T2Space F (TestTopology read tests) := by
  letI := TestTopology read tests
  apply T2Space.of_injective_continuous (f := fun f (x : ↥(⋃₀ tests)) => read f x)
  · intro f g equal
    apply faithful
    exact Continuous.ext_on dense (members f) (members g) fun x hx => congrFun equal ⟨x,hx⟩
  · exact continuous_pi fun x => testEval (read := read) (tests := tests) x.property
abbrev DenseTestsSeparateContinuousMaps := @problem_13_2_6 -- 306:37-38 | Dense union suffices for continuous members in a separated range. | Continuous.ext_on
theorem problem_13_2_103 (members : ∀ f, Continuous (read f)) :
    TestTopology read {K | IsCompact K} ≤ CompactTests read :=
  problem_13_2_102 fun f _ compact _ near =>
    Chapter11.problem_11_1_105 (IsCompact.image compact (members f)) near
abbrev CompactImagesGiveUniformNeighborhoods := @problem_13_2_103 -- 306:54-55 | Compact images give the window comparison directly by the uniform neighborhood criterion.
theorem theorem_13_2_3 (members : ∀ f, Continuous (read f)) :
    TestTopology read {K | IsCompact K} = CompactTests read := by
  let bundle (f : F) : C(X,Y) := ⟨read f,members f⟩
  have inducing := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
    (α := X) (β := Y)).isEmbedding.isInducing
  exact ((compactInduced bundle).trans
    ((congrArg (induced bundle) inducing.eq_induced).trans induced_compose)).symm
abbrev UniformOnCompactEqualsCompactOpen := @theorem_13_2_3 -- 304:35-70 | On continuous families uniform convergence on compacta equals compact-open. | ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
theorem problem_13_2_7 [CompactSpace X] (members : ∀ f, Continuous (read f)) :
    TestTopology read {univ} = CompactTests read := by
  have same := problem_13_2_4 read (tests := {K | IsCompact K}) (cofinal := {univ})
    ⟨singleton_subset_iff.mpr isCompact_univ,fun _ _ => ⟨univ,rfl,subset_univ _⟩⟩
  rw [TestTopology,p303_l54,same]
  exact theorem_13_2_3 members
abbrev CompactDomainGivesUniformConvergence := @problem_13_2_7 -- 306:39-40 | On compact domains the whole space is already cofinal.

theorem problem_13_2_201 [CompactlyCoherentSpace X] [CompleteSpace Y] :
    CompleteSpace C(X,Y) := inferInstance
abbrev CompactConvergenceCompleteOnKSpaces := @problem_13_2_201 -- 308:16-18 | Complete targets yield complete continuous-map spaces on compactly coherent domains. | =ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace

section
variable {Z : Type*} [TopologicalSpace Z] [CompletelyRegularSpace Z]
theorem problem_13_2_112 {maps : F → X → Z} (members : ∀ f, Continuous (maps f)) :
    @CompletelyRegularSpace F (CompactTests maps) := by
  obtain ⟨structureZ,same⟩ := CompletelyRegularSpace.exists_uniformSpace (X := Z)
  cases same
  letI := structureZ
  rw [← theorem_13_2_3 members]
  letI := TestUniformity maps {K | IsCompact K}
  infer_instance
abbrev CompletelyRegularCompactOpen := @problem_13_2_112 -- 307:73-308:6 | Uniformizing the target gives complete regularity of compact-open without separation. | CompletelyRegularSpace.exists_uniformSpace
end

end Wilansky.TopologyForAnalysis.Chapter13
