import Wilansky.TopologyForAnalysis.Chapter13.Joint
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter Chapter08
open scoped unitInterval
variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {read : F → X → Y} {t : TopologicalSpace F}

lemma globalJoint : Joint read t univ ↔
    letI := t
    Continuous (fun p : F × X => read p.1 p.2) := by
  letI := t
  constructor
  · intro joint
    exact (show Continuous (JointMap read univ) from joint).comp
      (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ => mem_univ _))
  · intro evaluation
    exact evaluation.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma membersOfJoint (joint : Joint read t univ) (f : F) : Continuous (read f) := by
  letI := t
  exact (globalJoint.mp joint).comp (continuous_const.prodMk continuous_id)

-- Continuity of each member added because of Errata Wilansky-083.
theorem problem_13_1_110_corrected (members : ∀ f, Continuous (read f)) :
    Joint read (generateFrom {A | ∃ f G, IsOpen G ∧ A = Window read (read f ⁻¹' G) G}) univ := by
  letI := generateFrom {A | ∃ f G, IsOpen G ∧ A = Window read (read f ⁻¹' G) G}
  apply globalJoint.mpr
  rw [continuous_iff_continuousAt]
  rintro ⟨f,x⟩
  apply (nhds_basis_opens _).tendsto_right_iff.mpr
  rintro G ⟨member,opened⟩
  have window : IsOpen (Window read (read f ⁻¹' G) G) :=
    isOpen_generateFrom_of_mem ⟨f,G,opened,rfl⟩
  filter_upwards [prod_mem_nhds (window.mem_nhds (x := f) (fun _ h => h))
    ((opened.preimage (members f)).mem_nhds (x := x) member)] with pair near
  exact near.1 near.2
abbrev InverseImageWindowsForContinuousMembers := @problem_13_1_110_corrected -- 302:52-56 | Matching source inverse images to open targets works for continuous members.

def CoverTests (cover : Set (Set X)) := {S | IsClosed S ∧ ∃ A ∈ cover, S ⊆ A}
-- Continuity of each member added because of Errata Wilansky-083.
theorem problem_13_1_111_corrected [RegularSpace X] (members : ∀ f, Continuous (read f))
    (cover : Set (Set X)) (opened : ∀ A ∈ cover, IsOpen A) (covers : ⋃₀ cover = univ) :
    Joint read (SetOpen read (CoverTests cover)) univ := by
  letI := SetOpen read (CoverTests cover)
  apply globalJoint.mpr
  rw [continuous_iff_continuousAt]
  rintro ⟨f,x⟩
  apply (nhds_basis_opens _).tendsto_right_iff.mpr
  rintro G ⟨member,openG⟩
  obtain ⟨A,chosen,point⟩ := show x ∈ ⋃₀ cover by simp [covers]
  obtain ⟨S,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem ((opened A chosen).mem_nhds point)
      ((openG.preimage (members f)).mem_nhds member))
  have window : IsOpen (Window read S G) := openWindow ⟨closed,A,chosen,inside.trans inter_subset_left⟩ openG
  filter_upwards [prod_mem_nhds (window.mem_nhds (x := f) (fun _ h => (inside h).2)) near]
    with pair pairNear
  exact pairNear.1 pairNear.2
abbrev CoverWindowsForContinuousMembers := @problem_13_1_111_corrected -- 302:57-65 | Closed pieces subordinate to an open cover suffice for continuous members on a regular space.

theorem problem_13_1_110_counterexample (t : TopologicalSpace Unit) :
    ¬ Joint (fun _ : Unit => fun x : ℝ => x = 0) t univ := by
  intro joint
  have opened : IsOpen ({0} : Set ℝ) := continuous_Prop.mp (membersOfJoint joint ())
  exact (not_isOpen_singleton (0 : ℝ)) opened
abbrev DiscontinuousSingletonCannotEvaluate := problem_13_1_110_counterexample -- 302:52-56 | A one-map family detecting zero defeats every function topology.
theorem problem_13_1_111_counterexample :
    ¬ Joint (fun _ : Unit => fun x : ℝ => x = 0)
      (SetOpen (fun _ : Unit => fun x : ℝ => x = 0) (CoverTests {univ})) univ :=
  problem_13_1_110_counterexample _
abbrev WholeCoverCannotFixDiscontinuousSection := problem_13_1_111_counterexample -- 302:57-65 | Even the trivial cover of the real line cannot repair a discontinuous section.

lemma separateWithPeak [CompletelyRegularSpace X] {K : Set X} {x : X}
    (closed : IsClosed K) (outside : x ∉ K) :
    ∃ f : C(X,I), f x = 1 ∧ ∀ y ∈ K, f y = 0 := by
  obtain ⟨g,continuous,zero,one⟩ := CompletelyRegularSpace.completely_regular x K closed outside
  refine ⟨⟨fun y => unitInterval.symm (g y), by fun_prop⟩,?_,?_⟩
  · change unitInterval.symm (g x) = 1
    simp [zero]
  · intro y member
    change unitInterval.symm (g y) = 0
    rw [show g y = 1 from one member]
    simp

theorem p301_l24 {U : Set C(X,ℝ)} (near : U ∈ 𝓝 (0 : C(X,ℝ))) :
    ∃ K : Set X, IsCompact K ∧ ∃ r > (0 : ℝ),
      Window (fun f : C(X,ℝ) => ⇑f) K (Metric.ball 0 r) ⊆ U := by
  obtain ⟨⟨K,r⟩,⟨compact,positive⟩,inside⟩ :=
    ((Metric.nhds_basis_ball (x := (0 : ℝ))).nhds_continuousMapConst (X := X)).mem_iff.mp near
  exact ⟨K,compact,r,positive,inside⟩
abbrev ZeroNeighborhoodContainsOneCompactWindow := @p301_l24 -- 301:21-32 | A compact support and one positive radius suffice at the zero real-valued map. | Filter.HasBasis.nhds_continuousMapConst

theorem lemma_13_1_3 [T35Space X] [MetrizableSpace C(X,ℝ)] : Hemicompact X := by
  let origin := ContinuousMap.const X (0 : ℝ)
  obtain ⟨U,basis⟩ := (𝓝 origin).exists_antitone_basis
  have support (n : ℕ) : ∃ K : Set X, IsCompact K ∧
      ∀ g : C(X,ℝ), (∀ x ∈ K, g x = 0) → g ∈ U n := by
    obtain ⟨K,compact,r,positive,inside⟩ := p301_l24 (basis.mem n)
    exact ⟨K,compact,fun g vanishes => inside (show MapsTo g K (Metric.ball 0 r) from
      fun x member => by rw [vanishes x member]; exact Metric.mem_ball_self positive)⟩
  choose K compact small using support
  refine ⟨range K,countable_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(compact n).isClosed,compact n⟩
  · intro A conditions
    obtain ⟨n,inside⟩ := basis.mem_iff.mp (ContinuousMap.eventually_mapsTo
      conditions.2 (isOpen_Iio (a := (1 : ℝ))) (f := origin)
        (fun _ _ => (show (0 : ℝ) < 1 from zero_lt_one)))
    refine ⟨K n,mem_range_self _,fun x member => ?_⟩
    by_contra outside
    obtain ⟨g,peak,zero⟩ := separateWithPeak (compact n).isClosed outside
    let h : C(X,ℝ) := ⟨fun y => (g y : ℝ),by fun_prop⟩
    have bound : (g x : ℝ) < 1 :=
      inside (small n h (fun y hy => by simp [h,zero y hy])) member
    simp [peak] at bound
abbrev MetrizableRealFunctionSpaceForcesHemicompact := @lemma_13_1_3 -- 301:18-41 | Countably many supports at zero are cofinal by separation of points from compacta. | Filter.HasBasis.nhds_continuousMapConst

private lemma coverSupport (cover : Set (Set X)) (U : Set C(X,I))
    (near : U ∈ @nhds _ (SetOpen (fun f : C(X,I) => ⇑f) (CoverTests cover)) 0) :
    ∃ K : Set X, IsClosed K ∧ (∃ sub ⊆ cover, sub.Finite ∧ K ⊆ ⋃₀ sub) ∧
      ∀ g : C(X,I), (∀ x ∈ K, g x = 0) → g ∈ U := by
  letI := SetOpen (fun f : C(X,I) => ⇑f) (CoverTests cover)
  obtain ⟨W,inside,opened,contains⟩ := mem_nhds_iff.mp near
  change GenerateOpen _ W at opened
  clear near
  induction opened generalizing U with
  | basic W basic =>
    obtain ⟨K,⟨closed,A,member,subset⟩,G,_,rfl⟩ := basic
    refine ⟨K,closed,⟨{A},singleton_subset_iff.mpr member,finite_singleton _,by simpa⟩,
      fun g zero => inside ?_⟩
    intro x hx
    change g x ∈ G
    rw [zero x hx]
    exact contains hx
  | univ => exact ⟨∅,isClosed_empty,⟨∅,empty_subset _,finite_empty,empty_subset _⟩,
      fun g _ => inside (mem_univ _)⟩
  | inter A B _ _ left right =>
    obtain ⟨K,closedK,⟨s,hs,fs,ks⟩,smallK⟩ := left (U := A) Subset.rfl contains.1
    obtain ⟨L,closedL,⟨r,hr,fr,lr⟩,smallL⟩ := right (U := B) Subset.rfl contains.2
    refine ⟨K ∪ L,closedK.union closedL,⟨s ∪ r,union_subset hs hr,fs.union fr,?_⟩,
      fun g zero => inside ⟨smallK g (fun x hx => zero x (.inl hx)),
        smallL g (fun x hx => zero x (.inr hx))⟩⟩
    rw [sUnion_union]
    exact union_subset_union ks lr
  | sUnion family _ step =>
    obtain ⟨A,member,point⟩ := contains
    exact step A member U ((subset_sUnion_of_mem member).trans inside) point

theorem problem_13_1_112 [T35Space X] (failure : ¬ LocallyCompactSpace X) :
    ¬ ∃ t : TopologicalSpace C(X,I), IsGreatest {u | Joint (fun f : C(X,I) => ⇑f) u univ} t := by
  classical
  rintro ⟨candidate,joint,least⟩
  apply failure
  suffices WeaklyLocallyCompactSpace X by infer_instance
  constructor
  intro x
  let read := fun f : C(X,I) => ⇑f
  letI := candidate
  have evaluation : Continuous (fun pair : C(X,I) × X => pair.1 pair.2) :=
    (globalJoint (t := candidate) (read := read)).mp joint
  obtain ⟨U,nearU,V,nearV,small⟩ := mem_nhds_prod_iff.mp
    (((isOpen_Iio (a := (1 : I))).preimage evaluation).mem_nhds
      (x := ((0 : C(X,I)),x)) (show (0 : I) < 1 from zero_lt_one))
  refine ⟨closure V,?_,mem_of_superset nearV subset_closure⟩
  apply isCompact_of_finite_subcover
  intro index pieces opened covers
  let cover := insert (closure V)ᶜ (range pieces)
  have openCover : ∀ A ∈ cover, IsOpen A := by
    rintro _ (rfl | ⟨i,rfl⟩)
    exact isClosed_closure.isOpen_compl
    exact opened i
  have full : ⋃₀ cover = univ := by
    unfold cover
    rw [sUnion_insert,sUnion_range]
    exact eq_univ_of_forall fun y => or_iff_not_imp_left.mpr fun hy => covers (not_not.mp hy)
  have comparison : SetOpen read (CoverTests cover) ≤ candidate :=
    least (problem_13_1_111_corrected (read := read) (fun f => f.continuous) cover openCover full)
  obtain ⟨K,closed,⟨sub,included,finite,covered⟩,allowed⟩ :=
    coverSupport cover U ((nhds_mono comparison) nearU)
  have capture : closure V ⊆ K := by
    apply closure_minimal _ closed
    intro y member
    by_contra outside
    obtain ⟨g,peak,zero⟩ := separateWithPeak closed outside
    have bound : g y < 1 :=
      small (show (g,y) ∈ U ×ˢ V from ⟨allowed g zero,member⟩)
    exact (ne_of_lt bound) peak
  let selected := sub ∩ range pieces
  have finiteSelected : selected.Finite := finite.subset inter_subset_left
  choose chooseIndex correct using fun A : selected => A.property.2
  letI := finiteSelected.fintype
  refine ⟨Finset.univ.image chooseIndex,fun y hy => ?_⟩
  obtain ⟨A,member,point⟩ := covered (capture hy)
  have used : A ∈ selected := ⟨member,(included member).resolve_left
    (fun eq => (show y ∈ (closure V)ᶜ by rwa [← eq]) hy)⟩
  let a : selected := ⟨A,used⟩
  exact mem_iUnion₂.mpr ⟨chooseIndex a,Finset.mem_image_of_mem _ (Finset.mem_univ a),
    by rw [correct a]; exact point⟩
abbrev NoCoarsestJointTopologyOffLocalCompactness := @problem_13_1_112 -- 303:7-23 | Testing all subordinate covers forces compact closures of argument neighborhoods for interval-valued maps. | isCompact_of_finite_subcover

lemma evaluationForcesLocal [T1Space X]
    (evaluation : Continuous (fun p : C(X,Prop) × X => p.1 p.2)) : LocallyCompactSpace X := by
  classical
  constructor
  intro x N near
  obtain ⟨U,inside,opened,point⟩ := mem_nhds_iff.mp near
  let characteristic : C(X,Prop) := ⟨fun y => y ∈ U,isOpen_iff_continuous_mem.mp opened⟩
  obtain ⟨A,around,V,nearV,small⟩ := mem_nhds_prod_iff.mp
    ((continuous_Prop.mp evaluation).mem_nhds (x := (characteristic,x)) point)
  obtain ⟨tests,finite,conditions,accepts⟩ := ContinuousMap.mem_nhds_iff.mp around
  let active := {pair ∈ tests | False ∉ pair.2}
  have finiteActive : active.Finite := finite.subset (fun _ member => member.1)
  let K := ⋃ pair ∈ active, pair.1
  have compact : IsCompact K := finiteActive.isCompact_biUnion
    fun pair member => (conditions _ _ member.1).1
  have covered : V ⊆ K := by
    intro y hy
    by_contra omitted
    let remove : C(X,Prop) := ⟨fun z => z ∈ U \ {y},
      isOpen_iff_continuous_mem.mp (opened.sdiff isClosed_singleton)⟩
    have allowed : remove ∈ A := by
      apply accepts
      intro S G test z hz
      by_cases equal : z = y
      · subst z
        have contains : False ∈ G := by
          by_contra excluded
          exact omitted (mem_iUnion₂.mpr ⟨(S,G),⟨test,excluded⟩,hz⟩)
        simpa [remove] using contains
      · simpa [remove,characteristic,equal] using (conditions S G test).2.2 hz
    exact (show y ∈ U \ {y} from small (show (remove,y) ∈ A ×ˢ V from ⟨allowed,hy⟩)).2 rfl
  refine ⟨K,mem_of_superset nearV covered,?_,compact⟩
  intro y member
  obtain ⟨⟨S,G⟩,test,hy⟩ := mem_iUnion₂.mp member
  apply inside
  by_contra missing
  exact test.2 (by simpa [characteristic,missing] using (conditions S G test.1).2.2 hy)

theorem problem_13_1_2_counterexample :
    WeaklyLocallyCompactSpace (OnePoint Chapter05.RationalCopy) ∧
      ¬ Continuous (fun p : C(OnePoint Chapter05.RationalCopy,Prop) ×
        OnePoint Chapter05.RationalCopy => p.1 p.2) :=
  ⟨inferInstance,fun evaluation => problem_8_1_106.2.2.1 (evaluationForcesLocal evaluation)⟩
abbrev CompactNeighborhoodsAloneFailForSierpinski := problem_13_1_2_counterexample -- 301:51-53 | On the compact rational extension, continuous evaluation into the Sierpiński space would force local compactness.

end Wilansky.TopologyForAnalysis.Chapter13
