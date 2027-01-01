import Wilansky.TopologyForAnalysis.Chapter13.SetOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
variable {X Y F D : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def p299_l36 (read : F → X → Y) (S : Set X) (family : D → F) (l : Filter D) (f : F) :=
  ∀ (points : D → S) (x : S), Tendsto points l (𝓝 x) →
    Tendsto (fun i => read (family i) (points i)) l (𝓝 (read f x))
abbrev ConvergesContinuouslyOn := @p299_l36 -- 299:34-39 | Moving arguments and functions use the same index filter.
def p299_l56 (read : F → X → Y) (S : Set X) (pair : F × S) := read pair.1 pair.2
abbrev JointMap := @p299_l56 -- 299:55-57 | Evaluation with argument in the indicated subspace.
def p299_l39 (read : F → X → Y) (topology : TopologicalSpace F) (S : Set X) :=
  letI := topology
  Continuous (JointMap read S)
abbrev Joint := @p299_l39 -- 299:39-44 | Joint continuity for a topology on a family.

variable {read : F → X → Y} {topology : TopologicalSpace F} {S : Set X}
lemma Joint.limit (joint : Joint read topology S) {family : D → F} {l : Filter D} {f : F}
    (limit : Tendsto family l (@nhds _ topology f)) :
    ConvergesContinuouslyOn read S family l f := by
  letI := topology
  intro points x approach
  exact (show Continuous (JointMap read S) from joint).continuousAt.tendsto.comp
    (limit.prodMk_nhds approach)

theorem p299_l44 :
    Joint read topology S ↔ ∀ (family : F × S → F) (l : Filter (F × S)) (f : F),
      Tendsto family l (@nhds _ topology f) → ConvergesContinuouslyOn read S family l f := by
  letI := topology
  refine ⟨fun _joint _ _ _ limit => Joint.limit _joint limit, fun test => ?_⟩
  change Continuous (JointMap read S)
  rw [continuous_iff_continuousAt]
  rintro ⟨f,x⟩
  exact test Prod.fst (𝓝 (f,x)) f continuous_fst.continuousAt
    Prod.snd x continuous_snd.continuousAt
abbrev JointContinuityByMovingArguments := @p299_l44 -- 299:44-300:5 | Testing all simultaneous limits characterizes continuity of evaluation.
theorem problem_13_1_6 {finer : TopologicalSpace F} (joint : Joint read topology S)
    (strength : finer ≤ topology) : Joint read finer S :=
  p299_l44.mpr fun _ _ _ limit => Joint.limit joint (limit.mono_right (nhds_mono strength))
abbrev FinerTopologyPreservesJointContinuity := @problem_13_1_6 -- 302:17-18 | Joint continuity survives a finer function topology.

lemma compactInduced (bundle : F → C(X,Y)) :
    CompactTests (fun f => ⇑(bundle f)) = induced bundle inferInstance := by
  apply le_antisymm
  · letI := CompactTests (fun f => ⇑(bundle f))
    apply Continuous.le_induced
    rw [ContinuousMap.continuous_compactOpen]
    exact fun K compact G opened =>
      openWindow (read := fun f => ⇑(bundle f)) (tests := {K | IsCompact K}) (S := K) compact opened
  · letI := induced bundle inferInstance
    apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ ⟨K,compact,G,opened,rfl⟩
    exact (ContinuousMap.isOpen_setOf_mapsTo compact opened).preimage
      (show Continuous bundle from continuous_induced_dom)

lemma jointOfPair [LocallyCompactPair S Y] (members : ∀ f, Continuous (read f)) :
    Joint read (CompactTests read) S := by
  letI := CompactTests read
  let restrict (f : F) : C(S,Y) := ⟨fun x => read f x,(members f).comp continuous_subtype_val⟩
  have continuousRestrict : Continuous restrict := by
    rw [ContinuousMap.continuous_compactOpen]
    intro K compact G opened
    have window := openWindow (read := read) (tests := {K | IsCompact K})
      (compact.image continuous_subtype_val) opened
    convert window using 1
    ext f
    exact ⟨by rintro maps _ ⟨x,member,rfl⟩; exact maps member,
      fun maps _ member => maps (mem_image_of_mem _ member)⟩
  exact continuous_eval.comp ((continuousRestrict.comp continuous_fst).prodMk continuous_snd)

theorem lemma_13_1_1 [LocallyCompactSpace S] (members : ∀ f, Continuous (read f)) :
    Joint read (CompactTests read) S := jointOfPair members
abbrev CompactOpenJointOnLocallyCompact := @lemma_13_1_1 -- 300:6-18 | Compact-open evaluation is continuous on locally compact subspaces. | continuous_eval
-- A neighborhood in place of an open set because of Errata Wilansky-080.
theorem p300_l15_corrected {x : X} {f : F} {K : Set X} {G : Set Y}
    (compact : IsCompact K) (near : K ∈ 𝓝 x) (opened : IsOpen G) (maps : MapsTo (read f) K G) :
    letI := CompactTests read
    Window read K G ×ˢ K ∈ 𝓝 (f,x) ∧
      MapsTo (fun p : F × X => read p.1 p.2) (Window read K G ×ˢ K) G := by
  letI := CompactTests read
  have window : IsOpen (Window read K G) := openWindow (tests := {K | IsCompact K}) compact opened
  exact ⟨prod_mem_nhds (window.mem_nhds maps) near,
    fun _ member => member.1 member.2⟩
abbrev CompactWindowRectangleIsNeighborhood := @p300_l15_corrected -- 300:9-17 | The compact test produces a neighborhood rectangle on which evaluation stays in the target.

theorem p300_l15_counterexample :
    let K := Icc (-1 : ℝ) 1
    let read : Unit → ℝ → ℝ := fun _ => id
    letI := CompactTests read
    IsCompact K ∧ K ∈ 𝓝 (0 : ℝ) ∧ ¬ IsOpen (Window read K univ ×ˢ K) := by
  let K := Icc (-1 : ℝ) 1
  let read : Unit → ℝ → ℝ := fun _ => id
  letI := CompactTests read
  refine ⟨isCompact_Icc,Icc_mem_nhds (by norm_num) zero_lt_one,fun opened => ?_⟩
  have sectionOpen : IsOpen K := by
    simpa [Window,p298_l31,MapsTo] using opened.preimage
      (show Continuous (fun x : ℝ => ((),x)) from continuous_const.prodMk continuous_id)
  have endpoint : (1 : ℝ) ∈ interior K := sectionOpen.interior_eq.symm ▸
    (show (1 : ℝ) ∈ K by norm_num [K])
  simp [K,interior_Icc] at endpoint
abbrev CompactWindowRectangleNeedNotBeOpen := p300_l15_counterexample -- 300:9-17 | A closed interval around zero gives a rectangle whose argument slice is not open.

-- `[RegularSpace Y]` added because of Errata Wilansky-081.
theorem problem_13_1_2_regular [WeaklyLocallyCompactSpace S] [RegularSpace Y]
    (members : ∀ f, Continuous (read f)) : Joint read (CompactTests read) S :=
  jointOfPair members
abbrev CompactNeighborhoodsWithRegularTarget := @problem_13_1_2_regular -- 301:51-53 | Compact relative neighborhoods suffice for a regular target.

theorem lemma_13_1_2 (joint : ∀ K, IsCompact K → Joint read topology K) :
    topology ≤ CompactTests read := by
  letI := topology
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨K,compact,G,opened,rfl⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have evaluation : Continuous (JointMap read K) := joint K compact
  apply isOpen_iff_mem_nhds.mpr
  intro f maps
  obtain ⟨A,B,openA,_,contains,full,inside⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := f)) (isCompact_univ (X := K))
      (IsOpen.preimage evaluation opened)
      (by rintro ⟨g,x⟩ ⟨equal,_⟩; obtain rfl := mem_singleton_iff.mp equal; exact maps x.property)
  exact mem_of_superset (openA.mem_nhds (contains rfl)) fun g near x member =>
    inside (show (g,⟨x,member⟩) ∈ A ×ˢ B from ⟨near,full (mem_univ _)⟩)
abbrev JointOnCompactsDominatesCompactOpen := @lemma_13_1_2 -- 300:19-48 | Compact tubes make every compact window open for a jointly continuous topology. | generalized_tube_lemma

theorem problem_13_1_101 {family : D → F} {l : Filter D} {f : F}
    (joint : ∀ K, IsCompact K → Joint read topology K)
    (limit : Tendsto family l (@nhds _ topology f)) :
    Tendsto family l (@nhds _ (CompactTests read) f) := by
  classical
  apply setOpenLimit.mpr
  intro K compact G opened maps
  by_contra notEventually
  let bad := {i | ¬ MapsTo (read (family i)) K G}
  have often : ∃ᶠ i in l, i ∈ bad := not_eventually.mp notEventually
  let failures := l ⊓ 𝓟 bad
  haveI : failures.NeBot := frequently_iff_neBot.mp often
  have choice (i : D) (fails : i ∈ bad) : ∃ x : K, read (family i) x ∉ G := by
    by_contra! all
    exact fails fun x member => all ⟨x,member⟩
  obtain ⟨i,hi⟩ := often.exists
  letI : Nonempty K := ⟨(choice i hi).choose⟩
  let points (i : D) := if fails : i ∈ bad then (choice i fails).choose else Classical.arbitrary K
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,_,cluster⟩ := isCompact_univ.exists_mapClusterPt
    (f := failures) (u := points) (by simp)
  letI := topology
  have evaluation : Continuous (JointMap read K) := joint K compact
  obtain ⟨A,nearA,B,nearB,inside⟩ := mem_nhds_prod_iff.mp
    ((opened.preimage evaluation).mem_nhds (x := (f,x)) (maps x.property))
  have fails : ∀ᶠ j in failures, j ∈ bad := mem_inf_of_right (mem_principal_self bad)
  have near : ∀ᶠ j in failures, family j ∈ A := mem_inf_of_left (mem_map.mp (limit nearA))
  obtain ⟨j,point,failed,good⟩ := ((mapClusterPt_iff_frequently.mp cluster B nearB).and_eventually
    (fails.and near)).exists
  have value : read (family j) (points j) ∈ G :=
    inside (show (family j,points j) ∈ A ×ˢ B from ⟨good,point⟩)
  exact (choice j failed).choose_spec (by simpa [points,failed] using value)
abbrev BadSubnetHasConvergingArguments := @problem_13_1_101 -- 302:19-25 | Restrict to failures and then refine along a cluster point of offending arguments. | IsCompact.exists_mapClusterPt

theorem p300_l51 (K : Set X) (compact : IsCompact K) (separated : RegularSpace X ∨ T2Space X) :
    LocallyCompactSpace K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  rcases separated with regular | hausdorff <;> infer_instance
abbrev CompactSubspacesAreLocallyCompact := @p300_l51 -- 300:49-53 | Regularity or Hausdorffness gives locally compact compact subspaces.
theorem theorem_13_1_1 (members : ∀ f, Continuous (read f))
    (locality : ∀ K : Set X, IsCompact K → LocallyCompactSpace K) :
    IsGreatest {t | ∀ K, IsCompact K → Joint read t K} (CompactTests read) ∧
    IsGreatest {t | ∀ S : Set X, LocallyCompactSpace S → Joint read t S} (CompactTests read) :=
  ⟨⟨fun K compact => by letI := locality K compact; exact lemma_13_1_1 members,
      fun _ joint => lemma_13_1_2 joint⟩,
    ⟨fun S localSpace => lemma_13_1_1 members,
      fun _ joint => lemma_13_1_2 fun K compact => joint K (locality K compact)⟩⟩
abbrev CoarsestJointTopologyOnBothClasses := @theorem_13_1_1 -- 300:54-301:10 | Both compact and locally compact tests have the same coarsest joint topology.
theorem corollary_13_1_1 [LocallyCompactSpace X] [RegularSpace X]
    (members : ∀ f, Continuous (read f)) :
    IsGreatest {t | Joint read t univ} (CompactTests read) := by
  letI : LocallyCompactSpace (univ : Set X) := isOpen_univ.locallyCompactSpace
  refine ⟨lemma_13_1_1 members, fun t joint => lemma_13_1_2 fun K _ => ?_⟩
  letI := t
  have includePoints : Continuous (fun x : K => (⟨x.val,mem_univ _⟩ : (univ : Set X))) :=
    continuous_subtype_val.subtype_mk _
  exact (show Continuous (JointMap read univ) from joint).comp
    (continuous_fst.prodMk (includePoints.comp continuous_snd))
abbrev CoarsestGlobalJointTopology := @corollary_13_1_1 -- 301:11-14 | On locally compact regular spaces compact-open is the least topology making evaluation continuous.

end Wilansky.TopologyForAnalysis.Chapter13
