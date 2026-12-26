import Wilansky.TopologyForAnalysis.Chapter14.OpenClosures
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Function
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {u : X → Y}

def p324_l26 (u : X → Y) :=
  Continuous u ∧ ∀ F : Set X, IsClosed F → range u ⊆ u '' F → F = univ
abbrev MinimalMap := @p324_l26 -- 324:26-27 | Continuous, and a closed set meeting every fiber must exhaust the domain.

theorem p324_l28 (continuous : Continuous u) (one : Injective u) : MinimalMap u := by
  refine ⟨continuous,fun F _ full => eq_univ_of_forall fun x => ?_⟩
  obtain ⟨y,member,equal⟩ := full (mem_range_self x)
  exact one equal ▸ member
abbrev ContinuousInjectionsMinimal := @p324_l28 -- 324:28 | Injective continuous functions are minimal.

theorem p324_l29 {A : Type*} [Infinite Y] {f : CofiniteTopology A → Y}
    (continuous : Continuous f) (onto : Surjective f) : MinimalMap f := by
  refine ⟨continuous,fun F closed full => (CofiniteTopology.isClosed_iff.mp closed).resolve_right ?_⟩
  intro finite
  rw [onto.range_eq] at full
  exact infinite_univ ((finite.image _).subset full)
abbrev CofiniteSurjectionsMinimal := @p324_l29 -- 324:29-32 | Every continuous cofinite surjection to an infinite target is minimal.

theorem p324_l33 : ∃ f : CofiniteTopology ℕ → CofiniteTopology ℕ,
    Surjective f ∧ MinimalMap f ∧ ¬ Injective f := by
  let e := @CofiniteTopology.of ℕ
  let f (z : CofiniteTopology ℕ) := e (Nat.pred (e.symm z))
  have formula (n : ℕ) : f (e n.succ) = e n := by simp [f]
  have onto : Surjective f := fun z => ⟨e (e.symm z).succ,(formula _).trans (e.apply_symm_apply z)⟩
  refine ⟨f,onto,p324_l29 (continuous_iff_isClosed.mpr ?_) onto,fun one =>
    Nat.zero_ne_one (e.injective (one (show f (e 0) = f (e 1) by simp [f])))⟩
  intro S closed
  rcases CofiniteTopology.isClosed_iff.mp closed with rfl | small
  · simp
  apply CofiniteTopology.isClosed_iff.mpr
  right
  apply ((small.image (fun z => e (e.symm z).succ)).insert (e 0)).subset
  intro z member
  obtain ⟨n,rfl⟩ := e.surjective z
  cases n with
  | zero => exact .inl rfl
  | succ n => exact .inr ⟨f (e n.succ),member,by simp [formula]⟩
abbrev CofinitePredecessorExample := p324_l33 -- 324:32-35 | Predecessor gives a finite-to-one noninjective minimal self-map.

theorem p324_l34 {A : Type*} (f : CofiniteTopology A → CofiniteTopology A)
    (fibers : ∀ a, (f ⁻¹' {a}).Finite) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S closed
  rcases CofiniteTopology.isClosed_iff.mp closed with rfl | finite
  · simp
  refine CofiniteTopology.isClosed_iff.mpr (Or.inr ?_)
  exact (finite.biUnion fun a _ => fibers a).subset fun x hit =>
    mem_iUnion₂.mpr ⟨f x,hit,rfl⟩
abbrev FiniteFibersGiveCofiniteContinuity := @p324_l34 -- 324:33-35 | A finite union of finite fibers is finite.

abbrev p326_l05 := @Set.disjoint_image_of_injective
abbrev InjectiveImagesRemainDisjoint := @p326_l05 -- 326:3-6 | Injections preserve disjointness without any closedness or openness assumptions. | Set.disjoint_image_of_injective

theorem theorem_14_2_1 [CompactSpace X] [T1Space Y] (continuous : Continuous u) :
    ∃ F : Set X, IsClosed F ∧ MinimalMap (F.restrict u) ∧ u '' F = range u := by
  let candidates := {S : Set X | IsClosed S ∧ range u ⊆ u '' S}
  have bound : ∀ C ⊆ candidates, IsChain (· ⊆ ·) C → ∃ S ∈ candidates, ∀ T ∈ C, S ⊆ T := by
    intro C inside chain
    refine ⟨⋂ T : C, T.val,⟨isClosed_iInter (fun T => (inside T.property).1),?_⟩,
      fun T member => iInter_subset (fun S : C => S.val) ⟨T,member⟩⟩
    rintro _ ⟨x,rfl⟩
    by_cases inhabited : Nonempty C
    · let fiber (T : C) := T.val ∩ u ⁻¹' {u x}
      have directed : Directed (· ⊇ ·) fiber := by
        intro S T
        by_cases same : S.val = T.val
        · obtain rfl := Subtype.ext same
          exact ⟨S,Subset.rfl,Subset.rfl⟩
        rcases chain S.property T.property same with le | ge
        · exact ⟨S,Subset.rfl,inter_subset_inter_left _ le⟩
        · exact ⟨T,inter_subset_inter_left _ ge,Subset.rfl⟩
      have closed (T : C) : IsClosed (fiber T) :=
        (inside T.property).1.inter (isClosed_singleton.preimage continuous)
      have hit (T : C) : (fiber T).Nonempty := by
        obtain ⟨z,member,equal⟩ := (inside T.property).2 (mem_range_self x)
        exact ⟨z,member,equal⟩
      obtain ⟨z,all⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        fiber directed hit (fun T => (closed T).isCompact) closed
      exact ⟨z,mem_iInter.mpr fun T => (mem_iInter.mp all T).1,
        (mem_iInter.mp all inhabited.some).2⟩
    haveI := not_nonempty_iff.mp inhabited
    exact ⟨x,mem_iInter.mpr fun T => isEmptyElim T,rfl⟩
  obtain ⟨F,least⟩ := zorn_superset candidates bound
  obtain ⟨closed,full⟩ := least.prop
  refine ⟨F,closed,⟨continuous.continuousOn.restrict,?_⟩,
    Subset.antisymm (image_subset_range _ _) full⟩
  intro A relative covers
  apply eq_univ_of_image_val_eq
  apply least.eq_of_subset _ image_val_subset
  refine ⟨relative.trans closed,?_⟩
  intro y hit
  obtain ⟨x,member,rfl⟩ := full hit
  obtain ⟨z,inA,equal⟩ := covers (mem_range_self (f := F.restrict u) ⟨x,member⟩)
  exact ⟨z.val,mem_image_of_mem _ inA,equal⟩
abbrev MinimalClosedRestriction := @theorem_14_2_1 -- 324:39-325:15 | A map from a compact space to a T1 space has a closed minimal restriction with unchanged image. | zorn_superset,IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed

theorem lemma_14_2_1 (minimal : MinimalMap u) {F G : Set X} (closed : IsClosed F)
    (_opened : IsOpen G) (apart : Disjoint F G) : Disjoint (u '' G) (interior (u '' F)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,member,rfl⟩ inside
  let A := F ∪ (u ⁻¹' interior (u '' F))ᶜ
  have full : range u ⊆ u '' A := by
    rintro _ ⟨y,rfl⟩
    by_cases hit : u y ∈ interior (u '' F)
    · exact image_mono subset_union_left (interior_subset hit)
    exact ⟨y,.inr hit,rfl⟩
  have all := minimal.2 A (closed.union (isOpen_interior.preimage minimal.1).isClosed_compl) full
  exact (show x ∈ A from all.symm ▸ mem_univ x).elim
    (fun hit => disjoint_left.mp apart hit member) (fun miss => miss inside)
abbrev OpenImageAvoidsClosedImageInterior := @lemma_14_2_1 -- 326:7-22 | The image of the open member avoids the interior of the other image.

theorem problem_14_2_4 (minimal : MinimalMap u) (_onto : Surjective u) {F G : Set X}
    (closed : IsClosed F) (opened : IsOpen G) (apart : Disjoint F G) :
    u '' G ⊆ closure (u '' F)ᶜ := by
  rw [closure_compl]
  exact fun _ hit inside => disjoint_left.mp (lemma_14_2_1 minimal closed opened apart) hit inside
abbrev OpenImageInComplementClosure := @problem_14_2_4 -- 327:27-28 | The closure formulation for surjections.

theorem theorem_14_2_3 [T2Space X] (minimal : MinimalMap u) (opened : IsOpenMap u) :
    IsOpenEmbedding u := by
  have one : Injective u := by
    intro x y equal
    by_contra different
    obtain ⟨U,V,left,right,hx,hy,apart⟩ := t2_separation different
    have inside := interior_maximal (image_mono subset_closure) (opened V right) (mem_image_of_mem u hy)
    exact (lemma_14_2_1 minimal isClosed_closure left
      (apart.closure_right left).symm).ne_of_mem (mem_image_of_mem _ hx) inside equal
  exact ⟨⟨⟨le_antisymm (continuous_iff_le_induced.mp minimal.1)
    (fun S hS => isOpen_induced_iff.mpr ⟨_,opened S hS,one.preimage_image S⟩)⟩,one⟩,
    opened.isOpen_range⟩
abbrev OpenMinimalEmbedding := @theorem_14_2_3 -- 326:23-34 | A Hausdorff source turns an open minimal map into an open embedding.

theorem lemma_14_2_2 [ExtremallyDisconnected Y] (minimal : MinimalMap u)
    (closed : IsClosedMap u) (onto : Surjective u) {G : Set X} (opened : IsOpen G) :
    IsOpen (u '' closure G) := by
  have cover : u '' Gᶜ ∪ u '' closure G = univ := by
    rw [← image_union,show Gᶜ ∪ closure G = univ from eq_univ_of_forall
      (fun x => or_iff_not_imp_left.mpr fun hit => subset_closure (not_not.mp hit)),
      image_univ,onto.range_eq]
  have interiors := theorem_14_1_2.mp inferInstance _ _ (closed _ opened.isClosed_compl)
    (closed _ isClosed_closure) cover
  have small : u '' G ⊆ interior (u '' closure G) := by
    intro y hit
    have either : y ∈ interior (u '' Gᶜ) ∪ interior (u '' closure G) := by rw [interiors]; trivial
    exact either.resolve_left (disjoint_left.mp (lemma_14_2_1 minimal opened.isClosed_compl
      opened disjoint_compl_left) hit)
  exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset
    ((image_closure_subset_closure_image (s := G) minimal.1).trans (closure_minimal small
      (problem_14_1_1.mp inferInstance _ (closed _ isClosed_closure)))))
abbrev ClosedMinimalImagesOfOpenClosures := @lemma_14_2_2 -- 326:37-53 | Closed minimal surjections onto spaces with open closures send open closures to opens.

theorem lemma_14_2_3 [RegularSpace X] [ExtremallyDisconnected Y] (minimal : MinimalMap u)
    (closed : IsClosedMap u) (onto : Surjective u) : IsOpenMap u := by
  intro G opened
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,member,rfl⟩
  obtain ⟨F,near,closedF,small⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds member)
  exact Filter.mem_of_superset ((lemma_14_2_2 minimal closed onto isOpen_interior).mem_nhds
    (mem_image_of_mem u (subset_closure (mem_interior_iff_mem_nhds.mpr near))))
      (image_mono ((closure_minimal interior_subset closedF).trans small))
abbrev RegularSourceMakesMapOpen := @lemma_14_2_3 -- 326:54-63 | Closed shrinking gives openness from a regular source.

theorem theorem_14_2_4 [T3Space X] [ExtremallyDisconnected Y] (minimal : MinimalMap u)
    (closed : IsClosedMap u) (onto : Surjective u) : IsHomeomorph u :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(theorem_14_2_3 minimal (lemma_14_2_3 minimal closed onto)).isEmbedding,onto⟩
abbrev ClosedMinimalRigidity := @theorem_14_2_4 -- 327:3-7 | Closed minimal surjections from T3 are homeomorphisms for this target.

theorem theorem_14_2_5 [CompactSpace X] [T2Space X] [T2Space Y] [ExtremallyDisconnected Y]
    (minimal : MinimalMap u) (onto : Surjective u) : IsHomeomorph u :=
  theorem_14_2_4 minimal minimal.1.isClosedMap onto
abbrev CompactMinimalRigidity := @theorem_14_2_5 -- 327:8-12 | Compact Hausdorff source and Hausdorff target make closedness automatic.
theorem problem_14_2_201 [CompactSpace X] [T2Space X] [T2Space Y] [ExtremallyDisconnected Y]
    (minimal : MinimalMap u) (onto : Surjective u) : IsOpenMap u :=
  lemma_14_2_3 minimal minimal.1.isClosedMap onto
abbrev CompactMinimalSurjectionsOpen := @problem_14_2_201 -- 328:3-4 | The openness question has an affirmative answer.

end Wilansky.TopologyForAnalysis.Chapter14
