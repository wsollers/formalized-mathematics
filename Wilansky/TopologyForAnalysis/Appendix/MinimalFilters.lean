import Wilansky.TopologyForAnalysis.Chapter07.Ultrafilters
import Wilansky.TopologyForAnalysis.Chapter09.Category
import Wilansky.TopologyForAnalysis.Chapter09.Pseudocomplete

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter03 Chapter04 Chapter07 Chapter09
variable {X : Type*} [t : TopologicalSpace X]

-- Keep the old open sets away from p, and make the filter converge at p.
private def admitLimit (F : Filter X) (p : X) : TopologicalSpace X where
  IsOpen U := IsOpen U ∧ (p ∈ U → U ∈ F)
  isOpen_univ := ⟨isOpen_univ,fun _ => univ_mem⟩
  isOpen_inter _ _ left right :=
    ⟨left.1.inter right.1,fun hit => inter_mem (left.2 hit.1) (right.2 hit.2)⟩
  isOpen_sUnion family opened := by
    refine ⟨isOpen_sUnion (fun U member => (opened U member).1),?_⟩
    rintro ⟨U,member,hit⟩
    exact mem_of_superset ((opened U member).2 hit) (subset_sUnion_of_mem member)

private theorem keepsHausdorff [T2Space X] (F : Filter X) (p : X)
    (away : ∀ y, y ≠ p → ∃ W ∈ F, IsOpen W ∧ y ∉ closure W) :
    @T2Space X (admitLimit F p) := by
  have atPoint (y : X) (different : y ≠ p) :
      ∃ U V : Set X, IsOpen[admitLimit F p] U ∧ IsOpen[admitLimit F p] V ∧
        p ∈ U ∧ y ∈ V ∧ Disjoint U V := by
    obtain ⟨A,B,left,right,a,b,apart⟩ := t2_separation different.symm
    obtain ⟨W,large,opened,miss⟩ := away y different
    refine ⟨A ∪ W,B ∩ (closure W)ᶜ,
      ⟨left.union opened,fun _ => mem_of_superset large subset_union_right⟩,
      ⟨right.inter isClosed_closure.isOpen_compl,fun hit =>
        (disjoint_left.mp apart a hit.1).elim⟩,.inl a,⟨b,miss⟩,disjoint_left.mpr ?_⟩
    rintro x (first | second) both
    · exact disjoint_left.mp apart first both.1
    · exact both.2 (subset_closure second)
  refine @T2Space.mk X (admitLimit F p) ?_
  intro x y different
  by_cases first : x = p
  · subst x
    exact atPoint y different.symm
  by_cases second : y = p
  · subst y
    obtain ⟨U,V,left,right,a,b,apart⟩ := atPoint x first
    exact ⟨V,U,right,left,b,a,apart.symm⟩
  obtain ⟨A,B,left,right,a,b,apart⟩ := t2_separation different
  exact ⟨A ∩ {p}ᶜ,B ∩ {p}ᶜ,
    ⟨left.inter isOpen_compl_singleton,fun hit => (hit.2 rfl).elim⟩,
    ⟨right.inter isOpen_compl_singleton,fun hit => (hit.2 rfl).elim⟩,
    ⟨a,first⟩,⟨b,second⟩,apart.mono inter_subset_left inter_subset_left⟩

private theorem forcedLimit {F : Filter X} {p : X} (same : admitLimit F p = t) :
    F ≤ 𝓝 p := by
  intro U near
  obtain ⟨V,inside,opened,hit⟩ := mem_nhds_iff.mp near
  have kept : IsOpen[admitLimit F p] V := by rw [same]; exact opened
  exact mem_of_superset (kept.2 hit) inside

theorem p355_l31 [T25Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T2Space X s → s = t) :
    CompactSpace X := by
  apply theorem_7_3_6.mpr
  intro ultra
  let F := (ultra : Filter X)
  let candidate (x : X) := ∀ U ∈ 𝓝 x, closure U ∈ ultra
  -- Disjoint closed neighborhoods leave at most one candidate for the limit.
  have unique {x y : X} (a : candidate x) (b : candidate y) : x = y := by
    by_contra different
    obtain ⟨U,first,V,second,apart⟩ := exists_nhds_disjoint_closure different
    obtain ⟨_,left,right⟩ := Filter.nonempty_of_mem
      (show closure U ∩ closure V ∈ F from inter_mem (a U first) (b V second))
    exact disjoint_left.mp apart left right
  obtain ⟨p,only⟩ : ∃ p, ∀ x, candidate x → x = p := by
    by_cases possible : ∃ x, candidate x
    · obtain ⟨x,hit⟩ := possible
      exact ⟨x,fun _ other => unique other hit⟩
    obtain ⟨x,_⟩ := Filter.nonempty_of_mem (show (univ : Set X) ∈ F from univ_mem)
    exact ⟨x,fun y hit => (possible ⟨y,hit⟩).elim⟩
  refine ⟨p,forcedLimit (minimal (admitLimit F p) (fun _ h => h.1)
    (keepsHausdorff F p ?_))⟩
  intro y different
  have fails : ¬ ∀ U ∈ 𝓝 y, closure U ∈ ultra := fun hit => different (only y hit)
  push Not at fails
  obtain ⟨U,near,missing⟩ := fails
  refine ⟨(closure U)ᶜ,Ultrafilter.compl_mem_iff_notMem.mpr missing,
    isClosed_closure.isOpen_compl,?_⟩
  rw [closure_compl]
  exact fun absent => absent (mem_interior_iff_mem_nhds.mpr (mem_of_superset near subset_closure))
abbrev MinimalHausdorffWithDisjointClosedNeighborhoodsCompact := @p355_l31

private theorem nestedFilter {V : ℕ → Set X} (decreasing : Antitone V)
    (inhabited : ∀ n, (V n).Nonempty) :
    ∃ F : Filter X, ∀ U, U ∈ F ↔ ∃ n, V n ⊆ U := by
  have base : IsFilterBase (range V) := by
    refine ⟨range_nonempty _,?_,?_⟩
    · rintro _ ⟨n,rfl⟩; exact inhabited n
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨_,mem_range_self (f := V) (max i j),
        subset_inter (decreasing (le_max_left _ _)) (decreasing (le_max_right _ _))⟩
  refine ⟨BaseFilter base,fun U => ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨n,rfl⟩,inside⟩; exact ⟨n,inside⟩
  · rintro ⟨n,inside⟩; exact ⟨_,mem_range_self n,inside⟩

theorem p354_l09 [Countable X] [Infinite X] [T2Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T2Space X s → s = t) :
    SecondCategory (univ : Set X) := by
  intro small
  obtain ⟨points,onto⟩ := exists_surjective_nat X
  let patches := {U : Set X // IsOpen U ∧ U.Nonempty}
  have step (n : ℕ) (U : patches) :
      ∃ V : patches, V.val ⊆ U.val ∧ points n ∉ closure V.val := by
    have other : ∃ y ∈ U.val, y ≠ points n := by
      by_contra! only
      obtain ⟨family,thin,_,cover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp small
      obtain ⟨A,member,hit⟩ := cover (mem_univ (points n))
      have inside : U.val ⊆ closure A := fun y h => subset_closure ((only y h).symm ▸ hit)
      obtain ⟨x,hx⟩ := U.property.2
      have impossible := interior_maximal inside U.property.1 hx
      rw [show interior (closure A) = ∅ from thin A member] at impossible
      exact impossible
    obtain ⟨y,member,different⟩ := other
    obtain ⟨A,B,left,right,a,b,apart⟩ := t2_separation different
    refine ⟨⟨U.val ∩ A,U.property.1.inter left,y,member,a⟩,inter_subset_left,fun near => ?_⟩
    obtain ⟨_,hit,_,inside⟩ := mem_closure_iff.mp near B right b
    exact disjoint_left.mp apart inside hit
  choose next smaller misses using step
  let chain : ℕ → patches := Nat.rec (motive := fun _ => patches) ⟨univ,isOpen_univ,univ_nonempty⟩ next
  let V (n : ℕ) := (chain n).val
  have decreasing : Antitone V := antitone_nat_of_succ_le fun n => smaller n (chain n)
  obtain ⟨F,basis⟩ := nestedFilter decreasing (fun n => (chain n).property.2)
  have escapes (x : X) : ∃ W ∈ F, IsOpen W ∧ x ∉ closure W := by
    obtain ⟨n,rfl⟩ := onto x
    exact ⟨V (n+1),(basis _).mpr ⟨n+1,Subset.rfl⟩,(chain (n+1)).property.1,misses n (chain n)⟩
  let p := points 0
  have limit : F ≤ 𝓝 p := forcedLimit (minimal (admitLimit F p) (fun _ h => h.1)
    (keepsHausdorff F p fun y _ => escapes y))
  obtain ⟨W,large,_,outside⟩ := escapes p
  obtain ⟨n,inside⟩ := (basis _).mp
    (inter_mem large (limit (isClosed_closure.isOpen_compl.mem_nhds outside)))
  obtain ⟨x,hit⟩ := (chain n).property.2
  exact (inside hit).2 (subset_closure (inside hit).1)
abbrev CountablyInfiniteMinimalHausdorffNonmeagre := @p354_l09

theorem p354_l19 [T3Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T3Space X s → s = t) :
    SecondInItself X := by
  suffices complete : Pseudocomplete X by
    haveI := problem_9_3_205_baire complete
    exact theorem_9_3_4
  let B := {U : Set X | IsOpen U ∧ U.Nonempty}
  refine ⟨fun _ => B,fun _ => ⟨fun _ h => h,fun U h p => ⟨U,⟨h,p⟩,Subset.rfl⟩⟩,?_⟩
  intro V chosen nested
  have decreasing : Antitone V := antitone_nat_of_succ_le fun n => subset_closure.trans (nested n)
  obtain ⟨F,basis⟩ := nestedFilter decreasing (fun n => (chosen n).2)
  have large (n : ℕ) : V n ∈ F := (basis _).mpr ⟨n,Subset.rfl⟩
  by_contra empty
  have escapes (x : X) : ∃ n, x ∉ closure (V n) := by
    by_contra! all
    exact empty ⟨x,mem_iInter.mpr fun n => nested n (all (n+1))⟩
  obtain ⟨p,_⟩ := (chosen 0).2
  have separated : @T2Space X (admitLimit F p) := by
    refine keepsHausdorff F p ?_
    intro x _
    obtain ⟨n,miss⟩ := escapes x
    exact ⟨_,large n,(chosen n).1,miss⟩
  have regular : @RegularSpace X (admitLimit F p) := by
    apply (@theorem_4_1_3 X (admitLimit F p)).mpr
    intro x
    refine ⟨fun _ member => member.1,?_⟩
    intro U near
    obtain ⟨A,inside,opened,hit⟩ := (@mem_nhds_iff X (admitLimit F p) _ _).mp near
    have old : IsOpen A := opened.1
    by_cases same : x = p
    · subst x
      obtain ⟨n,tail⟩ := (basis A).mp (opened.2 hit)
      obtain ⟨K,around,closed,smaller⟩ := exists_mem_nhds_isClosed_subset (old.mem_nhds hit)
      -- Add the next closed tail to a closed neighborhood of p.
      refine ⟨K ∪ closure (V (n+1)),⟨(@mem_nhds_iff X (admitLimit F p) _ _).mpr ?_,
        (@isOpen_compl_iff X _ (admitLimit F p)).mp ?_⟩,
        (union_subset smaller ((nested n).trans tail)).trans inside⟩
      · exact ⟨interior K ∪ V (n+1),union_subset_union interior_subset subset_closure,
          ⟨isOpen_interior.union (chosen (n+1)).1,fun _ =>
            mem_of_superset (large (n+1)) subset_union_right⟩,
          .inl (mem_interior_iff_mem_nhds.mpr around)⟩
      · exact ⟨(closed.union isClosed_closure).isOpen_compl,fun miss =>
          (miss (.inl (mem_of_mem_nhds around))).elim⟩
    · obtain ⟨n,miss⟩ := escapes x
      obtain ⟨K,around,closed,smaller⟩ := exists_mem_nhds_isClosed_subset
        (inter_mem (old.mem_nhds hit) (isClosed_closure.isOpen_compl.mem_nhds miss))
      refine ⟨K,⟨(@mem_nhds_iff X (admitLimit F p) _ _).mpr ?_,
        (@isOpen_compl_iff X K (admitLimit F p)).mp ?_⟩,
        (smaller.trans inter_subset_left).trans inside⟩
      · exact ⟨interior K ∩ {p}ᶜ,inter_subset_left.trans interior_subset,
          ⟨isOpen_interior.inter isOpen_compl_singleton,fun h => (h.2 rfl).elim⟩,
          mem_interior_iff_mem_nhds.mpr around,same⟩
      · exact ⟨closed.isOpen_compl,fun _ => mem_of_superset (large n)
          fun _ member inK => (smaller inK).2 (subset_closure member)⟩
  have limit : F ≤ 𝓝 p := forcedLimit (minimal (admitLimit F p) (fun _ h => h.1)
    ((@p068_l63 X (admitLimit F p)).mpr
      ⟨regular,(@p066_l07 X (admitLimit F p)).2.2.2.1 separated⟩))
  obtain ⟨n,miss⟩ := escapes p
  obtain ⟨k,inside⟩ := (basis _).mp
    (inter_mem (large n) (limit (isClosed_closure.isOpen_compl.mem_nhds miss)))
  obtain ⟨x,hit⟩ := (chosen k).2
  exact (inside hit).2 (subset_closure (inside hit).1)
abbrev MinimalRegularHausdorffSecondCategory := @p354_l19

end Wilansky.TopologyForAnalysis.Appendix
