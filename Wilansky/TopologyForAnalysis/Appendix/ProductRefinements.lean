import Wilansky.TopologyForAnalysis.Chapter05.Countability
import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Wilansky.TopologyForAnalysis.Chapter14.EvenCovers
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.ShrinkingLemma

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter05 Chapter10 Chapter14

variable {X Y Z ι J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- The refinement covers only the indicated set, but must be locally finite
-- in the ambient space, including at points outside that set.
private def RefinedOver (S : Set Z) (U : ι → Set Z) : Prop :=
  ∃ V : ι → Set Z, (∀ i, IsOpen (V i)) ∧ LocallyFinite V ∧
    (∀ i, closure (V i) ⊆ U i) ∧ ∀ z ∈ S, ∃ i, z ∈ V i

private theorem combinePatches {S : Set Z} {U : ι → Set Z} {W : J → Set Z}
    (sparse : LocallyFinite W) (V : J → ι → Set Z)
    (inside : ∀ j i, V j i ⊆ W j) (opened : ∀ j i, IsOpen (V j i))
    (finite : ∀ j, LocallyFinite (V j)) (small : ∀ j i, closure (V j i) ⊆ U i)
    (full : ∀ z ∈ S, ∃ j i, z ∈ V j i) : RefinedOver S U := by
  refine ⟨fun i => ⋃ j, V j i,fun i => isOpen_iUnion fun j => opened j i,?_,?_,?_⟩
  · intro z
    obtain ⟨N,near,few⟩ := sparse z
    choose M around limited using fun j => finite j z
    let active := {j | (W j ∩ N).Nonempty}
    have hood : N ∩ (⋂ j ∈ active, M j) ∈ 𝓝 z :=
      inter_mem near ((biInter_mem few).mpr fun j _ => around j)
    refine ⟨_,hood,(few.biUnion fun j _ => limited j).subset ?_⟩
    rintro i ⟨w,hit,inN,inM⟩
    obtain ⟨j,member⟩ := mem_iUnion.mp hit
    have used : j ∈ active := ⟨w,inside j i member,inN⟩
    exact mem_iUnion₂.mpr ⟨j,used,w,member,mem_iInter₂.mp inM j used⟩
  · intro i
    have limited : LocallyFinite (fun j => V j i) := sparse.subset fun j => inside j i
    exact (theorem_10_2_2 limited).le.trans (iUnion_subset fun j => small j i)
  · intro z hit
    obtain ⟨j,i,member⟩ := full z hit
    exact ⟨i,mem_iUnion.mpr ⟨j,member⟩⟩

-- A finite list of labelled vertical neighborhoods describes a whole strip
-- of horizontal points. For Table 38 only countably many lists are needed.
private theorem compactStrip [NormalSpace X] {K : Set Y} (compact : IsCompact K)
    (B : Set (Set Y)) (openB : ∀ V ∈ B, IsOpen V)
    (basis : ∀ y ∈ K, ∀ V ∈ 𝓝 y, ∃ D ∈ B, y ∈ D ∧ closure D ⊆ V)
    {U : ι → Set (X × Y)} (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ)
    (horizontal : ∀ W : Finset (ι × ↥B) → Set X, (∀ t, IsOpen (W t)) →
      (⋃ t, W t) = univ → ∃ F : Set (Set X), RefinesCover F (range W) ∧
        (∀ V ∈ F, IsOpen V) ∧ LocallyFinite (Subtype.val : F → Set X)) :
    RefinedOver (univ ×ˢ K) U := by
  classical
  let box := fun p : ι × ↥B => interior {x : X | ∀ y ∈ closure p.2.val, (x,y) ∈ U p.1}
  let W := fun t : Finset (ι × ↥B) =>
    interior {x : X | (K ⊆ ⋃ p ∈ t, p.2.val) ∧ ∀ p ∈ t, x ∈ box p}
  have full : ⋃ t, W t = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    let usable := {p : ι × ↥B | x ∈ box p}
    have vertical : K ⊆ ⋃ p : usable, p.val.2.val := by
      intro y hit
      obtain ⟨i,member⟩ := iUnion_eq_univ_iff.mp cover (x,y)
      obtain ⟨A,V,openA,openV,hx,hy,within⟩ := isOpen_prod_iff.mp (opened i) x y member
      obtain ⟨D,basic,contains,small⟩ := basis y hit V (openV.mem_nhds hy)
      have good : x ∈ box (i,⟨D,basic⟩) :=
        mem_interior_iff_mem_nhds.mpr (mem_of_superset (openA.mem_nhds hx)
          fun _ a _ d => within ⟨a,small d⟩)
      exact mem_iUnion.mpr ⟨⟨(i,⟨D,basic⟩),good⟩,contains⟩
    obtain ⟨s,enough⟩ := compact.elim_finite_subcover (fun p : usable => p.val.2.val)
      (fun p => openB _ p.val.2.property) vertical
    let t : Finset (ι × ↥B) := s.image Subtype.val
    have covers : K ⊆ ⋃ p ∈ t, p.2.val := by
      intro y hit
      obtain ⟨p,selected,member⟩ := mem_iUnion₂.mp (enough hit)
      exact mem_iUnion₂.mpr ⟨p.val,Finset.mem_image_of_mem Subtype.val selected,member⟩
    have near : (⋂ p ∈ t, box p) ∈ 𝓝 x := by
      apply (biInter_mem t.finite_toSet).mpr
      intro p selected
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp selected
      exact (show IsOpen (box q.val) from isOpen_interior).mem_nhds q.property
    exact ⟨t,mem_interior_iff_mem_nhds.mpr (mem_of_superset near fun _ h =>
      ⟨covers,mem_iInter₂.mp h⟩)⟩
  obtain ⟨F,parents,openF,finite⟩ := horizontal W (fun _ => isOpen_interior) full
  have covers : ⋃ j : F, j.val = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨V,member,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ F by rw [parents.1]; trivial)
    exact ⟨⟨V,member⟩,hit⟩
  obtain ⟨A,coverA,openA,shrunk⟩ := exists_iUnion_eq_closure_subset
    (fun j : F => openF _ j.property) finite.point_finite covers
  have parent (j : F) : ∃ t, j.val ⊆ W t := by
    obtain ⟨_,⟨t,rfl⟩,inside⟩ := parents.2.2 _ j.property
    exact ⟨t,inside⟩
  choose tags within using parent
  let labels := fun (j : F) (i : ι) => {p : ↥(tags j) // p.val.1 = i}
  let V := fun (j : F) (i : ι) => ⋃ p : labels j i, A j ×ˢ p.val.val.2.val
  refine combinePatches (W := fun j : F => j.val ×ˢ (univ : Set Y))
    (finite.prod_right fun _ => univ) V ?_ ?_ ?_ ?_ ?_
  · intro j i
    exact iUnion_subset fun _ => prod_mono (subset_closure.trans (shrunk j)) (subset_univ _)
  · exact fun j i => isOpen_iUnion fun p => (openA j).prod (openB _ p.val.val.2.property)
  · intro j z
    refine ⟨univ,univ_mem,((tags j).finite_toSet.image Prod.fst).subset ?_⟩
    rintro i ⟨w,hit,_⟩
    obtain ⟨p,_⟩ := mem_iUnion.mp hit
    exact ⟨p.val.val,p.val.property,p.property⟩
  · intro j i
    unfold V
    rw [closure_iUnion_of_finite]
    apply iUnion_subset
    intro p
    rw [closure_prod_eq]
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have good : x ∈ box p.val.val :=
      (interior_subset (within j (shrunk j hx))).2 p.val.val p.val.property
    have hit : (x,y) ∈ U p.val.val.1 := interior_subset good y hy
    exact p.property ▸ hit
  · rintro ⟨x,y⟩ ⟨_,hy⟩
    obtain ⟨j,hx⟩ := iUnion_eq_univ_iff.mp coverA x
    have valid : K ⊆ ⋃ p ∈ tags j, p.2.val :=
      (interior_subset (within j (shrunk j (subset_closure hx)))).1
    obtain ⟨p,listed,member⟩ := mem_iUnion₂.mp (valid hy)
    exact ⟨j,p.1,mem_iUnion.mpr ⟨⟨⟨p,listed⟩,rfl⟩,hx,member⟩⟩

private theorem compactTrace (S : Set Y) [LocallyCompactSpace S] (y : S) :
    ∃ W : Set Y, IsOpen W ∧ y.val ∈ W ∧ ∃ K : Set Y, IsCompact K ∧ W ∩ S ⊆ K := by
  obtain ⟨L,compact,near⟩ := exists_compact_mem_nhds y
  obtain ⟨N,around,trace⟩ := (mem_nhds_subtype S y L).mp near
  exact ⟨interior N,isOpen_interior,mem_interior_iff_mem_nhds.mpr around,_,
    compact.image continuous_subtype_val,fun z h => ⟨⟨z,h.2⟩,trace (show z ∈ N from interior_subset h.1),rfl⟩⟩

private theorem patchStrips {S : Set Y} {W : J → Set Y} (opened : ∀ j, IsOpen (W j))
    (sparse : LocallyFinite W) (K : J → Set Y) (inside : ∀ j, W j ∩ S ⊆ K j)
    {U : ι → Set (X × Y)} (strips : ∀ j, RefinedOver (univ ×ˢ K j) U) :
    RefinedOver (univ ×ˢ (S ∩ ⋃ j, W j)) U := by
  unfold RefinedOver at strips
  choose V openV limited small cover using strips
  let P := fun j => (univ : Set X) ×ˢ W j
  refine combinePatches (W := P) (sparse.prod_left fun _ => univ)
    (fun j i => P j ∩ V j i) (fun _ _ => inter_subset_left)
    (fun j i => (isOpen_univ.prod (opened j)).inter (openV j i))
    (fun j => (limited j).subset fun _ => inter_subset_right)
    (fun j i => (closure_mono inter_subset_right).trans (small j i)) ?_
  rintro ⟨x,y⟩ ⟨_,hit,member⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp member
  obtain ⟨i,hi⟩ := cover j (x,y) ⟨trivial,inside j ⟨hj,hit⟩⟩
  exact ⟨j,i,⟨trivial,hj⟩,hi⟩

private theorem closedStrip [NormalSpace X] [ParacompactSpace X] [RegularSpace Y]
    [ParacompactSpace Y] {S : Set Y} [LocallyCompactSpace S] (closed : IsClosed S)
    {U : ι → Set (X × Y)} (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ) :
    RefinedOver (univ ×ˢ S) U := by
  choose O openO hitO localK using compactTrace S
  choose K compact trace using localK
  obtain ⟨W,openW,full,sparse,smaller⟩ := precise_refinement_set closed O openO
    (fun y hit => mem_iUnion.mpr ⟨⟨y,hit⟩,hitO ⟨y,hit⟩⟩)
  have strips (j : S) : RefinedOver (univ ×ˢ K j) U := by
    refine compactStrip (compact j) {V | IsOpen V} (fun _ h => h) ?_ opened cover ?_
    · intro y _ V near
      obtain ⟨D,around,sealed,inside⟩ := exists_mem_nhds_isClosed_subset near
      exact ⟨interior D,isOpen_interior,mem_interior_iff_mem_nhds.mpr around,
        (closure_minimal interior_subset sealed).trans inside⟩
    · intro A openA covers
      obtain ⟨V,openV,coverV,finite,within⟩ := precise_refinement A openA covers
      refine ⟨range V,⟨by rw [sUnion_range,coverV],by rw [sUnion_range,covers],?_⟩,
        ?_,finite.on_range⟩
      · rintro _ ⟨i,rfl⟩
        exact ⟨_,mem_range_self i,within i⟩
      · rintro _ ⟨i,rfl⟩
        exact openV i
  have patched := patchStrips (S := S) openW sparse K
    (fun j => (inter_subset_inter (smaller j) Subset.rfl).trans (trace j)) strips
  rwa [inter_eq_self_of_subset_left full] at patched

-- Refine twice over each closed strip. The second pass supplies a closed
-- neighborhood inside the first pass, so later levels can be cut off locally.
private theorem stripNeighborhood [NormalSpace X] [ParacompactSpace X] [RegularSpace Y]
    [ParacompactSpace Y] {S : Set Y} [LocallyCompactSpace S] (closed : IsClosed S)
    {U : ι → Set (X × Y)} (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ) :
    ∃ (V : ι → Set (X × Y)) (D : Set (X × Y)), (∀ i, IsOpen (V i)) ∧ LocallyFinite V ∧
      (∀ i, V i ⊆ U i) ∧ IsClosed D ∧ univ ×ˢ S ⊆ interior D ∧ D ⊆ ⋃ i, V i := by
  obtain ⟨V,openV,finite,small,full⟩ := closedStrip closed opened cover
  let A : Option ι → Set (X × Y)
    | none => (univ ×ˢ S)ᶜ
    | some i => V i
  have openA : ∀ i, IsOpen (A i) := by
    rintro (_|i)
    · exact (isClosed_univ.prod closed).isOpen_compl
    · exact openV i
  have covers : ⋃ i, A i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    by_cases hit : z ∈ (univ : Set X) ×ˢ S
    · obtain ⟨i,member⟩ := full z hit
      exact ⟨some i,member⟩
    exact ⟨none,hit⟩
  obtain ⟨B,openB,limited,within,around⟩ := closedStrip closed openA covers
  have sparse : LocallyFinite (fun i => B (some i)) := limited.comp_injective (Option.some_injective ι)
  refine ⟨V,closure (⋃ i, B (some i)),openV,finite,fun i => subset_closure.trans (small i),
    isClosed_closure,?_,(theorem_10_2_2 sparse).le.trans (iUnion_mono fun i => within (some i))⟩
  intro z hit
  obtain ⟨i,member⟩ := around z hit
  cases i with
  | none => exact (within none (subset_closure member) hit).elim
  | some i =>
    exact interior_maximal ((subset_iUnion (fun i => B (some i)) i).trans subset_closure)
      (openB (some i)) member

theorem p371_l39 (left : RegularParacompact X) (right : RegularParacompact Y)
    (F : ℕ → Set Y) (closed : ∀ n, IsClosed (F n)) (full : ⋃ n, F n = univ)
    (pieces : ∀ n, LocallyCompactSpace (F n)) : RegularParacompact (X × Y) := by
  classical
  haveI := (corollary_14_4_1 left).1
  obtain ⟨regularX,paraX⟩ := left
  obtain ⟨regularY,paraY⟩ := right
  refine ⟨inferInstance,⟨?_⟩⟩
  intro α U opened covers
  haveI : ∀ n, LocallyCompactSpace (F n) := pieces
  choose V D openV finite small sealed near inside using fun n =>
    stripNeighborhood (closed n) opened covers
  let T := fun p : ℕ × α => V p.1 p.2 \ ⋃ m < p.1, D m
  refine ⟨ℕ × α,T,fun p => (openV _ _).sdiff
    ((finite_Iio p.1).isClosed_biUnion fun m _ => sealed m),iUnion_eq_univ_iff.mpr ?_,?_,
    fun p => ⟨p.2,sdiff_subset.trans (small p.1 p.2)⟩⟩
  · intro z
    obtain ⟨n,hit⟩ := iUnion_eq_univ_iff.mp full z.2
    have existsLevel : ∃ m, z ∈ D m := ⟨n,interior_subset (near n ⟨trivial,hit⟩)⟩
    obtain ⟨i,member⟩ := mem_iUnion.mp (inside _ (Nat.find_spec existsLevel))
    refine ⟨(Nat.find existsLevel,i),member,?_⟩
    intro earlier
    obtain ⟨m,less,belongs⟩ := mem_iUnion₂.mp earlier
    exact Nat.find_min existsLevel less belongs
  · intro z
    obtain ⟨n,hit⟩ := iUnion_eq_univ_iff.mp full z.2
    choose N around few using fun m => finite m z
    have hood : D n ∩ (⋂ m ∈ Iic n, N m) ∈ 𝓝 z :=
      inter_mem (mem_interior_iff_mem_nhds.mp (near n ⟨trivial,hit⟩))
        ((biInter_mem (finite_Iic n)).mpr fun m _ => around m)
    refine ⟨_,hood,((finite_Iic n).biUnion fun m _ => (few m).image (Prod.mk m)).subset ?_⟩
    rintro ⟨m,i⟩ ⟨w,⟨member,away⟩,inD,inN⟩
    have early : m ≤ n := le_of_not_gt fun later => away (mem_iUnion₂.mpr ⟨n,later,inD⟩)
    exact mem_iUnion₂.mpr ⟨m,early,i,⟨w,member,mem_iInter₂.mp inN m early⟩,rfl⟩
abbrev ParacompactProductWithClosedLocallyCompactLayers := @p371_l39

section MetricFactor
variable {M : Type*} [MetricSpace M] [T4Space X]

-- Only finitely many members of each basis layer meet a compact set.
-- Keep these ambient opens, rather than just their traces on the compact set.
private theorem metricStrip (refineCountable : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
    univ ⊆ ⋃ n, U n → ∃ F : Set (Set X), RefinesCover F (range U) ∧
      (∀ V ∈ F, IsOpen V) ∧ LocallyFinite (Subtype.val : F → Set X))
    {K : Set M} (compact : IsCompact K)
    {U : Bool → Set (X × M)} (opened : ∀ i, IsOpen (U i)) (cover : ⋃ i, U i = univ) :
    RefinedOver (univ ×ˢ K) U := by
  obtain ⟨basis,generates,layers,rfl,finite⟩ := theorem_10_2_6 M
  let B := {V ∈ (⋃ n, layers n) | (V ∩ K).Nonempty}
  have few : B.Countable := by
    let hit := fun n => {j : layers n | (j.val ∩ K).Nonempty}
    have count (n) : (Subtype.val '' hit n).Countable :=
      ((finite n).finite_nonempty_inter_compact compact).countable.image Subtype.val
    refine (countable_iUnion count).mono ?_
    rintro V ⟨member,meets⟩
    obtain ⟨n,listed⟩ := mem_iUnion.mp member
    exact mem_iUnion.mpr ⟨n,⟨V,listed⟩,meets,rfl⟩
  refine compactStrip compact B (fun V h => generates.isOpen h.1) ?_ opened cover ?_
  · intro y hit V near
    obtain ⟨D,around,sealed,inside⟩ := exists_mem_nhds_isClosed_subset near
    obtain ⟨E,basic,contains,within⟩ := generates.mem_nhds_iff.mp around
    exact ⟨E,⟨basic,y,contains,hit⟩,contains,(closure_minimal within sealed).trans inside⟩
  · intro W openW full
    haveI := few.to_subtype
    obtain ⟨list,onto⟩ := exists_surjective_nat (Finset (Bool × ↥B))
    have covers : univ ⊆ ⋃ n, W (list n) := by
      intro x _
      obtain ⟨t,member⟩ := iUnion_eq_univ_iff.mp full x
      obtain ⟨n,rfl⟩ := onto t
      exact mem_iUnion.mpr ⟨n,member⟩
    obtain ⟨F,parents,opens,sparse⟩ := refineCountable (fun n => W (list n))
      (fun n => openW _) covers
    refine ⟨F,⟨parents.1,by rw [sUnion_range,full],?_⟩,opens,sparse⟩
    intro V member
    obtain ⟨_,⟨n,rfl⟩,inside⟩ := parents.2.2 _ member
    exact ⟨_,mem_range_self (list n),inside⟩

private theorem separatingStrips (refineCountable : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
    univ ⊆ ⋃ n, U n → ∃ F : Set (Set X), RefinesCover F (range U) ∧
      (∀ V ∈ F, IsOpen V) ∧ LocallyFinite (Subtype.val : F → Set X))
    (S : ℕ → Set M) (full : ⋃ n, S n = univ) (pieces : ∀ n, LocallyCompactSpace (S n))
    {A B : Set (X × M)} (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B) :
    HasSeparatingCover A B := by
  let U : Bool → Set (X × M) := fun b => if b then Aᶜ else Bᶜ
  have opened : ∀ i, IsOpen (U i) := by
    rintro (_|_)
    · exact right.isOpen_compl
    · exact left.isOpen_compl
  have cover : ⋃ i, U i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    by_cases hit : z ∈ A
    · exact ⟨false,disjoint_left.mp apart hit⟩
    exact ⟨true,hit⟩
  obtain ⟨basis,generates,layers,rfl,finite⟩ := theorem_10_2_6 M
  let good := fun n m => {j : layers m | ∃ K : Set M, IsCompact K ∧ j.val ∩ S n ⊆ K}
  let W := fun n m (j : good n m) => j.val.val
  have separates (n m : ℕ) : ∃ P : Set (X × M), IsOpen P ∧ Disjoint (closure P) B ∧
      ∀ z ∈ A, z.2 ∈ S n → z.2 ∈ ⋃ j, W n m j → z ∈ P := by
    choose K compact inside using fun j : good n m => j.property
    have sparse : LocallyFinite (W n m) :=
      (finite m).comp_injective (Subtype.val_injective (p := (· ∈ good n m)))
    obtain ⟨V,openV,_,small,around⟩ := patchStrips (W := W n m) (S := S n)
      (fun j => generates.isOpen (mem_iUnion.mpr ⟨m,j.val.property⟩)) sparse K inside
      (fun j => metricStrip refineCountable (compact j) opened cover)
    refine ⟨V false,openV false,disjoint_left.mpr fun _ h => small false h,?_⟩
    intro z hit member used
    obtain ⟨i,contains⟩ := around z ⟨trivial,member,used⟩
    cases i with
    | false => exact contains
    | true => exact (small true (subset_closure contains) hit).elim
  choose P openP avoids contains using separates
  obtain ⟨list,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun k => P (list k).1 (list k).2,?_,fun k => ⟨openP _ _,avoids _ _⟩⟩
  intro z hit
  obtain ⟨n,member⟩ := iUnion_eq_univ_iff.mp full z.2
  haveI := pieces n
  obtain ⟨O,openO,here,K,compact,trace⟩ := compactTrace (S n) ⟨z.2,member⟩
  obtain ⟨D,basic,point,inside⟩ := generates.mem_nhds_iff.mp (openO.mem_nhds here)
  obtain ⟨m,listed⟩ := mem_iUnion.mp basic
  have used : z.2 ∈ ⋃ j, W n m j := mem_iUnion.mpr
    ⟨⟨⟨D,listed⟩,K,compact,(inter_subset_inter inside Subset.rfl).trans trace⟩,point⟩
  obtain ⟨k,eq⟩ := onto (n,m)
  exact mem_iUnion.mpr ⟨k,by rw [eq]; exact contains n m z hit member used⟩

theorem p383_l22 [MetrizableSpace Y]
    (refineCountable : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → univ ⊆ ⋃ n, U n →
      ∃ F : Set (Set X), RefinesCover F (range U) ∧ (∀ V ∈ F, IsOpen V) ∧
        LocallyFinite (Subtype.val : F → Set X))
    (S : ℕ → Set Y) (full : ⋃ n, S n = univ) (pieces : ∀ n, LocallyCompactSpace (S n)) :
    T4Space (X × Y) := by
  letI := metrizableSpaceMetric Y
  refine @T4Space.mk _ _ inferInstance ⟨?_⟩
  intro A B left right apart
  exact lemma_5_3_1 (separatingStrips refineCountable S full pieces left right apart)
    (separatingStrips refineCountable S full pieces right left apart.symm)
abbrev CountablyParacompactNormalTimesSigmaLocallyCompactMetric := @p383_l22

end MetricFactor
end Wilansky.TopologyForAnalysis.Appendix
