import Wilansky.TopologyForAnalysis.Chapter11.Initial
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.Order.Bornology

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter04
open scoped Uniformity SetRel
variable {X Y : Type*}

def finiteSmallCover (S : Set X) (U : SetRel X X) :=
  ∃ family : Set (Set X), family.Finite ∧ S ⊆ ⋃₀ family ∧ ∀ A ∈ family, SmallOfOrder U A
def p235_l33 [UniformSpace X] (S : Set X) := ∀ U ∈ 𝓤 X, finiteSmallCover S U
abbrev FiniteSmallCoverProperty := @p235_l33 -- 235:33-34

section
variable [u : UniformSpace X] [UniformSpace Y] {S : Set X}
theorem theorem_11_3_5_i : FiniteSmallCoverProperty S ↔ TotallyBounded S := by
  classical
  constructor
  · intro covers U member
    obtain ⟨family,finite,covered,small⟩ := covers U member
    let occupied := {A ∈ family | (A : Set X).Nonempty}
    have existsPoint (A : occupied) : ∃ x, x ∈ A.val := A.property.2
    choose point hit using existsPoint
    haveI : Finite occupied := (finite.subset (show occupied ⊆ family from fun _ h => h.1)).to_subtype
    refine ⟨range point,finite_range _,fun x belongs => ?_⟩
    obtain ⟨A,inFamily,inside⟩ := mem_sUnion.mp (covered belongs)
    let index : occupied := ⟨A,inFamily,x,inside⟩
    exact mem_iUnion₂.mpr ⟨point index,mem_range_self _,small A inFamily ⟨inside,hit index⟩⟩
  · intro bounded U member
    obtain ⟨V,known,symmetric,small⟩ := comp_symm_mem_uniformity_sets member
    letI := symmetric
    obtain ⟨centers,finite,covered⟩ := bounded V known
    refine ⟨(fun x => ball x V) '' centers,finite.image _,fun x belongs => ?_,?_⟩
    · obtain ⟨y,center,close⟩ := mem_iUnion₂.mp (covered belongs)
      exact mem_sUnion.mpr ⟨ball y V,⟨y,center,rfl⟩,SetRel.symm V close⟩
    · rintro _ ⟨y,_,rfl⟩
      exact problem_11_3_4 small y
abbrev TotalBoundednessBySmallCovers := @theorem_11_3_5_i -- 235:35-58 TotallyBounded
theorem theorem_11_3_5_ii : TotallyBounded S ↔
    ∀ U ∈ 𝓤 X, ∃ F ⊆ S, F.Finite ∧ S ⊆ Expansion U F := by
  constructor
  · intro bounded U member
    exact bounded.exists_subset (symm_le_uniformity member)
  · intro covers U member
    obtain ⟨F,_,finite,covered⟩ := covers (ConverseRelation U) (symm_le_uniformity member)
    exact ⟨F,finite,covered⟩
abbrev InternalFiniteNets := @theorem_11_3_5_ii -- 235:39-49 TotallyBounded.exists_subset
theorem theorem_11_3_5_iii : TotallyBounded S ↔
    ∀ U ∈ 𝓤 X, ∃ F : Set X, F.Finite ∧ S ⊆ Expansion U F :=
  ⟨fun bounded U member => bounded _ (symm_le_uniformity member),
   fun covers U member => covers _ (symm_le_uniformity member)⟩
abbrev ExternalFiniteNets := @theorem_11_3_5_iii -- 235:40-58 symm_le_uniformity
theorem theorem_11_3_6 : TotallyBounded (univ : Set X) ↔
    ∀ F : Ultrafilter X, Cauchy (F : Filter X) := by
  simp [totallyBounded_iff_ultrafilter]
abbrev TotalBoundednessByUltrafilters := @theorem_11_3_6 -- 235:59-236:21 totallyBounded_iff_ultrafilter
theorem theorem_11_3_7 : CompactSpace X ↔ TotallyBounded (univ : Set X) ∧ CompleteSpace X := by
  rw [← isCompact_univ_iff,isCompact_iff_totallyBounded_isComplete,completeSpace_iff_isComplete_univ]
abbrev CompactExactlyCompleteAndPrecompact := @theorem_11_3_7 -- 236:22-33 isCompact_iff_totallyBounded_isComplete
theorem problem_11_3_5 : TotallyBounded (univ : Set X) ↔
    ∀ F : Filter X, F.NeBot → ∃ G ≤ F, Cauchy G := by
  simp [totallyBounded_iff_filter]
abbrev CauchyRefinementCriterion := @problem_11_3_5 -- 236:45-46 totallyBounded_iff_filter
theorem problem_11_3_6 : TotallyBounded (univ : Set S) ↔ TotallyBounded S := by
  simpa only [image_univ,Subtype.range_coe] using
    (totallyBounded_image_iff (isUniformInducing_val S) (s := univ)).symm
abbrev RelativeTotalBoundedness := @problem_11_3_6 -- 236:47-49 totallyBounded_image_iff
theorem problem_11_3_9_a (bounded : TotallyBounded S) {f : X → Y} (uniform : UniformContinuous f) :
    TotallyBounded (f '' S) := bounded.image uniform
abbrev PrecompactUniformImage := @problem_11_3_9_a -- 237:14 =TotallyBounded.image
theorem problem_11_3_9_b (bounded : TotallyBounded S) {f : X → ℝ} (uniform : UniformContinuous f) :
    BddAbove (f '' S) ∧ BddBelow (f '' S) :=
  ⟨(bounded.image uniform).isBounded.bddAbove,(bounded.image uniform).isBounded.bddBelow⟩
abbrev RealUniformImagesBounded := @problem_11_3_9_b -- 237:15-17 TotallyBounded.isBounded
theorem problem_11_3_13 (bounded : TotallyBounded S) : TotallyBounded (closure S) := bounded.closure
abbrev PrecompactClosure := @problem_11_3_13 -- 237:31-34 =TotallyBounded.closure

theorem p236_l05 (failure : ¬ TotallyBounded (univ : Set X)) :
    ∃ U ∈ 𝓤 X, SetRel.IsSymm U ∧ ∃ x : ℕ → X, Pairwise fun i j => (x i,x j) ∉ U := by
  classical
  rw [theorem_11_3_5_iii] at failure
  push Not at failure
  obtain ⟨W,known,noCover⟩ := failure
  obtain ⟨U,member,symmetric,inside⟩ := symm_of_uniformity known
  letI := symmetric
  have outside (F : {A : Set X // A.Finite}) : ∃ y : X, ∀ z ∈ F.val, (z,y) ∉ U := by
    obtain ⟨y,_,miss⟩ := not_subset.mp (noCover F.val F.property)
    exact ⟨y,fun z hit close => miss (mem_iUnion₂.mpr ⟨z,hit,inside close⟩)⟩
  choose nextPoint avoids using outside
  let step (F : {A : Set X // A.Finite}) : {A : Set X // A.Finite} :=
    ⟨insert (nextPoint F) F.val,F.property.insert _⟩
  let past (n : ℕ) := step^[n] ⟨∅,finite_empty⟩
  have grows : Monotone fun n => (past n).val := monotone_nat_of_le_succ fun n => by
    unfold past
    rw [Function.iterate_succ_apply']
    exact subset_insert _ _
  have later {i j : ℕ} (order : i < j) : (nextPoint (past i),nextPoint (past j)) ∉ U := by
    apply avoids (past j)
    apply grows (show i+1 ≤ j from order)
    change nextPoint (past i) ∈ (past (i+1)).val
    unfold past
    rw [Function.iterate_succ_apply']
    exact mem_insert _ _
  refine ⟨U,member,symmetric,fun i => nextPoint (past i),fun i j different => ?_⟩
  rcases lt_or_gt_of_ne different with before | after
  · exact later before
  · exact fun close => later after (SetRel.symm U close)
abbrev UniformlySeparatedSequence := @p236_l05 -- 236:4-12 Function.iterate_succ_apply'

theorem p236_l12 {U : SetRel X X} (member : U ∈ 𝓤 X) {x : ℕ → X}
    (apart : Pairwise fun i j => (x i,x j) ∉ U) {F : Filter X}
    (finer : F ≤ map x atTop) : ¬ Cauchy F := by
  intro small
  haveI := small.1
  obtain ⟨A,hit,inside⟩ := (cauchy_iff.mp small).2 U member
  have meets (n : ℕ) : ∃ i ≥ n, x i ∈ A := by
    obtain ⟨_,⟨i,after,rfl⟩,belongs⟩ := Filter.nonempty_of_mem
      (inter_mem (finer (image_mem_map (Ici_mem_atTop n))) hit)
    exact ⟨i,after,belongs⟩
  obtain ⟨i,_,first⟩ := meets 0
  obtain ⟨j,later,second⟩ := meets (i+1)
  exact apart (Nat.ne_of_lt later) (inside ⟨first,second⟩)
abbrev NoCauchyRefinementOfSeparatedTail := @p236_l12 -- 236:12-20

theorem problem_11_3_19 (failure : ¬ TotallyBounded (univ : Set X)) :
    ∃ V ∈ 𝓤 X, ∃ x : ℕ → X, Pairwise fun i j => Disjoint (ball (x i) V) (ball (x j) V) := by
  obtain ⟨U,member,_,x,apart⟩ := p236_l05 failure
  obtain ⟨V,known,symmetric,small⟩ := comp_symm_of_uniformity member
  exact ⟨V,known,x,fun i j different => disjoint_left.mpr fun y first second =>
    apart different (small ⟨y,first,symmetric second⟩)⟩
abbrev DisjointEntourageSections := @problem_11_3_19 -- 237:60-238:15 comp_symm_of_uniformity

theorem problem_11_3_22_a (bounded : Pseudocompact X) : TotallyBounded (univ : Set X) := by
  by_contra failure
  obtain ⟨U,member,x,apart⟩ := problem_11_3_19 failure
  obtain ⟨V,known,symmetric,small⟩ := comp_symm_of_uniformity member
  apply Chapter10.finiteOpenSequence (U := fun n => interior (ball (x n) V)) bounded _
    (fun _ => isOpen_interior) (fun n => ⟨x n,mem_interior_iff_mem_nhds.mpr (ball_mem_nhds _ known)⟩)
  intro y
  refine ⟨ball y V,ball_mem_nhds _ known,Set.Subsingleton.finite ?_⟩
  have contains {i : ℕ} (hit : (interior (ball (x i) V) ∩ ball y V).Nonempty) :
      y ∈ ball (x i) U := by
    obtain ⟨z,first,second⟩ := hit
    have close : z ∈ ball (x i) V := interior_subset first
    exact small ⟨z,close,symmetric second⟩
  exact fun i first j second => by
    by_contra different
    exact disjoint_left.mp (apart different) (contains first) (contains second)
abbrev PseudocompactUniformSpacePrecompact := @problem_11_3_22_a -- 238:24-27
theorem problem_11_3_20 [CountablyCompactSpace X] : TotallyBounded (univ : Set X) :=
  problem_11_3_22_a Chapter07.problem_7_1_114
abbrev CountablyCompactUniformSpacePrecompact := @problem_11_3_20 -- 238:16-17
theorem problem_11_3_21_a [CountablyCompactSpace X] [CompleteSpace X] : CompactSpace X :=
  theorem_11_3_7.mpr ⟨problem_11_3_20,inferInstance⟩
abbrev CountablyCompactAndComplete := @problem_11_3_21_a -- 238:18-20
theorem problem_11_3_21_b [countable : CountablyCompactSpace X] (noncompact : ¬ CompactSpace X)
    (v : UniformSpace X) (same : EquivalentUniformities u v) : ¬ @CompleteSpace X v := by
  have equal : u.toTopologicalSpace = v.toTopologicalSpace := same
  have transported : @CountablyCompactSpace X v.toTopologicalSpace := equal ▸ countable
  intro complete
  exact noncompact (equal.symm ▸ @problem_11_3_21_a X v transported complete)
abbrev CountablyCompactNoncompactHasNoCompleteUniformity := @problem_11_3_21_b -- 238:20-22
theorem problem_11_3_22_b [CompleteSpace X] (bounded : Pseudocompact X) : CompactSpace X :=
  theorem_11_3_7.mpr ⟨problem_11_3_22_a bounded,inferInstance⟩
abbrev CompletePseudocompactImpliesCompact := @problem_11_3_22_b -- 238:27-28
end

theorem problem_11_3_21_c [TopologicalSpace X] [T35Space X] [CountablyCompactSpace X]
    (real : Chapter08.Realcompact X) : CompactSpace X :=
  Chapter08.problem_8_6_1_pseudo real Chapter07.problem_7_1_114
abbrev CountablyCompactRealcompactImpliesCompact := @problem_11_3_21_c -- 238:22-23
theorem problem_11_3_18 {u v : UniformSpace X} (same : CauchyEquivalent u v) :
    @TotallyBounded X u univ ↔ @TotallyBounded X v univ := by
  rw [@theorem_11_3_6 X u,@theorem_11_3_6 X v]
  exact forall_congr' fun F => same F
abbrev CauchyEquivalentPrecompactness := @problem_11_3_18 -- 237:57-59

def p238_l51 [UniformSpace X] (B : Set (SetRel X X)) :=
  B ⊆ (𝓤 X).sets ∧ ∀ U ∈ 𝓤 X, ∃ F ⊆ B, F.Finite ∧ ⋂₀ F ⊆ U
abbrev UniformSubbase := @p238_l51 -- 238:51-53
theorem problem_11_3_107 [UniformSpace X] {B : Set (SetRel X X)} (basis : UniformSubbase B)
    {S : Set X} (covers : ∀ U ∈ B, finiteSmallCover S U) : TotallyBounded S := by
  apply theorem_11_3_5_i.mp
  intro U member
  obtain ⟨F,inside,finite,small⟩ := basis.2 U member
  suffices finiteSmallCover S (⋂₀ F) by
    obtain ⟨family,size,cover,controls⟩ := this
    exact ⟨family,size,cover,fun A hit => (controls A hit).trans small⟩
  clear small
  induction F, finite using Set.Finite.induction_on with
  | empty => exact ⟨{S},finite_singleton _,by simp,fun _ _ => by simp [SmallOfOrder,p233_l13]⟩
  | @insert V G _ _ previous =>
    obtain ⟨left,first,covered,control⟩ := covers V (inside (mem_insert _ _))
    obtain ⟨right,second,alsoCovered,alsoControl⟩ := previous ((subset_insert _ _).trans inside)
    refine ⟨(fun p : Set X × Set X => p.1 ∩ p.2) '' (left ×ˢ right),
      (first.prod second).image _,fun x hit => ?_,?_⟩
    · obtain ⟨A,a,here⟩ := mem_sUnion.mp (covered hit)
      obtain ⟨C,c,there⟩ := mem_sUnion.mp (alsoCovered hit)
      exact mem_sUnion.mpr ⟨A ∩ C,⟨(A,C),⟨a,c⟩,rfl⟩,here,there⟩
    · rintro _ ⟨⟨A,C⟩,⟨a,c⟩,rfl⟩ ⟨x,y⟩ ⟨⟨xa,xc⟩,ya,yc⟩
      rw [sInter_insert]
      exact ⟨control A a ⟨xa,ya⟩,alsoControl C c ⟨xc,yc⟩⟩
abbrev PrecompactnessBySubbasicSmallCovers := @problem_11_3_107 -- 238:53-58

theorem problem_11_4_122_a {ι : Type*} {Z : ι → Type*} [∀ i, UniformSpace (Z i)]
    (bounded : ∀ i, TotallyBounded (univ : Set (Z i))) :
    TotallyBounded (univ : Set (∀ i, Z i)) := by
  apply theorem_11_3_6.mpr
  intro F
  apply (cauchy_pi_iff' (l := (F : Filter (∀ i, Z i)))).mpr
  intro i
  exact theorem_11_3_6.mp (bounded i) (F.map fun x => x i)
abbrev PrecompactProduct := @problem_11_4_122_a -- 247:13-14 cauchy_pi_iff'
theorem problem_11_4_122_b {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, CompactSpace (Z i)] [∀ i, RegularSpace (Z i)] : CompactSpace (∀ i, Z i) := by
  letI : ∀ i, UniformSpace (Z i) := fun _ => uniformSpaceOfCompactR1
  exact theorem_11_3_7.mpr ⟨problem_11_4_122_a (fun _ => isCompact_univ.totallyBounded),
    problem_11_4_7⟩
abbrev UniformProofOfRegularTychonoff := @problem_11_4_122_b -- 247:14-16 uniformSpaceOfCompactR1
end Wilansky.TopologyForAnalysis.Chapter11
