import Wilansky.TopologyForAnalysis.Chapter04.ZeroSets
import Wilansky.TopologyForAnalysis.Chapter07.SequentialProducts
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter06 Chapter07 Chapter10
variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem noEscape (test : ∀ (f : C(X,ℝ)) (x : ℕ → X),
    (∀ n : ℕ, (n : ℝ) < f (x n)) → False) : Pseudocompact X := by
  by_contra failure
  obtain ⟨f,unbounded⟩ := p212_l45 failure
  choose x high using fun n : ℕ => unbounded n
  exact test f x high

theorem p359_l36 [T35Space X] (bounded : Pseudocompact X)
    (refineCountable : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → univ ⊆ ⋃ n, U n →
      ∃ F : Set (Set X), RefinesCover F (range U) ∧ (∀ V ∈ F, IsOpen V) ∧
        LocallyFinite (Subtype.val : F → Set X)) : CountablyCompactSpace X := by
  classical
  apply isCountablyCompact_univ_iff.mp
  apply isCountablyCompact_iff_countable_open_cover.mpr
  intro U opened covers
  obtain ⟨F,refines,openF,localF⟩ := refineCountable U opened covers
  have small : F.Finite := by
    by_contra infinite
    let select := Set.Infinite.natEmbedding _ (Set.Infinite.sdiff infinite (finite_singleton ∅))
    let sample := fun n => (⟨(select n).val,(select n).property.1⟩ : F)
    have distinct : Function.Injective sample :=
      fun _ _ same => select.injective (Subtype.ext (congrArg (fun V : F => V.val) same))
    exact finiteOpenSequence bounded (localF.comp_injective distinct)
      (fun n => openF _ (sample n).property)
      (fun n => nonempty_iff_ne_empty.mpr (select n).property.2)
  have parent (V : F) : ∃ n, V.val ⊆ U n := by
    obtain ⟨_,⟨n,rfl⟩,inside⟩ := refines.2.2 _ V.property
    exact ⟨n,inside⟩
  choose index inside using parent
  letI : Fintype F := small.fintype
  refine ⟨Finset.univ.image index,fun x _ => ?_⟩
  obtain ⟨V,member,hit⟩ := mem_sUnion.mp (show x ∈ ⋃₀ F by rw [refines.1]; trivial)
  let v : F := ⟨V,member⟩
  exact mem_iUnion₂.mpr ⟨index v,Finset.mem_image_of_mem index (Finset.mem_univ v),inside v hit⟩
abbrev CountablyParacompactPseudocompactTychonoffIsCountablyCompact := @p359_l36

theorem p372_l34 [CompactSpace Y] (bounded : Pseudocompact X) : Pseudocompact (X × Y) := by
  intro f
  let size : C(X,ℝ) := ⟨fun x => ‖f.curry x‖,f.curry.continuous.norm⟩
  obtain ⟨b,upper⟩ := (bounded size).1
  constructor
  · refine ⟨b,?_⟩
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ((f.curry x).apply_le_norm y).trans (upper (mem_range_self x))
  · refine ⟨-b,?_⟩
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (neg_le_neg (show ‖f.curry x‖ ≤ b from upper (mem_range_self x))).trans
      ((f.curry x).neg_norm_le_apply y)
abbrev PseudocompactTimesCompact := @p372_l34

private theorem compactSliceBound (bounded : Pseudocompact X) (f : C(X × Y,ℝ))
    {K : Set Y} (compact : IsCompact K) : ∃ b : ℝ, ∀ x, ∀ y ∈ K, f (x,y) ≤ b := by
  letI := isCompact_iff_compactSpace.mp compact
  let slice : C(X × K,ℝ) := ⟨fun p => f (p.1,p.2.val),
    f.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨b,upper⟩ := (p372_l34 bounded slice).1
  exact ⟨b,fun x y hit => upper (mem_range_self (f := slice) (x,⟨y,hit⟩))⟩

theorem p372_l36 [SeqCompactSpace Y] (bounded : Pseudocompact X) :
    Pseudocompact (X × Y) := by
  apply noEscape
  intro f points high
  obtain ⟨y,indices,increasing,limit⟩ := SeqCompactSpace.tendsto_subseq (fun n => (points n).2)
  obtain ⟨b,upper⟩ := compactSliceBound bounded f limit.isCompact_insert_range
  obtain ⟨n,large⟩ := exists_nat_gt b
  have later : (n : ℝ) ≤ indices n := by exact_mod_cast increasing.id_le n
  exact ((large.trans_le later).trans (high (indices n))).not_ge
    (upper (points (indices n)).1 (points (indices n)).2 (.inr (mem_range_self n)))
abbrev PseudocompactTimesSequentiallyCompact := @p372_l36

private theorem pseudoTimesK [CompactlyCoherentSpace Y] (left : Pseudocompact X)
    (right : Pseudocompact Y) : Pseudocompact (X × Y) := by
  apply noEscape
  intro f points high
  -- On a compact test set the slice bound kills the entire tail of this sum.
  let term := fun (n : ℕ) (y : Y) => max (f ((points (2*n)).1,y) - (n : ℝ)) 0
  let total := fun y => ∑ᶠ n, term n y
  have truncation (K : Set Y) (compact : IsCompact K) :
      ∃ N, ∀ y ∈ K, Function.support (fun n => term n y) ⊆ (Finset.range N : Set ℕ) := by
    obtain ⟨b,upper⟩ := compactSliceBound left f compact
    obtain ⟨N,large⟩ := exists_nat_gt b
    refine ⟨N,fun y hit n active => Finset.mem_range.mpr ?_⟩
    by_contra! late
    have le : (N : ℝ) ≤ n := by exact_mod_cast late
    exact active (max_eq_right (sub_nonpos.mpr
      ((upper (points (2*n)).1 y hit).trans (large.le.trans le))))
  have regular : Continuous total := by
    apply CompactlyCoherentSpace.isCoherentWith.continuous_iff.mpr
    intro K compact
    obtain ⟨N,cut⟩ := truncation K compact
    have partialSum : Continuous (fun y => ∑ n ∈ Finset.range N, term n y) :=
      continuous_finsetSum _ fun n _ =>
        ((f.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).max
          continuous_const
    exact partialSum.continuousOn.congr fun y hit =>
      finsum_eq_sum_of_support_subset _ (cut y hit)
  obtain ⟨b,upper⟩ := (right ⟨total,regular⟩).1
  obtain ⟨n,large⟩ := exists_nat_gt b
  let y := (points (2*n)).2
  obtain ⟨N,cut⟩ := truncation {y} isCompact_singleton
  have lower : term n y ≤ total y :=
    single_le_finsum n ((Finset.range N).finite_toSet.subset (cut y rfl))
      (fun _ => le_max_right _ _)
  have peak : f (points (2*n)) - (n : ℝ) ≤ b :=
    (le_max_left _ _).trans (lower.trans (upper (mem_range_self y)))
  have growth := high (2*n)
  push_cast at growth
  linarith

theorem p372_l37 [CompactlyCoherentSpace X] [T35Space Y] (left : Pseudocompact X)
    (right : Pseudocompact Y) : Pseudocompact (X × Y) :=
  problem_4_2_104 (pseudoTimesK right left) continuous_swap
    (fun p => ⟨p.swap,Prod.swap_swap p⟩)
abbrev PseudocompactKSpaceTimesPseudocompactTychonoff := @p372_l37

theorem p372_l40 [SequentialSpace Y] (left : Pseudocompact X) (right : Pseudocompact Y) :
    Pseudocompact (X × Y) := pseudoTimesK left right
abbrev PseudocompactTimesPseudocompactSequential := @p372_l40

theorem p373_l14 [T35Space X] (meet : ∀ A B : Set X,
    IsContinuousZeroSet A → IsContinuousZeroSet B → ¬ Pseudocompact A →
      ¬ Pseudocompact B → (A ∩ B).Nonempty) : Pseudocompact X := by
  apply noEscape
  intro f x high
  have escapes : Tendsto (fun n => f (x n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (high n).le) tendsto_natCast_atTop_atTop
  obtain ⟨indices,increasing,ordered⟩ := strictMono_subseq_of_tendsto_atTop escapes
  let values := (fun n => f (x n)) ∘ indices
  let fiber := fun (s : ℕ → ℕ) => f ⁻¹' range (values ∘ s)
  have split (s : ℕ → ℕ) (rises : StrictMono s) :
      IsContinuousZeroSet (fiber s) ∧ ¬ Pseudocompact (fiber s) := by
    have grows : Tendsto (values ∘ s) atTop atTop :=
      (escapes.comp increasing.tendsto_atTop).comp rises.tendsto_atTop
    have closed : IsClosed (range (values ∘ s)) := isClosed_range_of_not_tendsto
      fun a _ sub => not_tendsto_nhds_of_tendsto_atTop (grows.comp sub.tendsto_atTop) a
    obtain ⟨g,zero⟩ := problem_4_3_107 closed
    refine ⟨⟨g.comp f,by unfold fiber; rw [zero] <;> rfl⟩,fun bounded => ?_⟩
    let restrict : C(↥(fiber s),ℝ) := ⟨fun z => f z.val,f.continuous.comp continuous_subtype_val⟩
    obtain ⟨b,upper⟩ := (bounded restrict).1
    obtain ⟨n,large⟩ := (grows.eventually (eventually_gt_atTop b)).exists
    exact large.not_ge (upper (mem_range_self
      (⟨x (indices (s n)),show f (x (indices (s n))) ∈ range (values ∘ s) from
        mem_range_self n⟩ : fiber s)))
  have double : StrictMono (fun n : ℕ => 2*n) :=
    fun _ _ lt => Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2)
  obtain ⟨even,unboundedEven⟩ := split (fun n => 2*n) double
  obtain ⟨odd,unboundedOdd⟩ := split (fun n => 2*n+1)
    (fun _ _ lt => Nat.succ_lt_succ (double lt))
  obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩⟩ := meet _ _ even odd unboundedEven unboundedOdd
  have impossible : 2*i = 2*j+1 := ordered.injective (hi.trans hj.symm)
  omega
abbrev IntersectingNonpseudocompactZeroSetsForcePseudocompactness := @p373_l14

variable {A : I → Type*} [∀ i, TopologicalSpace (A i)]

theorem p373_l24 (small : ∀ S : Set I, S.Countable → Pseudocompact (∀ i : S, A i.val)) :
    Pseudocompact (∀ i, A i) := by
  classical
  apply noEscape
  intro f x high
  let base := x 0
  have modify (n : ℕ) : ∃ y, (n : ℝ) < f y ∧ {i | y i ≠ base i}.Finite :=
    problem_6_4_109 base (U := {z | (n : ℝ) < f z})
      (isOpen_lt continuous_const f.continuous) ⟨x n,high n⟩
  choose y large finite using modify
  let S := ⋃ n, {i | y n i ≠ base i}
  have countable : S.Countable := countable_iUnion fun n => (finite n).countable
  let extend : (∀ i : S, A i.val) → ∀ i, A i :=
    fun z i => if h : i ∈ S then z ⟨i,h⟩ else base i
  have regular : Continuous extend := by
    apply continuous_pi
    intro i
    unfold extend
    split <;> first | exact continuous_const | exact continuous_apply _
  have recovers (n : ℕ) : extend (fun i => y n i.val) = y n := by
    funext i
    by_cases hit : i ∈ S
    · simp [extend,hit]
    · have same : y n i = base i := by
        by_contra different
        exact hit (mem_iUnion.mpr ⟨n,different⟩)
      simp [extend,hit,same]
  obtain ⟨b,upper⟩ := (small S countable (f.comp ⟨extend,regular⟩)).1
  obtain ⟨n,above⟩ := exists_nat_gt b
  exact (above.trans (large n)).not_ge
    (upper ⟨fun i => y n i.val,congrArg f (recovers n)⟩)
abbrev PseudocompactnessFromCountableSubproducts := @p373_l24

theorem p372_l30 [∀ i, SeqCompactSpace (A i)] : Pseudocompact (∀ i, A i) := by
  apply p373_l24
  intro S small
  letI : Countable S := small
  letI : SeqCompactSpace (∀ i : S, A i.val) := theorem_7_4_2 (spaces := fun i : S => A i.val)
  exact problem_7_1_114
abbrev SequentiallyCompactFactorsGivePseudocompactProduct := @p372_l30

-- Without T₁, two point closures may meet. Specialize the starting point
-- successively into each compatible closure; a subsequential limit keeps every choice.
private theorem refinePoint [SeqCompactSpace X] (x : ℕ → X) (a : X) :
    ∃ y, a ⤳ y ∧ ∀ n z, y ⤳ z → x n ⤳ z → x n ⤳ y := by
  have step (n : ℕ) (b : X) : ∃ c, b ⤳ c ∧ ((∃ z, b ⤳ z ∧ x n ⤳ z) → x n ⤳ c) := by
    by_cases possible : ∃ z, b ⤳ z ∧ x n ⤳ z
    · obtain ⟨z,hb,hx⟩ := possible
      exact ⟨z,hb,fun _ => hx⟩
    exact ⟨b,specializes_rfl,fun h => (possible h).elim⟩
  choose next below accepts using step
  let chain : ℕ → X := Nat.rec a next
  have descends (i j : ℕ) (le : i ≤ j) : chain i ⤳ chain j := by
    induction j, le using Nat.le_induction with
    | base => exact specializes_rfl
    | succ j _ previous => exact previous.trans (below j (chain j))
  obtain ⟨y,indices,increasing,limit⟩ := SeqCompactSpace.tendsto_subseq chain
  have retained (i : ℕ) : chain i ⤳ y := by
    apply specializes_iff_mem_closure.mpr
    apply isClosed_closure.mem_of_tendsto limit
    exact (increasing.tendsto_atTop.eventually (eventually_ge_atTop i)).mono fun j later =>
      specializes_iff_mem_closure.mp (descends i (indices j) later)
  refine ⟨y,retained 0,fun n z hy hx => ?_⟩
  exact (accepts n (chain n) ⟨z,(retained n).trans hy,hx⟩).trans (retained (n+1))

private theorem noClosedSequence [NormalSpace X] (bounded : Pseudocompact X)
    (F : ℕ → Set X) (closed : ∀ n, IsClosed (F n)) (inhabited : ∀ n, (F n).Nonempty)
    (finite : LocallyFinite F) (apart : ∀ i j, i ≠ j → Disjoint (F i) (F j)) : False := by
  classical
  let label := fun x => if h : ∃ n, x ∈ F n then (h.choose : ℝ) else 0
  have value (n : ℕ) (x : X) (hit : x ∈ F n) : label x = (n : ℝ) := by
    have h : ∃ j, x ∈ F j := ⟨n,hit⟩
    have same : h.choose = n := by
      by_contra different
      exact disjoint_left.mp (apart _ _ different) h.choose_spec hit
    unfold label
    rw [dif_pos h,same]
  have regular : ContinuousOn label (⋃ n, F n) :=
    finite.continuousOn_iUnion closed fun n =>
      (continuousOn_const (c := (n : ℝ))).congr fun x hit => value n x hit
  have restricted := Chapter08.problem_8_6_112_b (corollary_10_2_1 finite closed)
    (Chapter08.problem_8_6_112_a bounded _)
  let f : C(↥(⋃ n, F n),ℝ) := ⟨_,regular.restrict⟩
  obtain ⟨b,upper⟩ := (restricted f).1
  obtain ⟨n,large⟩ := exists_nat_gt b
  obtain ⟨x,hit⟩ := inhabited n
  exact large.not_ge (upper ⟨⟨x,mem_iUnion.mpr ⟨n,hit⟩⟩,value n x hit⟩)

theorem p359_l66 [∀ i, SeqCompactSpace (A i)] [NormalSpace (∀ i, A i)] :
    CountablyCompactSpace (∀ i, A i) := by
  apply theorem_7_1_2_ii.mpr
  intro x
  by_contra noCluster
  have singles : LocallyFinite (fun n => ({x n} : Set (∀ i, A i))) := by
    apply (p210_l26 _).mpr
    intro z accumulates
    apply noCluster
    refine ⟨z,(lemma_7_1_1 x).mpr fun U near => ?_⟩
    rw [← Nat.cofinite_eq_atTop,frequently_cofinite_iff_infinite]
    exact (accumulates U near).mono (by rintro n ⟨_,rfl,hit⟩; exact hit)
  have finite := lemma_10_2_1 singles
  choose y specializes accepts using fun n i => refinePoint (fun m => x m i) (x n i)
  let F := fun n => closure ({y n} : Set (∀ i, A i))
  have inside (n : ℕ) : F n ⊆ closure {x n} :=
    specializes_iff_closure_subset.mp (specializes_pi.mpr (specializes n))
  -- A meeting with the mth closure forces the nth refined point itself
  -- into the original mth closure. Only finitely many m can do that.
  have avoid (S : Set ℕ) (small : S.Finite) : ∃ m, ∀ n ∈ S, Disjoint (F n) (F m) := by
    obtain ⟨m,missing⟩ := (small.biUnion fun n _ => finite.point_finite (y n)).exists_notMem
    refine ⟨m,fun n member => disjoint_left.mpr fun z hn hm => missing ?_⟩
    have first := specializes_pi.mp (show y n ⤳ z from specializes_iff_mem_closure.mpr hn)
    have second := specializes_pi.mp (specializes_iff_mem_closure.mpr (inside m hm))
    exact mem_iUnion₂.mpr ⟨n,member,specializes_iff_mem_closure.mp
      (specializes_pi.mpr fun i => accepts n i m (z i) (first i) (second i))⟩
  obtain ⟨pick,disjoint⟩ := seq_of_forall_finite_exists
    (P := fun m S => ∀ n ∈ S, Disjoint (F n) (F m)) avoid
  have apart (i j : ℕ) (different : i ≠ j) : Disjoint (F (pick i)) (F (pick j)) := by
    rcases lt_or_gt_of_ne different with lt | gt
    · exact disjoint j _ ⟨i,lt,rfl⟩
    · exact (disjoint i _ ⟨j,gt,rfl⟩).symm
  have hit (n : ℕ) : y n ∈ F n := subset_closure rfl
  have injective : Function.Injective pick := by
    intro i j same
    by_contra different
    exact disjoint_left.mp (apart i j different) (hit (pick i)) (by rw [same]; exact hit _)
  exact noClosedSequence p372_l30 (F ∘ pick) (fun _ => isClosed_closure)
    (fun i => ⟨_,hit (pick i)⟩) ((finite.subset inside).comp_injective injective) apart
abbrev NormalProductOfSequentiallyCompactSpacesIsCountablyCompact := @p359_l66

end Wilansky.TopologyForAnalysis.Appendix
