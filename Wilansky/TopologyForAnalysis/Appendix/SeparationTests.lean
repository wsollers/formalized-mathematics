import Wilansky.TopologyForAnalysis.Appendix.DoubledLimit
import Wilansky.TopologyForAnalysis.Chapter06.NonnormalPowers
import Wilansky.TopologyForAnalysis.Chapter06.Suprema
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter08.LocalProperties
import Wilansky.TopologyForAnalysis.Chapter10.ClosedUnions
import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter12.GraphTopologies

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter05 Chapter06 Chapter08 Chapter10 Chapter12

variable {X ι : Type*} [TopologicalSpace X]

theorem p370_l70 [Uncountable ι] (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [∀ i, T1Space (spaces i)] (failure : ∀ i, ¬ CountablyCompactSpace (spaces i)) :
    ¬ NormalSpace (∀ i, spaces i) := by
  have copy (i : ι) : ∃ f : ℕ → spaces i, IsClosedEmbedding f := by
    obtain ⟨S,_,large,closed,discrete⟩ := Chapter07.problem_7_1_116_hint (failure i)
    let e := Set.Infinite.natEmbedding S large
    have embeds : IsClosedEmbedding (e : ℕ → S) :=
      .of_continuous_injective_isClosedMap continuous_of_discreteTopology e.injective
        (fun _ _ => isClosed_discrete _)
    exact ⟨_,closed.isClosedEmbedding_subtypeVal.comp embeds⟩
  choose f embeds using copy
  intro normal
  exact uncountablePowerNotNormal ι (IsClosedEmbedding.piMap embeds).normalSpace
abbrev UncountableProductOfNoncountablyCompactTOneSpacesNotNormal := @p370_l70

theorem p370_l85 [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) (normal : ∀ i, NormalSpace (pieces i)) : NormalSpace X :=
  normalSpaceOfLocallyFiniteClosedCover pieces closed (iUnion_eq_univ_iff.mp cover)
    (example_10_2_4_finite _) normal
abbrev NormalityOfFiniteClosedCover := @p370_l85

theorem p375_l43 [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) (regular : ∀ i, RegularSpace (pieces i)) : RegularSpace X :=
  regularSpaceOfLocallyFiniteClosedCover pieces closed (iUnion_eq_univ_iff.mp cover)
    (example_10_2_4_finite _) regular
abbrev RegularityOfFiniteClosedCover := @p375_l43

theorem p381_l53 :
    ∃ s t : TopologicalSpace (Multiplicative ℝ),
      @IsTopologicalGroup (Multiplicative ℝ) s _ ∧ @IsTopologicalGroup (Multiplicative ℝ) t _ ∧
      @MetrizableSpace (Multiplicative ℝ) s ∧ @MetrizableSpace (Multiplicative ℝ) t ∧
      ¬ @T2Space (Multiplicative ℝ) (s ⊔ t) := by
  obtain ⟨f,_,discontinuous⟩ := p273_l21
  let e : Multiplicative ℝ ≃* Multiplicative ℝ := f.toMultiplicative
  let s := (inferInstance : TopologicalSpace (Multiplicative ℝ))
  refine ⟨s,induced e s,inferInstance,topologicalGroup_induced e.toMonoidHom,inferInstance,
    @IsEmbedding.metrizableSpace _ _ (induced e s) s inferInstance e e.injective.isEmbedding_induced,
    fun separated => ?_⟩
  exact discontinuous (problem_12_2_122 e.toMonoidHom
    (closedGraphOfHausdorffCommonOpens e.toEquiv separated))
abbrev MetrizableGroupTopologiesWithNonHausdorffCommonOpens := p381_l53

theorem p375_l53 :
    ∃ s t : TopologicalSpace (Multiplicative ℝ),
      @MetrizableSpace (Multiplicative ℝ) s ∧ @MetrizableSpace (Multiplicative ℝ) t ∧
      ¬ @RegularSpace (Multiplicative ℝ) (s ⊔ t) := by
  obtain ⟨s,t,_,_,first,second,failure⟩ := p381_l53
  have points (u : TopologicalSpace (Multiplicative ℝ)) (metric : @MetrizableSpace _ u) :
      @T1Space _ u :=
    (@Chapter04.problem_4_1_2 _ u).2.2.1 (@t2Space_of_metrizableSpace _ u metric)
  refine ⟨s,t,first,second,?_⟩
  letI := s ⊔ t
  have closed := problem_6_2_105 (points s first) (points t second)
  intro regular
  exact failure (Chapter04.problem_4_1_2.2.1 (Chapter04.p068_l63.mpr ⟨regular,closed⟩))
abbrev MetrizableTopologiesWithNonregularCommonOpens := p375_l53

theorem p381_l94 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (e : E ≃ₗ[ℝ] F)
    (different : (inferInstance : TopologicalSpace E) ≠ induced e inferInstance) :
    ¬ @T2Space E (inferInstance ⊔ induced e inferInstance) := by
  intro separated
  have regular : Continuous e :=
    problem_12_4_126 e.toLinearMap (closedGraphOfHausdorffCommonOpens e.toEquiv separated)
  let f : E →L[ℝ] F := ⟨e.toLinearMap,regular⟩
  have homeo : IsHomeomorph e := problem_12_4_123 f e.bijective
  exact different homeo.isEmbedding.eq_induced
abbrev DistinctBanachTopologiesHaveNonHausdorffCommonOpens := @p381_l94

private inductive GridPoint
  | first
  | last
  | cell (row column : ℕ)

open GridPoint

-- The first end sees tails in the first n rows. The last sees all sufficiently late rows.
private def gridStage (n : ℕ) : TopologicalSpace GridPoint where
  IsOpen U := (first ∈ U → ∃ k, ∀ i < n, ∀ j ≥ k, cell i j ∈ U) ∧
    (last ∈ U → ∃ k, ∀ i ≥ k, ∀ j, cell i j ∈ U)
  isOpen_univ := ⟨fun _ => ⟨0,fun _ _ _ _ => trivial⟩,fun _ => ⟨0,fun _ _ _ => trivial⟩⟩
  isOpen_inter _ _ left right := by
    constructor
    · intro h
      obtain ⟨a,A⟩ := left.1 h.1
      obtain ⟨b,B⟩ := right.1 h.2
      exact ⟨max a b,fun i early j late =>
        ⟨A i early j (le_trans (le_max_left _ _) late),B i early j (le_trans (le_max_right _ _) late)⟩⟩
    · intro h
      obtain ⟨a,A⟩ := left.2 h.1
      obtain ⟨b,B⟩ := right.2 h.2
      exact ⟨max a b,fun i late j =>
        ⟨A i (le_trans (le_max_left _ _) late) j,B i (le_trans (le_max_right _ _) late) j⟩⟩
  isOpen_sUnion _ opened := by
    constructor
    · rintro ⟨U,member,hit⟩
      obtain ⟨k,tail⟩ := (opened U member).1 hit
      exact ⟨k,fun i h j l => subset_sUnion_of_mem member (tail i h j l)⟩
    · rintro ⟨U,member,hit⟩
      obtain ⟨k,tail⟩ := (opened U member).2 hit
      exact ⟨k,fun i h j => subset_sUnion_of_mem member (tail i h j)⟩

private def earlyRows (n : ℕ) : Set GridPoint
  | first => True
  | last => False
  | cell i _ => i < n

private theorem earlyClopen (n : ℕ) : @IsClopen GridPoint (gridStage n) (earlyRows n) := by
  letI := gridStage n
  refine ⟨isOpen_compl_iff.mp ?_,?_⟩
  · exact ⟨fun h => (h trivial).elim,fun _ => ⟨n,fun _ late _ => not_lt.mpr late⟩⟩
  · exact ⟨fun _ => ⟨0,fun _ early _ _ => early⟩,fun h => False.elim h⟩

private theorem gridHausdorff (n : ℕ) : @T2Space GridPoint (gridStage n) := by
  letI := gridStage n
  have single (i j : ℕ) : IsClopen {cell i j} := by
    refine ⟨isOpen_compl_iff.mp ?_,⟨by simp,by simp⟩⟩
    constructor
    · exact fun _ => ⟨j+1,fun r _ c late => by
        change cell r c ≠ cell i j
        intro same; cases same; omega⟩
    · exact fun _ => ⟨i+1,fun r late c => by
        change cell r c ≠ cell i j
        intro same; cases same; omega⟩
  constructor
  intro x y different
  have divide : ∃ V : Set GridPoint, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
    cases x with
    | cell i j => exact ⟨_,single i j,rfl,Ne.symm different⟩
    | first =>
      cases y with
      | first => exact (different rfl).elim
      | last => exact ⟨_,earlyClopen n,trivial,fun h => h⟩
      | cell i j => exact ⟨_,(single i j).compl,different,fun h => h rfl⟩
    | last =>
      cases y with
      | first => exact ⟨_,(earlyClopen n).compl,fun h => h,fun h => h trivial⟩
      | last => exact (different rfl).elim
      | cell i j => exact ⟨_,(single i j).compl,different,fun h => h rfl⟩
  obtain ⟨V,both,here,away⟩ := divide
  exact ⟨V,Vᶜ,both.2,both.1.isOpen_compl,here,away,disjoint_compl_right⟩

theorem p381_l78 : ∃ (X : Type) (stages : ℕ → TopologicalSpace X), StrictMono stages ∧
    (∀ n, @T2Space X (stages n)) ∧ ¬ @T2Space X (⨆ n, stages n) := by
  refine ⟨GridPoint,gridStage,?_,gridHausdorff,?_⟩
  · intro n m less
    apply lt_of_le_not_ge
    · intro U opened
      refine ⟨fun hit => ?_,opened.2⟩
      obtain ⟨k,tail⟩ := opened.1 hit
      exact ⟨k,fun i early => tail i (early.trans less)⟩
    · intro reverse
      have opened : IsOpen[gridStage m] (earlyRows n) := reverse _ (earlyClopen n).2
      obtain ⟨k,tail⟩ := opened.1 trivial
      exact lt_irrefl n (tail n less k le_rfl)
  · letI : TopologicalSpace GridPoint := ⨆ n, gridStage n
    intro separated
    obtain ⟨U,V,left,right,here,there,apart⟩ :=
      t2_separation (show first ≠ last by intro h; cases h)
    have openAt (n : ℕ) (W : Set GridPoint) (h : IsOpen W) : IsOpen[gridStage n] W :=
      (le_iSup gridStage n) W h
    obtain ⟨i,rows⟩ := (openAt 0 V right).2 there
    obtain ⟨j,tail⟩ := (openAt (i+1) U left).1 here
    exact disjoint_left.mp apart (tail i (Nat.lt_succ_self _) j le_rfl) (rows i le_rfl j)
abbrev DecreasingHausdorffSequenceWithNonHausdorffCommonOpens := p381_l78

theorem p382_l34 [FirstCountableTopology X] [T2Space X]
    (refineCountable : ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → univ ⊆ ⋃ n, U n →
      ∃ F : Set (Set X), RefinesCover F (range U) ∧ (∀ V ∈ F, IsOpen V) ∧
        LocallyFinite (Subtype.val : F → Set X)) : T3Space X := by
  refine @T3Space.mk X _ inferInstance (RegularSpace.of_exists_mem_nhds_isClosed_subset ?_)
  intro x U near
  obtain ⟨V,small,opened,hit⟩ := mem_nhds_iff.mp near
  obtain ⟨basis,_,around,refines⟩ := problem_3_1_7 (inferInstance : FirstCountableAt x)
  let cover : ℕ → Set X
    | 0 => V
    | n+1 => (closure (basis n))ᶜ
  have opens : ∀ n, IsOpen (cover n) := by
    rintro (_ | n)
    · exact opened
    · exact isClosed_closure.isOpen_compl
  have covers : univ ⊆ ⋃ n, cover n := by
    intro y _
    by_cases inside : y ∈ V
    · exact mem_iUnion.mpr ⟨0,inside⟩
    obtain ⟨A,B,openA,openB,here,there,apart⟩ := t2_separation
      (show x ≠ y from fun h => inside (h ▸ hit))
    obtain ⟨_,⟨n,rfl⟩,within⟩ := refines A (openA.mem_nhds here)
    refine mem_iUnion.mpr ⟨n+1,fun adherent => ?_⟩
    obtain ⟨_,inB,inA⟩ := mem_closure_iff.mp adherent B openB there
    exact disjoint_left.mp apart (within inA) inB
  obtain ⟨F,parents,openF,finite⟩ := refineCountable cover opens covers
  -- The members not contained in V cover its complement and their closures all miss x.
  let bad := {W : F | ¬ W.val ⊆ V}
  have localBad : LocallyFinite (fun W : bad => W.val.val) :=
    finite.comp_injective (Subtype.val_injective (p := fun W : F => ¬ W.val ⊆ V))
  let outside := ⋃ W : bad, W.val.val
  have misses : x ∉ closure outside := by
    unfold outside
    rw [theorem_10_2_2 localBad]
    intro h
    obtain ⟨W,adherent⟩ := mem_iUnion.mp h
    obtain ⟨_,⟨n,rfl⟩,within⟩ := parents.2.2 _ W.val.property
    cases n with
    | zero => exact W.property within
    | succ n =>
      obtain ⟨_,inBasis,inW⟩ := mem_closure_iff_nhds.mp adherent _ (around _ (mem_range_self n))
      exact within inW (subset_closure inBasis)
  have openOutside : IsOpen outside := isOpen_iUnion fun W => openF _ W.val.property
  refine ⟨outsideᶜ,mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds misses)
    (compl_subset_compl.mpr subset_closure),openOutside.isClosed_compl,fun y away => ?_⟩
  obtain ⟨W,member,inW⟩ := mem_sUnion.mp (show y ∈ ⋃₀ F by rw [parents.1]; trivial)
  apply small
  by_contra absent
  exact away (mem_iUnion.mpr ⟨⟨⟨W,member⟩,fun sub => absent (sub inW)⟩,inW⟩)
abbrev FirstCountableCountablyParacompactHausdorffIsRegular := @p382_l34

def CompactFrontierBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsCompact (frontier V)

theorem p382_l38 [T2Space X]
    (basis : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsCompact (frontier V)) : T3Space X := by
  refine @T3Space.mk X _ inferInstance (RegularSpace.of_exists_mem_nhds_isClosed_subset ?_)
  intro x U near
  obtain ⟨V,around,inside,compact⟩ := basis x U near
  have outside : x ∉ frontier V := fun h => h.2 (mem_interior_iff_mem_nhds.mpr around)
  obtain ⟨A,B,openA,openB,contains,covers,apart⟩ := theorem_5_4_6_a compact outside
  refine ⟨closure V ∩ Bᶜ,inter_mem (mem_of_superset around subset_closure)
    (mem_of_superset (openA.mem_nhds (contains rfl)) (fun _ hit => disjoint_left.mp apart hit)),
    isClosed_closure.inter openB.isClosed_compl,fun y h => inside (interior_subset ?_)⟩
  by_contra missed
  exact h.2 (covers ⟨h.1,missed⟩)
abbrev CompactFrontierBasisInHausdorffSpaceGivesRegularity := @p382_l38

theorem p385_l49_counterexample : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TotallyDisconnectedSpace Y ∧ CompactFrontierBasis Y ∧ ¬ ZeroDimensional Y := by
  letI := DuplicatedPointTopology tip
  haveI : CompactSpace ↥ReciprocalSpace := isCompact_iff_compactSpace.mp
    reciprocalLimit.isCompact_insert_range
  refine ⟨Option ↥ReciprocalSpace,inferInstance,p381_l61.1,?_,p387_l43⟩
  intro x U near
  obtain ⟨W,around,small,compact⟩ :=
    (problem_8_1_126_duplicate tip example_5_2_6.2).2.2 x U near
  exact ⟨interior W,isOpen_interior,mem_interior_iff_mem_nhds.mpr around,
    interior_subset.trans small,compact.of_isClosed_subset isClosed_frontier
      (fun _ h => closure_mono interior_subset h.1)⟩
abbrev DoubledLimitHasCompactFrontiersButNoClopenBasis := p385_l49_counterexample

-- `[TotallySeparatedSpace X]` added because of Errata Wilansky-110.
theorem p385_l49_corrected [TotallySeparatedSpace X] (basis : CompactFrontierBasis X) :
    ZeroDimensional X := by
  refine clopenLocalTest.mpr fun x U member source => ?_
  have near := source.mem_nhds member
  obtain ⟨V,opened,hit,inside,compact⟩ := basis x U near
  have outside (y : X) (hy : y ∈ frontier V) : ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ y ∉ C := by
    have different : x ≠ y := by
      rintro rfl
      exact hy.2 (opened.interior_eq.symm ▸ hit)
    exact exists_isClopen_of_totally_separated different
  choose! C clopen has misses using outside
  obtain ⟨T,sub,cover⟩ := compact.elim_nhds_subcover (fun y => (C y)ᶜ)
    (fun y hy => (clopen y hy).compl.isOpen.mem_nhds (misses y hy))
  have both : IsClopen (⋂ y ∈ T, C y) := isClopen_biInter_finset fun y hy => clopen y (sub y hy)
  have equal : V ∩ ⋂ y ∈ T, C y = closure V ∩ ⋂ y ∈ T, C y := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) fun y hy => ⟨?_,hy.2⟩
    by_contra missing
    obtain ⟨t,ht,away⟩ := mem_iUnion₂.mp (cover ⟨hy.1,fun h => missing (interior_subset h)⟩)
    exact away (mem_iInter₂.mp hy.2 t ht)
  exact ⟨V ∩ ⋂ y ∈ T, C y,⟨equal ▸ isClosed_closure.inter both.isClosed,opened.inter both.isOpen⟩,
    ⟨hit,mem_iInter₂.mpr fun y hy => has y (sub y hy)⟩,inter_subset_left.trans inside⟩
abbrev ClopenSeparatedPointsAndCompactFrontiersGiveClopenBasis := @p385_l49_corrected

end Wilansky.TopologyForAnalysis.Appendix
