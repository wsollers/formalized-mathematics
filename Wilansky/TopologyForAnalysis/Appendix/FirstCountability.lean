import Wilansky.TopologyForAnalysis.Chapter03.Fan
import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter08.Rows
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Mathlib.LinearAlgebra.Countable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter03 Chapter06 Chapter08 Chapter12
open scoped OnePoint

variable {X : Type*} [TopologicalSpace X]

theorem p362_l20 [RegularSpace X] (points : ∀ x : X, IsGδ ({x} : Set X))
    (locality : ∀ x : X, ∃ K ∈ 𝓝 x, IsCountablyCompact K) : FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨K,near,compact⟩ := locality x
  obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp (points x)
  have all : x ∈ ⋂ n, U n := by rw [← equal]; exact rfl
  choose F around closed smaller using fun n => exists_mem_nhds_isClosed_subset
    ((opened n).mem_nhds (mem_iInter.mp all n))
  have fixed : (⋂ n, F n) ⊆ {x} := (iInter_mono smaller).trans equal.ge
  let basis := fun J : Finset ℕ => K ∩ ⋂ n ∈ J, F n
  apply (p047_l27 x).mpr
  refine ⟨_,countable_range basis,?_,?_⟩
  · rintro _ ⟨J,rfl⟩
    exact inter_mem near ((biInter_finset_mem J).mpr fun n _ => around n)
  intro V neighborhood
  -- Keep the cover countable by putting the same open neighborhood into each member.
  have cover : K ⊆ ⋃ n, interior V ∪ (F n)ᶜ := by
    intro y _
    by_cases inside : y ∈ ⋂ n, F n
    · have same : y = x := fixed inside
      exact mem_iUnion.mpr ⟨0,Or.inl (same.symm ▸ mem_interior_iff_mem_nhds.mpr neighborhood)⟩
    rw [mem_iInter,not_forall] at inside
    obtain ⟨n,miss⟩ := inside
    exact mem_iUnion.mpr ⟨n,Or.inr miss⟩
  obtain ⟨J,finiteCover⟩ := compact.elim_finite_subcover
    (fun n => isOpen_interior.union (closed n).isOpen_compl) cover
  refine ⟨_,mem_range_self (f := basis) J,fun y hit => ?_⟩
  obtain ⟨n,member,inside⟩ := mem_iUnion₂.mp (finiteCover hit.1)
  exact interior_subset (inside.resolve_right fun miss => miss (mem_iInter₂.mp hit.2 n member))
abbrev CountablyCompactNeighborhoodsAndGDeltaPointsGiveFirstCountability := @p362_l20

theorem p362_l14 [T3Space X] [CountablyCompactSpace X]
    (closed : ∀ F : Set X, IsClosed F → IsGδ F) : FirstCountableTopology X :=
  p362_l20 (fun _ => closed _ isClosed_singleton)
    (fun _ => ⟨univ,univ_mem,CountablyCompactSpace.isCountablyCompact_univ⟩)
abbrev CountablyCompactTThreeWithClosedGDeltaSetsFirstCountable := @p362_l14

theorem p362_l56 : FirstCountableTopology Rows ∧
    ∃ t : TopologicalSpace (Option (ℕ × ℕ)), letI := t
    ∃ q : Rows → Option (ℕ × ℕ), Continuous q ∧ IsClosedMap q ∧ Function.Surjective q ∧
      ¬ FirstCountableTopology (Option (ℕ × ℕ)) := by
  haveI := problem_8_1_208.1
  let leaf := fun i n : ℕ => some (i,n)
  let blocks := fun i => range (leaf i)
  letI := BlockFan none blocks
  let q := fun p : Rows => p.2.elim none (leaf p.1)
  have injective (i : ℕ) : Function.Injective (leaf i) :=
    fun _ _ same => congrArg Prod.snd (Option.some.inj same)
  refine ⟨inferInstance,BlockFan none blocks,q,continuous_def.mpr ?_,?_,?_,?_⟩
  · intro U opened
    apply (openRows _).mpr
    intro i hit
    obtain ⟨N,bound⟩ := ((opened hit i).preimage (injective i).injOn).bddAbove
    refine ⟨N+1,fun n later => ?_⟩
    by_contra missing
    exact (Nat.not_succ_le_self N) (later.trans (bound
      (show n ∈ leaf i ⁻¹' (blocks i \ U) from ⟨mem_range_self (f := leaf i) n,missing⟩)))
  · intro F closed
    apply isOpen_compl_iff.mp
    intro outside i
    have missing : (i,∞) ∈ Fᶜ := fun hit => outside ⟨(i,∞),hit,rfl⟩
    obtain ⟨N,tail⟩ := (openRows _).mp closed.isOpen_compl i missing
    apply ((finite_Iio N).image (leaf i)).subset
    rintro _ ⟨⟨n,rfl⟩,present⟩
    refine ⟨n,mem_Iio.mpr (lt_of_not_ge fun later => ?_),rfl⟩
    obtain ⟨⟨j,p⟩,hit,same⟩ := not_not.mp present
    induction p using OnePoint.rec with
    | infty => exact (Option.noConfusion (show none = some (i,n) from same))
    | coe m =>
      have equal : (j,m) = (i,n) := Option.some.inj same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact tail _ later hit
  · rintro (_ | ⟨i,n⟩)
    · exact ⟨(0,∞),rfl⟩
    · exact ⟨(i,↑n),rfl⟩
  · intro first
    refine problem_3_1_208_b none blocks (fun i => infinite_range_of_injective (injective i))
      ?_ (by simp [blocks,leaf]) (first.nhds_generated_countable none)
    intro i j different
    apply disjoint_left.mpr
    rintro _ ⟨m,rfl⟩ ⟨n,same⟩
    exact different (congrArg Prod.fst (Option.some.inj same)).symm
abbrev CollapsingRowLimitsLosesFirstCountability := p362_l56

theorem p362_l67 : FirstCountableTopology Rows ∧
    ∃ t : TopologicalSpace (Option (ℕ × ℕ)), letI := t
    ∃ q : Rows → Option (ℕ × ℕ), IsQuotientMap q ∧ ¬ FirstCountableTopology (Option (ℕ × ℕ)) := by
  obtain ⟨first,t,q,regular,closed,onto,failure⟩ := p362_l56
  letI := t
  exact ⟨first,t,q,theorem_6_5_2 regular closed onto,failure⟩
abbrev FirstCountableSpaceWithNonFirstCountableQuotient := p362_l67

theorem p362_l73 :
    let coordinates := fun i : ℝ => WeakBy (Function.eval i : (ℝ → ℝ) → ℝ)
    (∀ i, @FirstCountableTopology (ℝ → ℝ) (coordinates i)) ∧
      ¬ @FirstCountableTopology (ℝ → ℝ) (⨅ i, coordinates i) := by
  refine ⟨fun i => firstCountableTopology_induced (ℝ → ℝ) ℝ
    (Function.eval i : (ℝ → ℝ) → ℝ),?_⟩
  change ¬ FirstCountableTopology (ℝ → ℝ)
  intro first
  exact p111_l16.2 (problem_6_4_6_b (A := fun _ : ℝ => ℝ))
abbrev JoinOfFirstCountableCoordinateTopologiesNeedNotBeFirstCountable := p362_l73

theorem p362_l46 : ∃ H : Submodule ℤ (ℝ → ℝ), Countable H ∧ Infinite H ∧
    T2Space H ∧ IsTopologicalAddGroup H ∧ ¬ FirstCountableTopology H := by
  haveI := problem_12_1_122.2.2.1
  let sample := denseSeq (ℝ → ℝ)
  let H := Submodule.span ℤ (range sample)
  have dense : DenseRange (Subtype.val : H → ℝ → ℝ) := by
    refine Dense.mono ?_ (denseRange_denseSeq (ℝ → ℝ))
    exact fun f hit => ⟨⟨f,Submodule.subset_span hit⟩,rfl⟩
  refine ⟨H,inferInstance,?_,inferInstance,inferInstance,fun first => ?_⟩
  · constructor
    intro finite
    have small := finite_range (Subtype.val : H → ℝ → ℝ)
    exact (infinite_univ (α := ℝ → ℝ)) (small.subset fun x _ =>
      small.isClosed.closure_subset (dense x))
  obtain ⟨B,few,basis⟩ := (p047_l27 (0 : H)).mp (first.nhds_generated_countable _)
  haveI : (𝓝 (0 : ℝ → ℝ)).IsCountablyGenerated :=
    (p047_l27 (0 : ℝ → ℝ)).mpr
      ⟨_,few.image _,transferCharacter (e := Subtype.val) IsEmbedding.subtypeVal dense basis⟩
  haveI : FirstCountableTopology (ℝ → ℝ) :=
    ⟨fun x => by rw [← map_add_left_nhds_zero x]; infer_instance⟩
  exact p362_l73.2 ‹FirstCountableTopology (ℝ → ℝ)›
abbrev CountableDenseIntegerSpanNotFirstCountable := p362_l46

theorem p378_l49 : ∃ H : Submodule ℤ (ℝ → ℝ), Countable H ∧ Infinite H ∧
    T2Space H ∧ IsTopologicalAddGroup H ∧ ¬ PseudoMetrizableSpace H := by
  obtain ⟨H,few,many,separated,group,failure⟩ := p362_l46
  exact ⟨H,few,many,separated,group,fun metric => failure inferInstance⟩
abbrev CountablyInfiniteHausdorffGroupNotSemimetrizable := p378_l49

end Wilansky.TopologyForAnalysis.Appendix
