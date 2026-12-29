import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Wilansky.TopologyForAnalysis.Chapter08.Comparison
import Wilansky.TopologyForAnalysis.Chapter08.Oscillation
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Mathlib.Topology.Piecewise

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter04 Chapter05 Chapter06 Chapter08 Chapter10
variable {X : Type*} [TopologicalSpace X] [T35Space X]

-- A separation of the trace cannot meet again inside the open set in βX.
-- At a putative meeting point, cut off one side by a bump peaking there.
private theorem connectedBetaTrace {U : Set (Beta X)} (opened : IsOpen U)
    (connected : IsPreconnected U) : IsPreconnected (eta ⁻¹' U) := by
  classical
  intro P Q openP openQ cover left right
  by_contra apart
  let A := (eta ⁻¹' U) ∩ P
  let B := (eta ⁻¹' U) ∩ Q
  have openA : IsOpen A := (opened.preimage etaContinuous).inter openP
  have openB : IsOpen B := (opened.preimage etaContinuous).inter openQ
  have disjoint : Disjoint A B :=
    disjoint_left.mpr fun x a b => apart ⟨x,a.1,a.2,b.2⟩
  have covered : U ⊆ closure (eta '' A) ∪ closure (eta '' B) := by
    rw [← closure_union]
    intro z hit
    refine closure_mono (s := U ∩ range eta) ?_ (opened.inter_closure ⟨hit,etaDense z⟩)
    rintro _ ⟨member,x,rfl⟩
    exact (cover (show x ∈ eta ⁻¹' U from member)).elim (fun p => .inl ⟨x,⟨member,p⟩,rfl⟩)
      (fun q => .inr ⟨x,⟨member,q⟩,rfl⟩)
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  obtain ⟨z,inside,first,second⟩ := isPreconnected_closed_iff.mp connected _ _
    isClosed_closure isClosed_closure covered
    ⟨eta x,hx.1,subset_closure (mem_image_of_mem _ hx)⟩
    ⟨eta y,hy.1,subset_closure (mem_image_of_mem _ hy)⟩
  obtain ⟨h,zero,one,bounds⟩ := theorem_4_2_11 opened.isClosed_compl
    (isClosed_singleton (x := z)) (disjoint_singleton_right.mpr (not_not.mpr inside))
  have edge (a : X) (boundary : a ∈ frontier A) : h (eta a) = 0 := by
    apply zero
    intro member
    rcases cover (show a ∈ eta ⁻¹' U from member) with p | q
    · exact boundary.2 (mem_interior_iff_mem_nhds.mpr (openA.mem_nhds ⟨member,p⟩))
    · obtain ⟨b,inB,inA⟩ := mem_closure_iff.mp boundary.1 B openB ⟨member,q⟩
      exact disjoint_left.mp disjoint inA inB
  let f : C(X,ℝ) := ⟨A.piecewise (h ∘ eta) (fun _ => 0),
    Continuous.piecewise edge (h.continuous.comp etaContinuous) continuous_const⟩
  have bounded (a : X) : f a ∈ Icc (0 : ℝ) 1 := by
    by_cases hit : a ∈ A
    · simpa [f,Set.piecewise,hit] using bounds (eta a)
    · simp [f,Set.piecewise,hit]
  obtain ⟨F,agrees⟩ := problem_8_3_1 f
    ⟨⟨1,by rintro _ ⟨a,rfl⟩; exact (bounded a).2⟩,
     ⟨0,by rintro _ ⟨a,rfl⟩; exact (bounded a).1⟩⟩
  have onA : F z = h z := by
    refine closure_minimal (s := eta '' A) ?_ (isClosed_eq F.continuous h.continuous) first
    rintro _ ⟨a,hit,rfl⟩
    exact (congrFun agrees a).trans (piecewise_eq_of_mem A (h ∘ eta) (fun _ => 0) hit)
  have onB : F z = 0 := by
    refine closure_minimal (s := eta '' B) ?_ (isClosed_eq F.continuous
      (continuous_const (y := (0 : ℝ)))) second
    rintro _ ⟨b,hit,rfl⟩
    exact (congrFun agrees b).trans (piecewise_eq_of_notMem A (h ∘ eta) (fun _ => 0)
      (fun a => disjoint_left.mp disjoint a hit))
  exact zero_ne_one (onB.symm.trans (onA.trans (one rfl)))

theorem connectedNeighborhoodsInBeta (x : X)
    (small : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U) :
    ∀ U ∈ 𝓝 (eta x), ∃ V ∈ 𝓝 (eta x), IsPreconnected V ∧ V ⊆ U := by
  intro U near
  obtain ⟨K,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
  obtain ⟨V,neighborhood,connected,smallV⟩ :=
    small (eta ⁻¹' K) (etaContinuous.continuousAt around)
  have dense : IsDenseInducing (eta (X := X)) := ⟨etaEmbedding.isInducing,etaDense⟩
  exact ⟨_,dense.closure_image_mem_nhds neighborhood,
    theorem_5_2_3 (connected.image eta etaContinuous.continuousOn),
    (closure_minimal (image_subset_iff.mpr smallV) closed).trans inside⟩

-- Cut the components down to W before applying pseudocompactness: outside
-- V the full components can accumulate, but the cut-down ones cannot.
private theorem finiteComponentsMeeting [LocallyConnectedSpace X] (bounded : Pseudocompact X)
    {W V : Set X} (openW : IsOpen W) (openV : IsOpen V) (inside : closure W ⊆ V) :
    (connectedComponentIn V '' W).Finite := by
  by_contra infinite
  let select := Set.Infinite.natEmbedding (connectedComponentIn V '' W) infinite
  choose x hit represents using fun n =>
    (show ∃ x ∈ W, connectedComponentIn V x = (select n).val from (select n).property)
  refine finiteOpenSequence bounded (U := fun n => connectedComponentIn V (x n) ∩ W) ?_
    (fun _ => openV.connectedComponentIn.inter openW)
    (fun n => ⟨x n,mem_connectedComponentIn (inside (subset_closure (hit n))),hit n⟩)
  intro y
  by_cases member : y ∈ V
  · refine ⟨connectedComponentIn V y,connectedComponentIn_mem_nhds (openV.mem_nhds member),
      Set.Subsingleton.finite ?_⟩
    have same (n : ℕ) (meets : ((connectedComponentIn V (x n) ∩ W) ∩
        connectedComponentIn V y).Nonempty) : (select n).val = connectedComponentIn V y := by
      obtain ⟨z,⟨first,_⟩,second⟩ := meets
      exact (represents n).symm.trans
        ((connectedComponentIn_eq first).trans (connectedComponentIn_eq second).symm)
    exact fun i hi j hj => select.injective (Subtype.ext ((same i hi).trans (same j hj).symm))
  · refine ⟨(closure W)ᶜ,isClosed_closure.isOpen_compl.mem_nhds (mt (@inside y) member),
      Set.Subsingleton.finite ?_⟩
    rintro i ⟨z,⟨_,inW⟩,outside⟩
    exact (outside (subset_closure inW)).elim

theorem p368_l07 [LocallyConnectedSpace X] (bounded : Pseudocompact X) :
    LocallyConnectedSpace (Beta X) := by
  apply p091_l43.mpr
  intro z U near
  obtain ⟨K,around,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
  obtain ⟨L,small,sealed,smaller⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr around)
  let V := eta ⁻¹' interior K
  let W := eta ⁻¹' interior L
  let parts := connectedComponentIn V '' W
  have finite : parts.Finite := finiteComponentsMeeting (W := W) (V := V) bounded
    (isOpen_interior.preimage etaContinuous) (isOpen_interior.preimage etaContinuous)
    ((closure_minimal (preimage_mono interior_subset) (sealed.preimage etaContinuous)).trans
      (preimage_mono smaller))
  let body := fun C : Set X => closure (eta '' C)
  have cover : interior L ⊆ ⋃ C ∈ parts, body C := by
    intro y hit
    refine closure_minimal (s := interior L ∩ range eta) ?_
      (finite.isClosed_biUnion fun C _ => show IsClosed (body C) from isClosed_closure)
      (isOpen_interior.inter_closure ⟨hit,etaDense y⟩)
    rintro _ ⟨inL,x,rfl⟩
    have inV : x ∈ V := smaller (interior_subset inL)
    exact mem_biUnion (mem_image_of_mem (connectedComponentIn V) (show x ∈ W from inL))
      (subset_closure (mem_image_of_mem eta (mem_connectedComponentIn inV)))
  -- Discard the finitely many closed pieces missing z. Every remaining
  -- piece lies in the component of U through z.
  let bad := {C ∈ parts | z ∉ body C}
  have few : bad.Finite := finite.subset fun _ h => h.1
  have away : (⋃ C ∈ bad, body C)ᶜ ∈ 𝓝 z := by
    apply (few.isClosed_biUnion (fun C _ => show IsClosed (body C) from isClosed_closure)).isOpen_compl.mem_nhds
    intro hit
    obtain ⟨C,hC⟩ := mem_iUnion.mp hit
    obtain ⟨missing,contains⟩ := mem_iUnion.mp hC
    exact missing.2 contains
  refine ⟨connectedComponentIn U z,?_,isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _⟩
  apply mem_of_superset (inter_mem (interior_mem_nhds.mpr small) away)
  rintro y ⟨inL,good⟩
  obtain ⟨C,hC⟩ := mem_iUnion.mp (cover inL)
  obtain ⟨part,contains⟩ := mem_iUnion.mp hC
  have through : z ∈ body C := by
    by_contra missing
    exact good (mem_biUnion (show C ∈ bad from ⟨part,missing⟩) contains)
  obtain ⟨x,_,rfl⟩ := part
  have connected : IsPreconnected (body (connectedComponentIn V x)) :=
    theorem_5_2_3 (isPreconnected_connectedComponentIn.image eta etaContinuous.continuousOn)
  have within : body (connectedComponentIn V x) ⊆ K :=
    closure_minimal (image_subset_iff.mpr
      ((connectedComponentIn_subset V x).trans (preimage_mono interior_subset))) closed
  exact connected.subset_connectedComponentIn through (within.trans inside) contains
abbrev LocallyConnectedPseudocompactBeta := @p368_l07

theorem p368_l24 [LocallyConnectedSpace (Beta X)] : LocallyConnectedSpace X := by
  apply p091_l43.mpr
  intro x U near
  rw [(etaEmbedding (X := X)).isInducing.nhds_eq_comap x] at near
  obtain ⟨V,around,inside⟩ := near
  obtain ⟨W,small,opened,hit,connected⟩ := p092_l16 (eta x) around
  exact ⟨eta ⁻¹' W,(opened.preimage etaContinuous).mem_nhds hit,
    connectedBetaTrace opened connected.2,(preimage_mono small).trans inside⟩
abbrev LocallyConnectedOfLocallyConnectedBeta := @p368_l24

theorem p386_l37 {D : Set X} (dense : Dense D) [LocallyConnectedSpace (Beta D)] :
    LocallyConnectedSpace X := by
  let inclusion : C(D,Beta X) := ⟨fun x => eta x.val,etaContinuous.comp continuous_subtype_val⟩
  have imageDense : DenseRange inclusion :=
    etaDense.comp (denseRange_subtype_val.mpr dense) etaContinuous
  obtain ⟨F,agrees⟩ := lemma_8_3_2 inclusion
  haveI : LocallyConnectedSpace (Beta X) := problem_6_5_109_b
    (theorem_6_5_3 F.continuous (ontoOfDense F imageDense agrees))
  exact p368_l24
abbrev LocallyConnectedFromBetaOfDenseSubspace := @p386_l37

theorem p368_l38 (unbounded : ¬ Pseudocompact X) : ¬ LocallyConnectedSpace (Beta X) := by
  intro locally
  apply unbounded
  apply problem_8_3_115.mpr
  intro f _ nowhere F agrees z root
  -- A new zero would force every connected open trace near it to see
  -- each oscillation of the bounded test, even a value omitted near z.
  let wave : C(X,ℝ) := ⟨fun x => Real.sin |f x|⁻¹,
    Real.continuous_sin.comp (f.continuous.abs.inv₀ fun x => abs_ne_zero.mpr (nowhere x))⟩
  obtain ⟨G,extendsWave⟩ := problem_8_3_1 wave
    ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact Real.sin_le_one _⟩,
     ⟨-1,by rintro _ ⟨x,rfl⟩; exact Real.neg_one_le_sin _⟩⟩
  have omitted : ∃ a ∈ Icc (-1 : ℝ) 1, G z ≠ a := by
    by_cases zero : G z = 0
    · exact ⟨1,by constructor <;> norm_num,by rw [zero]; exact zero_ne_one⟩
    · exact ⟨0,by constructor <;> norm_num,zero⟩
  obtain ⟨a,allowed,missing⟩ := omitted
  have near : G ⁻¹' {a}ᶜ ∈ 𝓝 z := (isOpen_compl_singleton.preimage G.continuous).mem_nhds missing
  obtain ⟨U,avoids,opened,hit,connected⟩ := p092_l16 z near
  obtain ⟨_,member,x,rfl⟩ := mem_closure_iff.mp (etaDense z) U opened hit
  obtain ⟨u,limit,values⟩ := example_8_3_1_sequence allowed
  obtain ⟨n,below⟩ := (limit.eventually (gt_mem_nhds (abs_pos.mpr (nowhere x)))).exists
  have small : |F z| < (u n).val := by rw [root,abs_zero]; exact (u n).property.1
  obtain ⟨_,⟨inside,tiny⟩,y,rfl⟩ := mem_closure_iff.mp (etaDense z)
    (U ∩ {t | |F t| < (u n).val})
    (opened.inter (isOpen_lt F.continuous.abs continuous_const)) ⟨hit,small⟩
  have lower : |f y| < (u n).val := (congrArg abs (congrFun agrees y)).symm.trans_lt tiny
  have interval := (connectedBetaTrace opened connected.2).image (fun t => |f t|)
    f.continuous.abs.continuousOn
  obtain ⟨w,inU,equal⟩ := interval.ordConnected.out
    (mem_image_of_mem _ (show y ∈ eta ⁻¹' U from inside))
    (mem_image_of_mem _ (show x ∈ eta ⁻¹' U from member))
    (show (u n).val ∈ Icc |f y| |f x| from ⟨lower.le,below.le⟩)
  apply avoids (show eta w ∈ U from inU)
  change G (eta w) = a
  exact (congrFun extendsWave w).trans
    ((congrArg (fun t : ℝ => Real.sin t⁻¹) equal).trans (values n))
abbrev NonpseudocompactBetaNotLocallyConnected := @p368_l38

theorem p368_l43 : ¬ LocallyConnectedSpace (Beta ℝ) := p368_l38 problem_4_2_103_c
abbrev BetaRealLineNotLocallyConnected := p368_l43

end Wilansky.TopologyForAnalysis.Appendix
