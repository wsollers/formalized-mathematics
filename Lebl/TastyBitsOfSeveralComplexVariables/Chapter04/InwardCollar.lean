import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Hartogs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.ConvexExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner

/-!
# Hartogs–Bochner for strongly pseudoconvex domains (Exercise 4.3.4, p. 137)

Use the one-sided extensions from Theorem 3.4.1(i) and fill the
complement of a collar as in §4.3. To glue the local functions one
only needs agreement near each boundary point. A finite cover lets
us make the comparisons simultaneously near that point.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Chapter03 Function Set Filter Metric
open scoped Topology ContDiff
variable {n : ℕ} {U K V : Set (Space n)} {f : Space n → ℂ}

-- Two local extensions agree in a neighborhood of every common
-- boundary point. The interior overlap may have other components.
private lemma inwardGerm {p : Space n} (smooth : SmoothBoundary U) (point : p ∈ frontier U)
    {G H : Space n → ℂ} {A B : Set (Space n)} (a : IsOpen A) (b : IsOpen B)
    (pa : p ∈ A) (pb : p ∈ B)
    (dG : DifferentiableOn ℂ G (U ∩ A)) (dH : DifferentiableOn ℂ H (U ∩ B))
    (cG : ContinuousOn G (closure U ∩ A)) (cH : ContinuousOn H (closure U ∩ B))
    (eG : EqOn G f (frontier U ∩ A)) (eH : EqOn H f (frontier U ∩ B)) :
    ∀ᶠ y in 𝓝 p, y ∈ U → G y = H y := by
  let T := A ∩ B
  obtain ⟨_,orient⟩ := smooth.2 p point
  obtain ⟨r,pos,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((a.inter b).mem_nhds (show p ∈ A ∩ B from ⟨pa,pb⟩))
  let W := ball p r
  have sub : W ⊆ T := ball_subset_closedBall.trans fit
  have inside : closure (U ∩ W) ⊆ closure U ∩ T :=
    closure_inter_subset.trans (inter_subset_inter_right _ (closure_ball_subset_closedBall.trans fit))
  have regular : DiffContOnCl ℂ (fun z => G z - H z) (U ∩ W) := by
    refine ⟨(dG.mono fun _ h => ⟨h.1,(sub h.2).1⟩).sub
      (dH.mono fun _ h => ⟨h.1,(sub h.2).2⟩),?_⟩
    exact (cG.mono fun _ h => ⟨(inside h).1,(inside h).2.1⟩).sub
      (cH.mono fun _ h => ⟨(inside h).1,(inside h).2.2⟩)
  have outside : p ∈ closure (closure (U ∩ W))ᶜ :=
    closure_mono (compl_subset_compl.mpr (closure_mono inter_subset_left)) (exterior_limit orient)
  have zero : ∀ᶠ y in 𝓝 p, y ∈ frontier (U ∩ W) → G y - H y = 0 := by
    filter_upwards [ball_mem_nhds p pos] with y hw hy
    have boundary : y ∈ frontier U ∩ W :=
      (frontier_inter_open_inter isOpen_ball : frontier (U ∩ W) ∩ W = frontier U ∩ W) ▸
        (show y ∈ frontier (U ∩ W) ∩ W from ⟨hy,hw⟩)
    exact sub_eq_zero.mpr ((eG ⟨boundary.1,(sub hw).1⟩).trans (eH ⟨boundary.1,(sub hw).2⟩).symm)
  have near := boundary_zero_near (smooth.1.inter isOpen_ball) regular outside zero
  filter_upwards [near,ball_mem_nhds p pos] with y hy hw yu using sub_eq_zero.mp (hy ⟨yu,hw⟩)

-- Take a finite cover by smaller balls whose closures lie in the
-- original patches. At p we can discard the balls whose closures miss
-- p. The remaining extensions agree on the inside near p by uniqueness.
private lemma finiteCollar (hn : 2 ≤ n) (strong : LeviDomain true U)
    (cr : SmoothCR (frontier U) f) :
    ∃ (K : Set (Space n)) (G : Space n → ℂ), IsCompact K ∧ K ⊆ U ∧
      DifferentiableOn ℂ G (U \ K) ∧ EqOn G f (frontier U) ∧
      ∀ p ∈ frontier U, ContinuousWithinAt G (closure U) p := by
  classical
  let M := frontier U
  have compact : IsCompact M := (strong.2.2.1 rfl).isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  choose W F op center holo cont agree using fun p : M =>
    inwardAtStrongPoint hn (strong.2.2.2 p p.property) cr
  choose r pos fit using fun p : M =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((op p).mem_nhds (center p))
  let B (p : M) := ball p.val (r p)
  have cover : M ⊆ ⋃ i, B i := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_ball_self (pos _)⟩
  obtain ⟨S,covers⟩ := compact.elim_finite_subcover B (fun i => isOpen_ball) cover
  let active (x : Space n) := ∃ i ∈ S, x ∈ B i
  let G (x : Space n) := if h : active x then F h.choose x else f x
  have patchAt (p : M) :
      ∀ᶠ x in 𝓝 p.val, x ∈ closure U → G x = F p x := by
    have available : ∀ᶠ x in 𝓝 p.val, active x := by
      obtain ⟨i,mem⟩ := mem_iUnion.mp (covers p.property)
      obtain ⟨hi,hit⟩ := mem_iUnion.mp mem
      filter_upwards [isOpen_ball.mem_nhds hit] with y hy using ⟨i,hi,hy⟩
    have consistent (i : M) (_hi : i ∈ S) :
        ∀ᶠ y in 𝓝 p.val, y ∈ B i → y ∈ closure U → F i y = F p y := by
      by_cases mem : p.val ∈ closure (B i)
      · have pw := fit i (closure_ball_subset_closedBall mem)
        have germ := inwardGerm strong.2.1 p.property (op i) (op p) pw (center p)
          (holo i) (holo p) (cont i) (cont p) (agree i) (agree p)
        filter_upwards [germ,(op i).mem_nhds pw,(op p).mem_nhds (center p)] with y t yi yp _ cl
        by_cases yu : y ∈ U
        · exact t yu
        have front : y ∈ frontier U := ⟨cl,fun h => yu (interior_subset h)⟩
        exact (agree i ⟨front,yi⟩).trans (agree p ⟨front,yp⟩).symm
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds mem] with y miss hy
      exact (miss (subset_closure hy)).elim
    filter_upwards [available,(eventually_all_finite S.finite_toSet).mpr consistent] with y h fitAll cl
    rw [show G y = F h.choose y from dif_pos h]
    exact fitAll h.choose h.choose_spec.1 h.choose_spec.2 cl

  -- Keep the largest open neighborhood on which G is holomorphic
  -- at all interior points. Its complement in the closure is compact.
  let V := {x | ∀ᶠ y in 𝓝 x, y ∈ U → DifferentiableAt ℂ G y}
  have openV : IsOpen V := isOpen_setOf_eventually_nhds
  have covered : M ⊆ V := by
    intro p hp
    let i : M := ⟨p,hp⟩
    filter_upwards [(patchAt i).eventually_nhds,(op i).mem_nhds (center i)] with y near yw yu
    refine ((holo i).differentiableAt ((strong.1.1.inter (op i)).mem_nhds ⟨yu,yw⟩)).congr_of_eventuallyEq ?_
    filter_upwards [near,strong.1.1.mem_nhds yu] with z eq zu using eq (subset_closure zu)
  let K := closure U \ V
  refine ⟨K,G,(strong.2.2.1 rfl).isCompact_closure.diff openV,?_,?_,?_,?_⟩
  · intro x hx
    by_contra out
    exact hx.2 (covered ⟨hx.1,fun int => out (interior_subset int)⟩)
  · rintro x ⟨xu,miss⟩
    have mem : x ∈ V := Classical.byContradiction fun h => miss ⟨subset_closure xu,h⟩
    exact (Eventually.self_of_nhds mem xu).differentiableWithinAt
  · intro p hp
    let i : M := ⟨p,hp⟩
    exact ((patchAt i).self_of_nhds hp.1).trans (agree i ⟨hp,center i⟩)
  intro p hp
  let i : M := ⟨p,hp⟩
  have localEq : G =ᶠ[𝓝[closure U] p] F i := by
    filter_upwards [(patchAt i).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y eq m
    exact eq m
  have near : closure U ∩ W i ∈ 𝓝[closure U] p :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((op i).mem_nhds (center i)))
  exact ((cont i p ⟨hp.1,center i⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq
    localEq ((patchAt i).self_of_nhds hp.1)

-- The component of the complement of K containing the boundary
-- reaches infinity. Its union with U is both open and closed.
private lemma boundaryComponent (hn : 2 ≤ n) (op : IsOpen U) (bounded : Bornology.IsBounded U)
    (connected : IsConnected (frontier U)) (compact : IsCompact K) (inside : K ⊆ U) :
    ∃ C, IsOpen C ∧ frontier U ⊆ C ∧ ∀ x ∈ C,
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := by
  obtain ⟨p,hp⟩ := connected.nonempty
  have away : frontier U ⊆ Kᶜ := by
    rw [frontier,op.interior_eq]
    exact fun _ h k => h.2 (inside k)
  let C := connectedComponentIn Kᶜ p
  have center : p ∈ C := mem_connectedComponentIn (away hp)
  have openC : IsOpen C := compact.isClosed.isOpen_compl.connectedComponentIn
  have subset : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have cover : frontier U ⊆ C := connected.isPreconnected.subset_connectedComponentIn hp away
  have cl : closure C ∩ Kᶜ ⊆ C := by
    have pre : IsPreconnected (closure C ∩ Kᶜ) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_inter subset_closure subset)
        inter_subset_left
    exact pre.subset_connectedComponentIn ⟨subset_closure center,away hp⟩ inter_subset_right
  have closed : IsClosed (U ∪ C) := by
    apply isClosed_of_closure_subset
    rw [closure_union,closure_eq_self_union_frontier U]
    refine union_subset (union_subset_union Subset.rfl cover) ?_
    intro x hx
    by_cases k : x ∈ K
    · exact Or.inl (inside k)
    exact Or.inr (cl ⟨hx,k⟩)
  have all := (show IsClopen (U ∪ C) from ⟨closed,op.union openC⟩).eq_univ ⟨p,Or.inr center⟩
  refine ⟨C,openC,cover,fun x hx bound => ?_⟩
  have big : Bornology.IsBounded C := by
    unfold C
    rw [connectedComponentIn_eq hx]
    exact bound
  exact unbounded_space ⟨0,by omega⟩ (all ▸ bounded.union big)

/-- Exercise 4.3.4, p. 137. The bounded domain with smooth strongly
pseudoconvex boundary is encoded by the strong Levi domain condition. -/
theorem exercise_4_3_4 (hn : 2 ≤ n) (strong : LeviDomain true U)
    (connected : IsConnected (frontier U)) (cr : SmoothCR (frontier U) f) :
    ∃ F, ContinuousOn F (closure U) ∧ DifferentiableOn ℂ F U ∧ EqOn F f (frontier U) := by
  obtain ⟨K,G,compact,inside,holo,trace,continuous⟩ := finiteCollar hn strong cr
  obtain ⟨C,openC,cover,unbounded⟩ :=
    boundaryComponent hn strong.1.1 (strong.2.2.1 rfl) connected compact inside
  -- Exercise 4.3.2 preserves the values on the unbounded component.
  obtain ⟨H,regular,agree⟩ := exercise_4_3_2 hn strong.1.1 compact inside holo
  classical
  let F := fun x => if x ∈ U then H x else G x
  have dF : DifferentiableOn ℂ F U := regular.congr (fun _ h => if_pos h)
  have boundary (p : Space n) (hp : p ∈ frontier U) : F p = G p := by
    rw [frontier,strong.1.1.interior_eq] at hp
    exact if_neg hp.2
  refine ⟨F,?_,dF,fun p hp => (boundary p hp).trans (trace hp)⟩
  intro p hp
  by_cases pu : p ∈ U
  · exact (dF.differentiableAt (strong.1.1.mem_nhds pu)).continuousAt.continuousWithinAt
  have front : p ∈ frontier U := ⟨hp,fun h => pu (interior_subset h)⟩
  apply (continuous p front).congr_of_eventuallyEq _ (boundary p front)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (openC.mem_nhds (cover front)),
    mem_nhdsWithin_of_mem_nhds (compact.isClosed.isOpen_compl.mem_nhds
      (show p ∈ Kᶜ from fun h => pu (inside h)))] with y yc yk
  by_cases yu : y ∈ U
  · exact (show F y = H y from if_pos yu).trans (agree y ⟨yu,yk⟩ (unbounded y yc))
  exact if_neg yu
abbrev StronglyPseudoconvexCRExtension := @exercise_4_3_4

/-- The note after Exercise 4.3.4 drops the Levi condition. The smooth
case of the Hartogs–Bochner theorem on p. 128 applies to the same
connected boundary through the compact support argument of §4.2. -/
theorem p137_l10 (hn : 2 ≤ n) (domain : Chapter00.Domain U)
    (bounded : Bornology.IsBounded U) (smooth : SmoothBoundary U)
    (connected : IsConnected (frontier U)) (cr : SmoothCR (frontier U) f) :
    ∃ F, ContinuousOn F (closure U) ∧ DifferentiableOn ℂ F U ∧ EqOn F f (frontier U) :=
  Chapter03.smoothTraceExtension hn domain bounded smooth connected cr
abbrev SmoothBoundaryCRExtension := @p137_l10

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
