import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.IrreduciblePatches
import Mathlib.Topology.Covering.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace VectorSheets.Frame

variable {n k m : ℕ} {X C : Set (Space n)} {g : Space k → ℂ}
    (A : Frame X 0 k)

lemma originInRegion : 0 ∈ A.region A.U := by
  rw [region,mem_preimage,encode,sub_self,map_zero]
  exact ⟨mem_ball_self A.data.basePositive,mem_ball_self A.data.fiberPositive⟩

/-- A point of the closure over the base still satisfies every
coordinate polynomial. All those roots lie strictly inside the box. -/
lemma noEscape {z} (h : z ∈ closure (A.over A.U)) (i : A.π z ∈ A.U) :
    (A.encode z).2 ∈ A.D := by
  rw [D,mem_ball,dist_pi_lt_iff A.data.fiberPositive]
  intro j
  have poly := (A.data.prepared j).2
  have zero : (A.P j (A.π z)).eval ((A.encode z).2 j) = 0 := by
    have cont := (A.dp.prodMk ((differentiable_apply j).comp A.df.snd)).continuous
    have atZ : ContinuousAt (A.sample j) (A.π z,(A.encode z).2 j) :=
      (weier_diff poly univ).continuousOn.continuousAt
        ((A.domain.1.prod isOpen_univ).mem_nhds ⟨i,trivial⟩)
    by_contra ne
    obtain ⟨q,nz,t⟩ := mem_closure_iff_nhds.mp h _
      ((cont.tendsto z).eventually (atZ.eventually_ne ne))
    exact nz (A.constraint q t.2 t.1 j)
  exact A.data.rootsInside _ i j _
    ((Polynomial.mem_roots (poly.2.2.1 _ i).1.ne_zero).mpr zero)

lemma properProjection : properOn (A.over A.U) A.U A.π := by
  refine ⟨A.dp.continuous.continuousOn,fun _ h => h.2.1,?_⟩
  intro K sub compact
  have eq : A.over A.U ∩ A.π ⁻¹' K =
      closure (A.over A.U) ∩ A.decode '' (K ×ˢ closure A.D) := by
    ext z
    constructor
    · rintro ⟨h,i⟩
      exact ⟨subset_closure h,A.encode z,⟨i,subset_closure h.2.2⟩,A.left z⟩
    rintro ⟨h,y,j,rfl⟩
    have i : A.π (A.decode y) ∈ K := by simpa [π] using j.1
    exact ⟨p183_l15 A.variety ⟨⟨sub i,A.noEscape h (sub i)⟩,h⟩,i⟩
  rw [eq]
  exact ((compact.prod isBounded_ball.isCompact_closure).image
    A.dg.continuous).inter_left isClosed_closure

/-- Each component has points over every regular base point. All
possible heights tend to zero as the base approaches the origin. -/
lemma approachesOrigin (reg : A.RegularBase g) (data : A.ComponentData g C m) :
    (0:Space n) ∈ closure C := by
  apply mem_closure_iff_nhds.mpr
  intro W near
  have lim : Tendsto A.decode (𝓝 0) (𝓝 0) := by
    simpa [decode] using A.dg.continuous.tendsto 0
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp (lim near)
  have roots := eventually_all.mpr fun i => p170_l18 (A.data.prepared i).2 pos
  obtain ⟨x,⟨b,t⟩,j⟩ := mem_closure_iff_nhds.mp
    ((A.goodBase reg).2 (mem_ball_self A.data.basePositive)) _
    (inter_mem (ball_mem_nhds _ pos) roots)
  obtain ⟨z,u,pr⟩ := Set.nonempty_of_ncard_ne_zero
    (show (A.fiber C x).ncard ≠ 0 by rw [data.count x j];exact data.positive.ne')
  subst x
  obtain ⟨hit,i⟩ := data.inside u
  have inside : A.encode z ∈ ball 0 r := by
    rw [mem_ball,Prod.dist_eq]
    refine max_lt b ((dist_pi_lt_iff pos).mpr fun l => t l _
      ((Polynomial.mem_roots ((A.data.prepared l).2.2.2.1 _ j.1).1.ne_zero).mpr ?_))
    exact A.constraint z ⟨i.1.1,i.2⟩ hit l
  exact ⟨z,by simpa using small inside,u⟩

/-- Primality selects one analytic component closure near zero. Every
other sheet component meets that closure, so they all coincide. -/
lemma oneComponent (a : EquationsAt 0 X) (member : 0 ∈ X)
    (irr : ¬ ReducibleGerm X 0) (reg : A.RegularBase g) :
    ∃ m, A.ComponentData g (A.over (regularSet A.U g)) m := by
  classical
  let H := A.over (regularSet A.U g)
  have finite : (A.pieces g).Finite := A.components reg
  have cut (C) (i : C ∈ finite.toFinset) : EquationsAt 0 (A.piece C) := by
    obtain ⟨_,⟨_,sheets⟩,_⟩ := A.relative reg (finite.mem_toFinset.mp i)
    exact (A.analyticPiece reg sheets).2.2 _ A.originInRegion
  -- Intersecting X with the cylinder leaves the germ unchanged.
  have cover : ∀ᶠ z in 𝓝 (0:Space n), z ∈ X → ∃ C ∈ finite.toFinset, z ∈ A.piece C := by
    filter_upwards [A.cylinder.1.eventually_mem A.originInRegion] with z b
    intro j
    have hit : z ∈ A.over A.U := ⟨j,b⟩
    rw [A.full reg] at hit
    obtain ⟨C,i,e⟩ := mem_iUnion₂.mp hit
    exact ⟨C,finite.mem_toFinset.mpr i,e⟩
  obtain ⟨C,i,t⟩ := PureEnvelope.capture a member irr _ A.piece cut cover
  obtain ⟨q,j,rfl⟩ := (show C ∈ A.pieces g from finite.mem_toFinset.mp i)
  obtain ⟨m,sheets⟩ := A.sheets reg j
  have whole : A.component g q = H := by
    apply Subset.antisymm sheets.inside
    intro y h
    obtain ⟨_,other⟩ := A.sheets reg h
    obtain ⟨z,w,b⟩ := mem_closure_iff_nhds.mp (A.approachesOrigin reg other) _ t
    have near : z ∈ closure (A.component g q) := (w (other.inside b).1).2
    -- Adjoining the limit point keeps the selected component connected.
    have con := sheets.connected.isPreconnected.subset_closure
      (subset_insert z _) (insert_subset near subset_closure)
    have first : z ∈ A.component g q :=
      con.subset_connectedComponentIn (mem_insert_of_mem z (mem_connectedComponentIn j))
        (insert_subset (other.inside b) sheets.inside) (mem_insert _ _)
    exact (connectedComponentIn_eq first).symm.subset
      ((connectedComponentIn_eq b).subset (mem_connectedComponentIn h))
  rw [whole] at sheets
  exact ⟨m,sheets⟩

/-- A finite holomorphic labeling of each fiber gives an evenly
covered neighborhood. Finiteness keeps the index locally constant. -/
lemma covering (sheets : A.ComponentData g C m) :
    IsCoveringMapOn (fun z : C => A.π z.val) (regularSet A.U g) := by
  classical
  intro x i
  obtain ⟨V,v,j,_,β,d,e⟩ := sheets.labels x i
  let f : C → Space k := fun z => A.π z.val
  have cont : Continuous f := A.dp.continuous.comp continuous_subtype_val
  suffices IsEvenlyCovered f x (Fin m) from this.to_isEvenlyCovered_preimage
  refine ⟨inferInstance,V,j,v.1,v.1.preimage cont,?_⟩
  have label (z : f ⁻¹' V) : ∃ l, β l (f z.val) = z.val.val :=
    (e _ z.property).2.subset ⟨z.val.property,rfl⟩
  choose index root using label
  have unique (z : f ⁻¹' V) (l) (h : β l (f z.val) = z.val.val) : index z = l :=
    (e _ z.property).1 ((root z).trans h.symm)
  have indexContinuous : Continuous index := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have near (l) : ∀ᶠ y in 𝓝 z, β l (f y.val) = y.val.val → index z = l := by
      by_cases eq : index z = l
      · exact .of_forall fun _ _ => eq
      have diff := (d l).continuousOn.continuousAt (v.1.mem_nhds z.property)
      have c : ContinuousAt (fun y : f ⁻¹' V => β l (f y.val) - y.val.val) z :=
        (diff.comp (f := fun y : f ⁻¹' V => f y.val)
          (cont.comp continuous_subtype_val).continuousAt).sub
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt
      have ne : β l (f z.val) - z.val.val ≠ 0 := sub_ne_zero.mpr fun same => eq (unique z l same)
      filter_upwards [c.eventually_ne ne] with _ n using fun h => (n (sub_eq_zero.mpr h)).elim
    apply (show ContinuousAt (fun _ => index z) z from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [eventually_all.mpr near] with y h using (h _ (root y)).symm
  have atSheet (y : V × Fin m) : β y.2 y.1.val ∈ A.fiber C y.1.val :=
    (e _ y.1.property).2.symm.subset (mem_range_self y.2)
  let branch (y : V × Fin m) : f ⁻¹' V :=
    ⟨⟨β y.2 y.1.val,(atSheet y).1⟩,by change A.π _ ∈ V;rw [(atSheet y).2];exact y.1.property⟩
  have branchContinuous : Continuous branch := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    have c : Continuous (fun x : V => β y.2 x.val) :=
      continuousOn_iff_continuous_restrict.mp (d y.2).continuousOn
    apply (c.comp continuous_fst).continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({y.2} : Set (Fin m))).mem_nhds (mem_singleton _))]
      with z h using congrArg (fun i => β i z.1.val) (show z.2 = y.2 from h)
  refine ⟨{ toFun := fun z => (⟨f z.val,z.property⟩,index z)
            invFun := branch
            left_inv := fun z => Subtype.ext (Subtype.ext (root z))
            right_inv := ?_
            continuous_toFun := ((cont.comp continuous_subtype_val).subtype_mk _).prodMk indexContinuous
            continuous_invFun := branchContinuous },fun _ => rfl⟩
  intro y
  have proj : f (branch y).val = y.1.val := (atSheet y).2
  exact Prod.ext (Subtype.ext proj) (unique (branch y) y.2 (by rw [proj]))

/-- When the base has positive dimension, enlarge the discriminant
by a coordinate hyperplane through zero to ensure it is nonempty,
as required by the definition on p. 182. -/
lemma exceptionalFunction : ∃ g, A.RegularBase g ∧ (0 < k → g 0 = 0) := by
  obtain ⟨g,b,d,ne,count⟩ := A.common
  by_cases pos : 0 < k
  case neg => exact ⟨g,⟨d,ne,b,count⟩,fun h => (pos h).elim⟩
  let i : Fin k := ⟨0,pos⟩
  let f : Space k → ℂ := fun z => z i
  have df : Differentiable ℂ f := differentiable_apply i
  let x : Space k := fun _ => (↑(A.s/2) : ℂ)
  have mid := A.data.basePositive
  have inside : x ∈ A.U := by
    rw [U,mem_ball,dist_pi_lt_iff mid]
    intro j
    simpa [x,Complex.norm_real,abs_of_pos mid] using half_lt_self mid
  have hx : f x ≠ 0 := by
    simpa [f,x] using (half_pos mid).ne'
  obtain ⟨y,ny,j⟩ := mem_closure_iff_nhds.mp ((p178_l08 A.domain d ne).2 inside) _
    ((df x).continuousAt.eventually_ne hx)
  refine ⟨fun x => g x * f x,⟨d.mul df.differentiableOn,
    fun e => (mul_ne_zero j.2 ny) (e j.1),b,?_⟩,fun _ => mul_zero _⟩
  exact fun l z h => count l z ⟨h.1,(mul_ne_zero_iff.mp h.2).1⟩

lemma denseRegular (reg : A.RegularBase g) :
    A.over A.U ⊆ closure (A.over (regularSet A.U g)) := by
  rintro q ⟨i,m⟩
  exact closure_mono (show {z | GraphAt X z k ∧ A.encode z ∈
      (A.U ∩ regularSet A.U g) ×ˢ A.D} ⊆ A.over (regularSet A.U g) from
    fun _ a => ⟨a.1.1,a.2.1.2,a.2.2⟩)
    (A.dense _ (A.goodBase reg).2 q i m)

end VectorSheets.Frame

open VectorSheets

/-- Theorem 6.7.4, supplied proof with the necessary convention for
dimension zero. The frame sends (base, height) back to the original
coordinates. Every conclusion uses this single product, projection,
and exceptional set. Ordered fibers give the holomorphic local inverses. -/
theorem theorem_6_7_4_corrected {n k : ℕ} {X : Set (Space n)}
    (a : EquationsAt 0 X) (dim : LocalDimension X 0 k) (irr : ¬ ReducibleGerm X 0) :
    ∃ (A : Frame X 0 k) (g : Space k → ℂ),
      let U := A.region A.U
      let E := A.U ∩ g ⁻¹' {0}
      let B := regularSet A.U g
      let Y := A.over A.U
      let H := A.over B
      U = A.L.symm ⁻¹' (A.U ×ˢ A.D) ∧ A.π = Prod.fst ∘ A.L.symm ∧
      IsOpen U ∧ 0 ∈ U ∧ A.π '' U = A.U ∧ A.π '' Y = A.U ∧
      Subvariety U Y ∧ Disjoint (closure Y) (A.L.symm ⁻¹' (A.U ×ˢ frontier A.D)) ∧
      DifferentiableOn ℂ g A.U ∧ Subvariety A.U E ∧ E ⊂ A.U ∧
      (0 < k → ProperSubvariety A.U E) ∧
      (k = 0 → E = ∅ ∧ ∀ D F : Set (Space k), ¬ ProperSubvariety D F) ∧
      B = A.U \ E ∧ H = Y \ A.π ⁻¹' E ∧
      IsConnected H ∧ ComplexSubmanifold H k ∧ Y ⊆ closure H ∧
      (∃ m : ℕ, 0 < m ∧ ∀ x ∈ B, (A.fiber H x).ncard = m ∧
        ∃ T, Chapter00.Domain T ∧ x ∈ T ∧ T ⊆ B ∧ A.Ordered H T m) ∧
      IsCoveringMapOn (fun z : H => A.π z.val) B ∧ properOn Y A.U A.π := by
  obtain ⟨l,V,Z,other,j,_,analytic,pureZ,_,same⟩ :=
    irreducibleRepresentative a dim.1 irr univ_mem
  have equal : l = k := other.2.unique dim.2
  subst l
  obtain ⟨A⟩ := VectorSheets.prepare (show PureGerm 0 X k from ⟨V,Z,j,analytic,same,pureZ⟩) dim.1
  obtain ⟨g,reg,through⟩ := A.exceptionalFunction
  obtain ⟨m,sheets⟩ := A.oneComponent a dim.1 irr reg
  let E := A.U ∩ g ⁻¹' {0}
  let B := regularSet A.U g
  let H := A.over B
  have ambient : A.over A.U ⊆ A.region A.U := inter_subset_right
  have projection : A.π '' A.region A.U ⊆ A.U := image_subset_iff.mpr fun _ h => h.1
  have onto : A.U ⊆ A.π '' A.over A.U := by
    intro x i
    obtain ⟨t,b,y⟩ := A.data.onto x i
    refine ⟨A.decode (x,t),⟨y,?_⟩,by simp [Frame.π]⟩
    rw [Frame.region,mem_preimage,A.right]
    exact ⟨i,b⟩
  have avoid : Disjoint (closure (A.over A.U)) (A.L.symm ⁻¹' (A.U ×ˢ frontier A.D)) := by
    apply disjoint_left.mpr
    intro z h j
    have w : A.encode z ∈ A.U ×ˢ frontier A.D := by
      simpa [Frame.encode] using (show A.L.symm z ∈ A.U ×ˢ frontier A.D from j)
    exact w.2.2 (mem_interior_iff_mem_nhds.mpr (isOpen_ball.mem_nhds (A.noEscape h w.1)))
  have analyticE : Subvariety A.U E :=
    single_eqn A.domain.1 inter_subset_left g reg.hol (fun _ h => and_iff_right h)
  have properE : E ⊂ A.U := ⟨inter_subset_left,fun sub => reg.nonzero fun _ h => (sub h).2⟩
  -- A zero-dimensional base is a singleton, with no proper
  -- subvariety in the nonempty sense of Definition 6.5.1.
  have empty (eq : k = 0) : E = ∅ ∧ ∀ D F : Set (Space k), ¬ ProperSubvariety D F := by
    subst k
    obtain ⟨x,i⟩ := (A.goodBase reg).1.2.nonempty
    refine ⟨eq_empty_iff_forall_notMem.mpr fun y h =>
      i.2 (by rw [Subsingleton.elim x y];exact h.2),?_⟩
    rintro D F ⟨_,⟨y,hy⟩,strict⟩
    exact strict.2 fun z _ => by rw [Subsingleton.elim z y]; exact hy
  have regularBase : B = A.U \ E := by
    ext x
    simp [B,E,regularSet]
  have regularPart : H = A.over A.U \ A.π ⁻¹' E := by
    ext z
    change (z ∈ X ∧ A.π z ∈ B ∧ (A.encode z).2 ∈ A.D) ↔
      (z ∈ X ∧ A.π z ∈ A.U ∧ (A.encode z).2 ∈ A.D) ∧ A.π z ∉ E
    rw [regularBase,Set.mem_sdiff]
    tauto
  have smooth : ComplexSubmanifold H k := by
    intro z i
    apply graph_germ (X := X) _ (sheets.regular z i)
    filter_upwards [(A.regionOpen (A.goodBase reg).1.1).eventually_mem i.2] with y h
    exact propext (and_iff_left h).symm
  refine ⟨A,g,?_,?_,A.cylinder.1,A.originInRegion,Subset.antisymm projection (onto.trans
    (image_mono ambient)),Subset.antisymm ((image_mono ambient).trans projection) onto,
    A.variety,avoid,reg.hol,analyticE,properE,
    fun pos => ⟨analyticE,⟨0,mem_ball_self A.data.basePositive,through pos⟩,properE⟩,
    empty,regularBase,regularPart,sheets.connected,smooth,A.denseRegular reg,
    ⟨m,sheets.positive,fun x h => ⟨sheets.count x h,sheets.labels x h⟩⟩,
    A.covering sheets,A.properProjection⟩
  · ext z
    simp [Frame.region,Frame.encode]
  funext z
  simp [Frame.π,Frame.encode]

abbrev LocalParametrization := @theorem_6_7_4_corrected

-- The printed clauses share all the witnesses. These references keep
-- the conjunction intact so neither clause selects a new cylinder.
/-- Part (i) is the connected submanifold and density assertion for H. -/
abbrev theorem_6_7_4_i := @theorem_6_7_4_corrected
abbrev DenseConnectedUnramifiedLocus := @theorem_6_7_4_i

/-- Part (ii) gives the same positive number of holomorphic inverse
branches on each base patch and the corresponding covering map. -/
abbrev theorem_6_7_4_ii := @theorem_6_7_4_corrected
abbrev FiniteHolomorphicCovering := @theorem_6_7_4_ii

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
