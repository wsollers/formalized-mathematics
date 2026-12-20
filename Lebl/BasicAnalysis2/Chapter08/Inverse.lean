import Lebl.BasicAnalysis2.Chapter08.Continuity
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Function
open scoped Topology NNReal ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def p051_l32 {S T : Type*} [MetricSpace S] [MetricSpace T] (f : S → T) : Prop :=
  ∃ k : ℝ≥0, k < 1 ∧ LipschitzWith k f
abbrev Contraction := @p051_l32 -- 51:31-37 A strict Lipschitz bound may relate two different metric spaces.
theorem p051_l38_counterexample : IsClosed (∅ : Set ℝ) ∧
    ContractingWith 0 (id : (∅ : Set ℝ) → (∅ : Set ℝ)) ∧
    ¬∃ x : (∅ : Set ℝ), id x = x := by
  refine ⟨isClosed_empty,⟨zero_lt_one,fun x => x.property.elim⟩,?_⟩
  rintro ⟨x,_⟩; exact x.property.elim
abbrev EmptyContraction := p051_l38_counterexample -- 51:38-40 The empty closed subspace of the line has a contractive identity and no fixed point.
theorem p051_l38_corrected {T : Type*} [MetricSpace T] [CompleteSpace T] [Nonempty T]
    (f : T → T) (k : ℝ≥0) (h : ContractingWith k f) : ∃! x, f x = x :=
  ⟨h.fixedPoint f,h.fixedPoint_isFixedPt,fun _ hx => h.fixedPoint_unique hx⟩
abbrev UniqueContractionPoint := @p051_l38_corrected -- 51:38-40 A contracting self-map of a nonempty complete space has exactly one fixed point.

theorem p052_l03 {f : X → Y} {x : X} {B : X →L[ℝ] Y} (d : HasFDerivAt f B x)
    (A : X ≃L[ℝ] Y) (y : Y) :
    (x + A.symm (y-f x) = x ↔ f x = y) ∧
    HasFDerivAt (fun z => z + A.symm (y-f z))
      (A.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap-B)) x := by
  refine ⟨by simp [sub_eq_zero,← map_sub]; exact eq_comm,?_⟩
  convert! (hasFDerivAt_id x).add (A.symm.toContinuousLinearMap.hasFDerivAt.comp x (d.const_sub y)) using 1
  ext u
  simp [sub_eq_add_neg]
abbrev FrozenCorrection := @p052_l03 -- 52:3-25 Subtract the error through the fixed inverse linearization; fixed points are exactly the desired preimages.

theorem p053_l17 (h : X) (k : Y) (B : Y →L[ℝ] X)
    (e : ‖h-B k‖ ≤ ‖h‖/2) : ‖h‖ ≤ 2*‖B‖*‖k‖ := by
  nlinarith [norm_sub_norm_le h (B k),B.le_opNorm k]
abbrev InverseIncrementEstimate := @p053_l17 -- 53:17-33 The half-contraction estimate bounds inverse increments uniformly.

theorem theorem_8_5_1 {U : Set X} (hu : IsOpen U) {p : X} (hp : p ∈ U)
    {f : X → Y} (c : ContDiffOn ℝ 1 f U) (A : X ≃L[ℝ] Y)
    (d : HasFDerivAt f A.toContinuousLinearMap p) :
    ∃ (V : Set X) (W : Set Y) (g : Y → X), IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ V ⊆ U ∧
      f '' V = W ∧ MapsTo g W V ∧ LeftInvOn g f V ∧ RightInvOn g f W ∧ ContDiffOn ℝ 1 g W ∧
      ∀ x ∈ V, (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ X ∧
        (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ Y := by
  have cp := c.contDiffAt (hu.mem_nhds hp)
  let e := cp.toOpenPartialHomeomorph f d one_ne_zero
  have hs : p ∈ e.source := cp.mem_toOpenPartialHomeomorph_source d one_ne_zero
  have ct : ContDiffAt ℝ 1 e.symm (f p) := cp.to_localInverse d one_ne_zero
  obtain ⟨B,hB,oB,pB⟩ := mem_nhds_iff.mp (ct.eventually (by simp))
  let W := (e.target ∩ e.symm ⁻¹' U) ∩ B
  let V := e.source ∩ e ⁻¹' W
  have ow : IsOpen W := (e.isOpen_inter_preimage_symm hu).inter oB
  have ov : IsOpen V := e.isOpen_inter_preimage ow
  have gmap : MapsTo e.symm W V := fun y hy =>
    ⟨e.map_target hy.1.1,show e (e.symm y) ∈ W by rw [e.right_inv hy.1.1]; exact hy⟩
  have vu : V ⊆ U := by
    intro x hx
    have a : e.symm (e x) ∈ U := (show e x ∈ W from hx.2).1.2
    rwa [e.left_inv hx.1] at a
  have mem : p ∈ V := ⟨hs,⟨e.map_source hs,show e.symm (e p) ∈ U by rwa [e.left_inv hs]⟩,pB⟩
  have l : LeftInvOn e.symm f V := fun _ h => e.left_inv h.1
  have r : RightInvOn e.symm f W := fun _ h => e.right_inv h.1.1
  have cd : ContDiffOn ℝ 1 e.symm W := fun y hy => (show ContDiffAt ℝ 1 e.symm y from hB hy.2).contDiffWithinAt
  refine ⟨V,W,e.symm,ov,ow,mem,vu,Subset.antisymm (image_subset_iff.mpr fun _ h => h.2)
    (fun y hy => ⟨e.symm y,gmap hy,r hy⟩),gmap,l,r,cd,?_⟩
  intro x hx
  have hw : f x ∈ W := hx.2
  have a := (c.contDiffAt (hu.mem_nhds (vu hx))).differentiableAt one_ne_zero
  have b := (cd.contDiffAt (ow.mem_nhds hw)).differentiableAt one_ne_zero
  have av : DifferentiableAt ℝ f (e.symm (f x)) := by rwa [l hx]
  have ea : e.symm ∘ f =ᶠ[𝓝 x] id := (eventually_mem_set.mpr (ov.mem_nhds hx)).mono fun _ h => l h
  have eb : f ∘ e.symm =ᶠ[𝓝 (f x)] id := (eventually_mem_set.mpr (ow.mem_nhds hw)).mono fun _ h => r h
  constructor
  · rw [← fderiv_comp x b a,ea.fderiv_eq]; exact (hasFDerivAt_id _).fderiv
  · have k := fderiv_comp (f x) av b
    rw [eb.fderiv_eq,l hx] at k
    exact k.symm.trans (hasFDerivAt_id _).fderiv
abbrev LocalSmoothInverse := @theorem_8_5_1 -- 51:6-54:5 Shrink the chart on both sides and differentiate both identities throughout the open neighborhoods.

theorem corollary_8_5_2 {U V : Set X} (hu : IsOpen U) {f : X → Y}
    (c : ContDiffOn ℝ 1 f U) (d : ∀ x ∈ U, ∃ A : X ≃L[ℝ] Y, HasFDerivAt f A.toContinuousLinearMap x)
    (hv : IsOpen V) (s : V ⊆ U) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨A,ha⟩ := d x (s hx)
  obtain ⟨D,W,_,_,ow,h,q,e,_⟩ := theorem_8_5_1 hv hx (c.mono s) A ha
  subst W
  exact mem_of_superset (ow.mem_nhds (mem_image_of_mem _ h)) (image_mono q)
abbrev RegularMapsAreOpen := @corollary_8_5_2 -- 54:6-12 A local inverse at each point supplies an image neighborhood without global injectivity.

theorem p054_l54 {f : X → Y} {p : X} (c : ContDiffAt ℝ 1 f p) (A : X ≃L[ℝ] Y)
    (h : HasFDerivAt f A.toContinuousLinearMap p) :
    ∃ g : Y → X, ContDiffAt ℝ 1 g (f p) ∧
      ∀ᶠ y in 𝓝 (f p), y - f (g y) = 0 := by
  let e := c.toOpenPartialHomeomorph f h one_ne_zero
  refine ⟨e.symm,c.to_localInverse h one_ne_zero,?_⟩
  filter_upwards [e.open_target.mem_nhds (c.image_mem_toOpenPartialHomeomorph_target h one_ne_zero)] with y hy
  exact sub_eq_zero.mpr (e.right_inv hy).symm
abbrev InversionAsImplicitEquation := @p054_l54 -- 54:52-57 Rearranging the inverse identity gives an implicit equation with the output as parameter.

theorem p054_l58 : ¬∃ y : ℝ, (fun p : ℝ × ℝ => p.1) (1,y) = 0 := by simp
abbrev MissingVariable := p054_l58 -- 54:58-59 An equation independent of the unknown can fail to have a solution.

abbrev p055_l07 := @WithLp.prodContinuousLinearEquiv
abbrev SplitCoordinates := @p055_l07 -- 55:7-9 The L2 pair and the split product are continuously linearly equivalent.
theorem p055_l08 (A : X × Y →L[ℝ] Y) (x : X) (y : Y) :
    A (x,y) = (A ∘L .inl ℝ X Y) x + (A ∘L .inr ℝ X Y) y := by
  change A (x,y) = A (x,0) + A (0,y)
  rw [← map_add]
  simp
abbrev LinearBlockColumns := @p055_l08 -- 55:8-9 A linear map on the split variables decomposes into its two restrictions.

abbrev p056_l12 := @WithLp.prod_norm_sq_eq_of_L2
abbrev JointEuclideanNorm := @p056_l12 -- 56:12-14 The square of the joint length is the sum of the two squared block lengths.

theorem proposition_8_5_5 (A : X →L[ℝ] Y) (B : Y ≃L[ℝ] Y) (x : X) (y : Y) :
    A x+B y = 0 ↔ y = -B.symm (A x) := by
  constructor
  · intro h
    apply B.injective
    rw [map_neg,B.apply_symm_apply]
    exact (add_eq_zero_iff_neg_eq.mp h).symm
  · intro h
    rw [h,map_neg,B.apply_symm_apply,add_neg_cancel]
abbrev LinearImplicitSolution := @proposition_8_5_5 -- 55:10-17 Moving the first block to the other side determines the second input uniquely.

theorem p055_l16 (A : X →L[ℝ] Y) (B : Y ≃L[ℝ] Y) :
    LeftInverse (fun p : X × Y => (p.1,B.symm (p.2-A p.1)))
      (fun p : X × Y => (p.1,A p.1 + B p.2)) ∧
    RightInverse (fun p : X × Y => (p.1,B.symm (p.2-A p.1)))
      (fun p : X × Y => (p.1,A p.1 + B p.2)) := by
  constructor <;> rintro ⟨x,y⟩ <;> simp
abbrev TriangularInverse := @p055_l16 -- 55:16-17 The augmented block map has an explicit inverse retaining the input parameter.

theorem p056_l55 {f : X × Y → Y} {p : X × Y} {D : X × Y →L[ℝ] Y}
    (d : HasFDerivAt f D p) (B : Y ≃L[ℝ] Y)
    (e : D ∘L .inr ℝ X Y = B.toContinuousLinearMap) :
    HasFDerivAt (fun z => (z.1,f z)) ((ContinuousLinearMap.fst ℝ X Y).prod D) p ∧
    Bijective ((ContinuousLinearMap.fst ℝ X Y).prod D) := by
  refine ⟨hasFDerivAt_fst.prodMk d,?_⟩
  have t : ⇑((ContinuousLinearMap.fst ℝ X Y).prod D) =
      fun z : X × Y => (z.1,(D ∘L .inl ℝ X Y) z.1 + B z.2) := by
    funext z
    exact Prod.ext rfl ((p055_l08 D z.1 z.2).trans (by rw [e]; rfl))
  rw [t]
  obtain ⟨l,r⟩ := p055_l16 (D ∘L .inl ℝ X Y) B
  exact ⟨l.injective,r.surjective⟩
abbrev AugmentedDerivative := @p056_l55 -- 56:55-62 Retaining the first input gives a bijective block derivative when the second block is invertible.

theorem theorem_8_5_6 {U : Set (X × Y)} (hu : IsOpen U) {p : X} {q : Y} (hp : (p,q) ∈ U)
    {f : X × Y → Y} (c : ContDiffOn ℝ 1 f U) (h : f (p,q) = 0)
    (d : (fderiv ℝ f (p,q) ∘L .inr ℝ X Y).IsInvertible) :
    ∃ (W : Set X) (T : Set Y) (g : X → Y), IsOpen W ∧ IsOpen T ∧ p ∈ W ∧ q ∈ T ∧
      W ×ˢ T ⊆ U ∧ MapsTo g W T ∧ g p = q ∧ ContDiffOn ℝ 1 g W ∧
      (∀ x ∈ W, ∀ y ∈ T, f (x,y) = 0 ↔ g x = y) ∧
      HasFDerivAt g (-(fderiv ℝ f (p,q) ∘L .inr ℝ X Y).inverse ∘L
        (fderiv ℝ f (p,q) ∘L .inl ℝ X Y)) p := by
  have a := c.contDiffAt (hu.mem_nhds hp)
  let g := a.implicitFunction one_ne_zero d
  have eg : g p = q := a.implicitFunction_apply_self one_ne_zero d
  have cg : ContDiffAt ℝ 1 g p := a.contDiffAt_implicitFunction one_ne_zero d
  have k : ∀ᶠ z in 𝓝 (p,q), z ∈ U ∧ (f z = 0 ↔ g z.1 = z.2) := by
    filter_upwards [hu.mem_nhds hp,a.eventually_apply_eq_iff_implicitFunction one_ne_zero d] with z hz he
    exact ⟨hz,by rwa [← h]⟩
  obtain ⟨V,T,ov,pv,ot,qt,s⟩ := mem_nhds_prod_iff'.mp k
  have t : ∀ᶠ x in 𝓝 p, g x ∈ T := cg.continuousAt.tendsto.eventually (ot.mem_nhds (eg.symm ▸ qt))
  obtain ⟨W,b,ow,pw⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr (ov.mem_nhds pv)).and
    (t.and (cg.eventually (by simp))))
  refine ⟨W,T,g,ow,ot,pw,qt,fun z hz => (s ⟨(b hz.1).1,hz.2⟩).1,fun _ hx => (b hx).2.1,
    eg,fun x hx => (show ContDiffAt ℝ 1 g x from (b hx).2.2).contDiffWithinAt,fun x hx y hy => (s ⟨(b hx).1,hy⟩).2,?_⟩
  exact (a.hasStrictFDerivAt_implicitFunction one_ne_zero d).hasFDerivAt
abbrev LocalImplicitGraph := @theorem_8_5_6 -- 55:18-57:42 A nonsingular unknown block gives a unique graph on an open rectangle and its signed block derivative.

theorem p057_l79 {f : X × Y → Y} {p : X} {q : Y} (h : ContDiffAt ℝ 1 f (p,q))
    (d : (fderiv ℝ f (p,q) ∘L .inr ℝ X Y).IsInvertible) :
    ∃ G : Y → X → Y, ∀ᶠ a : Y × X in 𝓝 (f (p,q),p), f (a.2,G a.1 a.2) = a.1 := by
  let D := (h.hasStrictFDerivAt one_ne_zero).implicitFunctionDataOfProdDomain d
  refine ⟨fun s x => (D.implicitFunction s x).2,?_⟩
  filter_upwards [D.leftFun_implicitFunction,D.rightFun_implicitFunction] with a hl hr
  change f (D.implicitFunction a.1 a.2) = a.1 at hl
  change (D.implicitFunction a.1 a.2).1 = a.2 at hr
  exact (congrArg f (show (a.2,(D.implicitFunction a.1 a.2).2) = D.implicitFunction a.1 a.2 from Prod.ext hr.symm rfl)).trans hl
abbrev VaryRightHandSide := @p057_l79 -- 57:79-81 The same construction solves a family of nearby equations, not just the zero fiber.
abbrev remark_8_5_8 := @ContDiffAt.contDiffAt_implicitFunction
abbrev ImplicitRegularity := @remark_8_5_8 -- 57:82-84 Implicit solutions inherit any prescribed positive differentiability order.

end Lebl.BasicAnalysis2.Chapter08
