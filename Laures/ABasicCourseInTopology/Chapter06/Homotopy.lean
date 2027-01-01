import Laures.ABasicCourseInTopology.Chapter06.Loops
import Laures.ABasicCourseInTopology.Chapter06.Components
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open ContinuousMap ZerothHomotopy CategoryTheory
open scoped unitInterval
universe u
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem p119_l11 [LocallyCompactSpace X] (p : I → C(X,Y)) :
    Continuous p ↔ Continuous (fun z : I × X => p z.1 z.2) :=
  ⟨fun h => continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd),
    ContinuousMap.continuous_of_continuous_uncurry p⟩
abbrev JointContinuityTest := @p119_l11

abbrev definition_6_3_1 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] := C(I × X,Y)
abbrev CylinderMap := definition_6_3_1

abbrev definition_6_3_1_relation (f g : C(X,Y)) := f.Homotopic g
abbrev HomotopyRelation := @definition_6_3_1_relation

def p119_l17 {f g : C(X,Y)} (H : f.Homotopy g) : Path f g :=
  ⟨H.curry,H.curry_zero,H.curry_one⟩
abbrev HomotopyAdjoint := @p119_l17

theorem figure_6_3 (f g : C(X,Y)) : f.Homotopic g ↔
    ∃ F : CylinderMap X Y, (∀ x, F (0,x) = f x) ∧ ∀ x, F (1,x) = g x :=
  ⟨fun ⟨H⟩ => ⟨H.toContinuousMap,H.map_zero_left,H.map_one_left⟩,
    fun ⟨F,h,k⟩ => ⟨⟨F,h,k⟩⟩⟩
abbrev CylinderEndpointTest := @figure_6_3

def example_6_3_2 (t : I) : C(X,I × X) := ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩
abbrev TimeSlice := @example_6_3_2

def example_6_3_2_id : Homotopy (example_6_3_2 (X := X) 0) (example_6_3_2 1) :=
  ⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩
abbrev IdentityCylinderHomotopy := @example_6_3_2_id

def p120_l11 (F : CylinderMap X Y) :
    Homotopy (F.comp (example_6_3_2 0)) (F.comp (example_6_3_2 1)) :=
  ⟨F,fun _ => rfl,fun _ => rfl⟩
abbrev HomotopyBetweenRestrictions := @p120_l11

def example_6_3_3 (f g : C(X,ℝ)) : f.Homotopy g := Homotopy.affine f g
abbrev RealInterpolation := @example_6_3_3

theorem figure_6_4 (f g : C(X,ℝ)) (t : I) (x : X) :
    example_6_3_3 f g (t,x) = (1 - t.val)*f x + t.val*g x := by
  change AffineMap.lineMap (f x) (g x) t.val = _
  simp [AffineMap.lineMap_apply]
  <;> ring
abbrev InterpolationFormula := @figure_6_4

def example_6_3_3_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : Convex ℝ S) (f g : C(X,S)) : f.Homotopy g where
  toFun z := ⟨(1-z.1.val) • (f z.2).val + z.1.val • (g z.2).val,
    hs (f z.2).property (g z.2).property (sub_nonneg.mpr z.1.property.2)
      z.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)
abbrev ConvexInterpolation := @example_6_3_3_convex

theorem theorem_6_3_4 : Equivalence (fun f g : C(X,Y) => f.Homotopic g) :=
  Homotopic.equivalence
abbrev HomotopyEquivalenceRelation := @theorem_6_3_4

def p121_l06 {f g h : C(X,Y)} (F : f.Homotopy g) (G : g.Homotopy h) : f.Homotopy h :=
  F.trans G
abbrev ConcatenateHomotopies := @p121_l06
def p121_l15 {f g : C(X,Y)} (F : f.Homotopy g) : g.Homotopy f := F.symm
abbrev ReverseHomotopy := @p121_l15
def p121_l17 (f : C(X,Y)) : f.Homotopy f := Homotopy.refl f
abbrev ConstantHomotopy := @p121_l17

def homRelation (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X,Y) :=
  ⟨Homotopic,theorem_6_3_4⟩
abbrev definition_6_3_5 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Quotient (homRelation X Y)
abbrev Classes := definition_6_3_5
def classOf (f : C(X,Y)) : Classes X Y := Quotient.mk _ f

theorem p121_l23 (f g : C(X,Y)) : classOf f = classOf g ↔ f.Homotopic g :=
  Quotient.eq
abbrev HomotopyClassEquality := @p121_l23

abbrev definition_6_3_5_null (f : C(X,Y)) := f.Nullhomotopic
abbrev NullMap := @definition_6_3_5_null

theorem joinedMaps [LocallyCompactSpace X] (f g : C(X,Y)) : f.Homotopic g ↔ Joined f g := by
  refine ⟨fun ⟨H⟩ => ⟨p119_l17 H⟩,?_⟩
  rintro ⟨p⟩
  exact ⟨⟨p.toContinuousMap.uncurry,fun x => DFunLike.congr_fun p.source x,
    fun x => DFunLike.congr_fun p.target x⟩⟩

def classComponents [LocallyCompactSpace X] : Classes X Y ≃ Components C(X,Y) where
  toFun := Quotient.lift mk (fun f g h => sound ((joinedMaps f g).mp h).somePath)
  invFun := ZerothHomotopy.lift classOf fun f g p => (p121_l23 f g).mpr ((joinedMaps f g).mpr ⟨p⟩)
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv q := by obtain ⟨f,rfl⟩ := ZerothHomotopy.mk_surjective q; rfl

theorem p121_l29 [Nonempty X] (a b : Y) :
    (ContinuousMap.const X a).Homotopic (ContinuousMap.const X b) ↔ Joined a b := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.evalAt (Classical.arbitrary X)⟩
  · rintro ⟨p⟩
    exact ⟨⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩⟩
abbrev ConstantMapsJoined := @p121_l29

def example_6_3_6_point : Classes Unit X ≃ Components X where
  toFun := Quotient.lift (fun f => mk (f ())) (by
    intro f g h
    obtain ⟨H⟩ := (show f.Homotopic g from h)
    exact sound (H.evalAt ()))
  invFun := ZerothHomotopy.lift (fun x => classOf (ContinuousMap.const Unit x))
    fun _ _ p => (p121_l23 _ _).mpr ((p121_l29 _ _).mpr ⟨p⟩)
  left_inv q := Quotient.inductionOn q fun f =>
    congrArg classOf (ContinuousMap.ext fun x => congrArg f (Subsingleton.elim () x))
  right_inv q := by obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective q; rfl
abbrev PointClasses := @example_6_3_6_point

def example_6_3_6_circle : Classes Circle X ≃ Components (FreeLoops X) := classComponents
abbrev FreeLoopClasses := @example_6_3_6_circle
def example_6_3_6_interval : Classes I X ≃ Components (Paths X) := classComponents
abbrev IntervalClasses := @example_6_3_6_interval

theorem theorem_6_3_7 {f f' : C(X,Y)} {g g' : C(Y,Z)} (hf : f.Homotopic f')
    (hg : g.Homotopic g') : (g.comp f).Homotopic (g'.comp f') := hg.comp hf
abbrev HomotopyRespectsComposition := @theorem_6_3_7

theorem theorem_6_3_11 {f g : C(X,Y)} (h : f.Homotopic g) : p114_l21 f = p114_l21 g := by
  obtain ⟨H⟩ := h
  funext c
  obtain ⟨x,rfl⟩ := mk_surjective c
  exact sound (H.evalAt x)
abbrev HomotopicComponentMaps := @theorem_6_3_11

def p124_l26 (e : X ≃ₕ Y) : Components X ≃ Components Y where
  toFun := p114_l21 e.toFun
  invFun := p114_l21 e.invFun
  left_inv c := by
    obtain ⟨x,rfl⟩ := mk_surjective c
    exact congrFun (theorem_6_3_11 e.left_inv) (mk x)
  right_inv c := by
    obtain ⟨x,rfl⟩ := mk_surjective c
    exact congrFun (theorem_6_3_11 e.right_inv) (mk x)
abbrev ComponentsHomotopyInvariant := @p124_l26

theorem p124_l08 : Nonempty (Components I) ∧ Subsingleton (Components I) :=
  pathConnectedSpace_iff_zerothHomotopy.mp (isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩))
abbrev IntervalSingleComponent := p124_l08

theorem p124_l11 (s t : I) : Function.Bijective (p114_l21 (ContinuousMap.snd : C(I × X,X))) ∧
    p114_l21 (example_6_3_2 (X := X) s) = p114_l21 (example_6_3_2 t) := by
  letI := p124_l08.2
  have inj : Function.Injective (p114_l21 (ContinuousMap.snd : C(I × X,X))) :=
    fun _ _ h => theorem_6_2_9.injective (Prod.ext (Subsingleton.elim _ _) h)
  refine ⟨⟨inj,remark_6_2_8 _ fun x => ⟨(s,x),rfl⟩⟩,?_⟩
  funext c
  obtain ⟨x,rfl⟩ := mk_surjective c
  exact inj rfl
abbrev CylinderProjectionAndSlices := @p124_l11

-- `[Nonempty X]` added because of Errata Laures-017.
theorem exercise_6_3_102_corrected [Nonempty X] :
    (∀ f g : C(X,Y), f.Nullhomotopic → g.Nullhomotopic → f.Homotopic g) ↔ PairwiseJoined Y := by
  refine ⟨fun h a b => (p121_l29 (X := X) a b).mp
    (h _ _ (nullhomotopic_of_constant a) (nullhomotopic_of_constant b)),?_⟩
  rintro h f g ⟨a,ha⟩ ⟨b,hb⟩
  exact ha.trans (((p121_l29 a b).mpr (h a b)).trans hb.symm)
abbrev NullMapsOnInhabitedDomain := @exercise_6_3_102_corrected

theorem exercise_6_3_102_counterexample :
    (∀ f g : C(Empty,Bool), f.Nullhomotopic → g.Nullhomotopic → f.Homotopic g) ∧
    ¬ PairwiseJoined Bool := by
  refine ⟨fun f g _ _ => ?_,fun h => Bool.false_ne_true.symm (p113_l26 (ContinuousMap.id Bool)
    (h true false))⟩
  rw [show f = g from ContinuousMap.ext fun x => nomatch x]
abbrev EmptyDomainNullMaps := exercise_6_3_102_counterexample

theorem exercise_6_3_103 : ContractibleSpace X ↔ (ContinuousMap.id X).Nullhomotopic :=
  contractible_iff_id_nullhomotopic X
abbrev IdentityContractionTest := @exercise_6_3_103

end Laures.ABasicCourseInTopology.Chapter06
