import Trench.IntroductionToRealAnalysis.Chapter06.Implicit
import Trench.IntroductionToRealAnalysis.Chapter06.Charts
import Trench.IntroductionToRealAnalysis.Chapter05.Regions
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Matrix Real
open scoped Topology
open Chapter05 (E ray)
open Chapter05.Partials (coord axis)
variable {n m : ℕ} {F : E n × E m → E m} {x : E n} {u : E m}
  {A C : Mat m n} {B : Mat m m}

def rates (F : E n × E m → E m) (x : E n) (u : E m) (A : Mat m n) (B : Mat m m) :=
  ∀ (v : E n) (w : E m) (i : Fin m),
    HasDerivAt (fun t : ℝ => F (x+t • v,u+t • w) i) (act A v i + act B w i) 0

lemma blocks (r : rates F x u A B) : DX F (x,u) = A ∧ DU F (x,u) = B := by
  constructor
  · ext i j
    change lineDeriv ℝ (fun y => F (y,u) i) x (axis j) = _
    apply HasLineDerivAt.lineDeriv
    simpa [act_axis,HasLineDerivAt] using r (axis j) 0 i
  · ext i j
    change lineDeriv ℝ (fun y => F (x,y) i) u (axis j) = _
    apply HasLineDerivAt.lineDeriv
    simpa [act_axis,HasLineDerivAt] using r 0 (axis j) i

def graphFit (F : E n × E m → E m) (x : E n) (u : E m) (C : Mat m n) :=
  IsUnit (DU F (x,u)) ∧ ∃ g : E n → E m, ContDiffAt ℝ 1 g x ∧ fit g x u C ∧
    (∀ᶠ y in 𝓝 x, F (y,g y) = 0) ∧ (∀ᶠ z in 𝓝 (x,u), F z = 0 ↔ g z.1 = z.2)

lemma graphFit_of (c : ContDiffAt ℝ 1 F (x,u)) (z : F (x,u) = 0)
    (r : rates F x u A B) (b : B.det ≠ 0) (e : A+B*C = 0) : graphFit F x u C := by
  obtain ⟨S,k,o,h⟩ := mem_nhds_iff.mp (c.eventually (by simp))
  have t : ContDiffOn ℝ 1 F S := fun y hp => (show ContDiffAt ℝ 1 F y from k hp).contDiffWithinAt
  obtain ⟨a,f⟩ := blocks r
  obtain ⟨N,T,g,p,q,m,v,_,_,s,u0,d,w,j⟩ :=
    theorem_6_4_1 o h t z ((unit_det _).mpr (by rwa [f]))
  have l := j x m
  rw [u0,a,f,← solveBlock ((unit_det _).mpr b) e] at l
  have cg := d.contDiffAt (p.mem_nhds m)
  refine ⟨(unit_det _).mpr (by rwa [f]),g,cg,fitAt ?_ u0,
    (p.eventually_mem m).mono fun y hy => (w y hy _ (s hy)).mpr rfl,?_⟩
  · rw [← l]; exact error_iff.mp (p392_l73 (cg.differentiableAt one_ne_zero))
  · exact ((p.prod q).eventually_mem (show (x,u) ∈ N ×ˢ T from ⟨m,v⟩)).mono
      fun _ h => w _ h.1 _ h.2

lemma graphFit.unique {g : E n → E m} (t : graphFit F x u C) (c : ContinuousAt g x)
    (p : g x = u) (h : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) : HasFDerivAt g (act C) x := by
  obtain ⟨_,k,d,⟨_,e,_⟩,_,w⟩ := t
  have m : Tendsto (fun z => (z,g z)) (𝓝 x) (𝓝 (x,u)) := by
    rw [← p]; exact continuousAt_id.prodMk c
  have f : g =ᶠ[𝓝 x] k := ((m.eventually w).and h).mono fun _ a => (a.1.mp a.2).symm
  rw [← e]
  exact (error_iff.mp (p392_l73 (d.differentiableAt one_ne_zero))).congr_of_eventuallyEq f

def p436_l40 (f : E n → E m) (a : E n) (j : Fin m ↪ Fin n) := ((D f a).submatrix id j).det

def pack {p : ℕ} (σ : (Fin n ⊕ Fin m) ≃ Fin p) (z : E n × E m) : E p :=
  WithLp.toLp 2 fun i => Sum.elim (⇑z.1) (⇑z.2) (σ.symm i)

lemma packedAxis {p : ℕ} (σ : (Fin n ⊕ Fin m) ≃ Fin p) (j : Fin m) (t : ℝ) :
    pack σ (x,u+t • axis j) = pack σ (x,u)+t • axis (σ (.inr j)) := by
  ext i
  obtain ⟨k,rfl⟩ := σ.surjective i
  cases k <;> simp [pack,axis,EuclideanSpace.single_apply,Pi.single_apply,mul_ite]

theorem p437_l108 {p : ℕ} (σ : (Fin n ⊕ Fin m) ≃ Fin p) {f : E p → E m}
    (c : ContDiffAt ℝ 1 f (pack σ (x,u))) (z : f (pack σ (x,u)) = 0)
    (b : ((D f (pack σ (x,u))).submatrix id (fun j => σ (.inr j))).det ≠ 0) :
    ∃ g : E n → E m, g x = u ∧ ContDiffAt ℝ 1 g x ∧
      ∀ᶠ w in 𝓝 (x,u), f (pack σ w) = 0 ↔ g w.1 = w.2 := by
  have d : ContDiff ℝ 1 (pack σ) := by
    rw [contDiff_piLp]
    intro i
    obtain ⟨k,rfl⟩ := σ.surjective i
    cases k <;> simp [pack] <;> fun_prop
  have a : DU (f ∘ pack σ) (x,u) =
      (D f (pack σ (x,u))).submatrix id (fun j => σ (.inr j)) := by
    ext i j
    change deriv (fun t : ℝ => f (pack σ (x,u+t • axis j)) i) 0 =
      deriv (fun t : ℝ => f (pack σ (x,u)+t • axis (σ (.inr j))) i) 0
    simp only [packedAxis]
  obtain ⟨S,k,o,h⟩ := mem_nhds_iff.mp ((c.comp (x,u) d.contDiffAt).eventually (by simp))
  have s : ContDiffOn ℝ 1 (f ∘ pack σ) S := fun y m => (show ContDiffAt ℝ 1 (f ∘ pack σ) y from k m).contDiffWithinAt
  obtain ⟨N,T,g,l,r,m,v,_,_,_,e,t,q,_⟩ :=
    theorem_6_4_1 o h s z ((unit_det _).mpr (by rwa [a]))
  exact ⟨g,e,t.contDiffAt (l.mem_nhds m),
    ((l.prod r).eventually_mem (show (x,u) ∈ N ×ˢ T from ⟨m,v⟩)).mono fun _ p =>
      q _ p.1 _ p.2⟩

theorem example_6_4_6 {F : E 1 × E 2 → E 2} {x : E 1} {u : E 2}
    {S : Set (E 1 × E 2)} (o : IsOpen S) (h : (x,u) ∈ S) (c : ContDiffOn ℝ 1 F S)
    (z : F (x,u) = 0) (b : (DU F (x,u)).det ≠ 0) :
    ∃ g : E 1 → E 2, g x = u ∧ ContDiffAt ℝ 1 g x ∧
    ∀ᶠ y in 𝓝 x, F (y,g y) = 0 ∧ (DU F (y,g y)).det ≠ 0 ∧
      ∀ i, D g y i 0 = -((DU F (y,g y)).updateCol i (fun k => DX F (y,g y) k 0)).det /
        (DU F (y,g y)).det := by
  obtain ⟨N,T,g,p,_,m,_,s,k,l,e,d,w,_⟩ := theorem_6_4_1 o h c z ((unit_det _).mpr b)
  have t := (p.eventually_mem m).mono fun y hy => (w y hy _ (l hy)).mpr rfl
  refine ⟨g,e,d.contDiffAt (p.mem_nhds m),?_⟩
  filter_upwards [p.mem_nhds m,t,t.eventually_nhds] with y hy a r
  have q := (unit_det _).mp (k (y,g y) ⟨hy,l hy⟩)
  exact ⟨a,q,fun i => p437_l67 q (p432_l26
    ((c.contDiffAt (o.mem_nhds (s (show (y,g y) ∈ N ×ˢ T from ⟨hy,l hy⟩)))).differentiableAt one_ne_zero)
    ((d.contDiffAt (p.mem_nhds hy)).differentiableAt one_ne_zero) r) i 0⟩

theorem exercise_6_4_13_counterexample :
    let F := fun z : E 2 × E 3 => z.2-(!₂[0,0,1] : E 3)
    ContDiff ℝ 1 F ∧ F (0,!₂[0,0,1]) = 0 ∧
      (DU F (0,!₂[0,0,1])).det ≠ 0 ∧ F (0,!₂[1,0,1]) ≠ 0 := by
  intro F
  have d : DU F (0,!₂[0,0,1]) = 1 := by
    apply valueOfDerivative; rw [act_one]; exact (hasFDerivAt_id _).sub_const _
  refine ⟨by unfold F; fun_prop,sub_self _,by rw [d,det_one]; norm_num,?_⟩
  intro e
  have a := congrArg (fun v : E 3 => v 0) e
  norm_num [F] at a

theorem exercise_6_4_13_corrected {F : E 2 × E 3 → E 3} {x : E 2} {u : E 3}
    {S : Set (E 2 × E 3)} (o : IsOpen S) (h : (x,u) ∈ S) (c : ContDiffOn ℝ 1 F S)
    (z : F (x,u) = 0) (b : (DU F (x,u)).det ≠ 0) :
    ∃ g : E 2 → E 3, g x = u ∧ ContDiffAt ℝ 1 g x ∧
    ∀ᶠ y in 𝓝 x, F (y,g y) = 0 ∧ (DU F (y,g y)).det ≠ 0 ∧
      ∀ i j, D g y i j = -((DU F (y,g y)).updateCol i (fun k => DX F (y,g y) k j)).det /
        (DU F (y,g y)).det := by
  obtain ⟨N,T,g,p,_,m,_,s,k,l,e,d,w,_⟩ := theorem_6_4_1 o h c z ((unit_det _).mpr b)
  have t := (p.eventually_mem m).mono fun y hy => (w y hy _ (l hy)).mpr rfl
  refine ⟨g,e,d.contDiffAt (p.mem_nhds m),?_⟩
  filter_upwards [p.mem_nhds m,t,t.eventually_nhds] with y hy a r
  have q := (unit_det _).mp (k (y,g y) ⟨hy,l hy⟩)
  exact ⟨a,q,p437_l67 q (p432_l26
    ((c.contDiffAt (o.mem_nhds (s (show (y,g y) ∈ N ×ˢ T from ⟨hy,l hy⟩)))).differentiableAt one_ne_zero)
    ((d.contDiffAt (p.mem_nhds hy)).differentiableAt one_ne_zero) r)⟩

theorem exercise_6_4_17_corrected {q : ℕ} (p : 0 < q)
    (c : ContDiffAt ℝ q F (x,u)) (b : IsUnit (DU F (x,u))) (z : F (x,u) = 0)
    {g : E n → E m} (t : ContinuousAt g x) (v : g x = u)
    (h : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) : ContDiffAt ℝ q g x := by
  have nz : (q : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.ne'
  have d : (fderiv ℝ F (x,u) ∘L .inr ℝ (E n) (E m)).IsInvertible := by
    rw [lastBlock (c.differentiableAt nz)]; exact actInvertible ((unit_det _).mp b)
  have w : Tendsto (fun y => (y,g y)) (𝓝 x) (𝓝 (x,u)) := by
    rw [← v]; exact continuousAt_id.prodMk t
  apply (c.contDiffAt_implicitFunction nz d).congr_of_eventuallyEq
  filter_upwards [h,w.eventually (c.eventually_apply_eq_iff_implicitFunction nz d)] with y e i
  exact (i.mp (e.trans z.symm)).symm

private lemma criticalImage {f : E n → E n} {φ : E n → ℝ} {x : E n}
    (c : DifferentiableAt ℝ f x) (d : DifferentiableAt ℝ φ (f x))
    (e : φ ∘ f =ᶠ[𝓝 x] fun _ => 0)
    (b : 0 < ∑ j, (Chapter05.Partials.part φ (f x) j)^2) : J f x = 0 := by
  by_contra j
  obtain ⟨L,l⟩ := asEquiv c j
  have h := d.hasFDerivAt
  have r := (h.comp x l).unique ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq e)
  have a (i) : Chapter05.Partials.part φ (f x) i = 0 := by
    have w := congrArg (fun g : E n →L[ℝ] ℝ => g (L.symm (axis i))) r
    exact (h.hasLineDerivAt (axis i)).lineDeriv.trans (by simpa using w)
  simpa [a] using b

theorem exercise_6_4_20 {f : E n → E n} {φ : E n → ℝ} {S T : Set (E n)}
    (s : Chapter05.definition_5_1_21 S) (c : p395_l32 f S)
    (d : ∀ y ∈ T, DifferentiableAt ℝ φ y)
    (m : MapsTo f S T) (z : ∀ x ∈ S, φ (f x) = 0)
    (b : ∀ y ∈ T, 0 < ∑ j, (Chapter05.Partials.part φ y j)^2)
    (x : E n) (hx : x ∈ S) : J f x = 0 := by
  obtain ⟨U,o,i,h⟩ := c
  have t (y) (hy : y ∈ S) := h.contDiffAt (o.mem_nhds (i hy))
  have v : ContinuousOn (J f) S := by
    have a : ContinuousOn (fun y => (fderiv ℝ f y).det) S := fun y hy =>
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((t y hy).continuousAt_fderiv one_ne_zero)).continuousWithinAt
    apply a.congr
    intro y hy
    dsimp only
    rw [← p392_l03 ((t y hy).differentiableAt one_ne_zero)]
    change (D f y).det = (D f y).toEuclideanLin.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
  have q : EqOn (J f) (fun _ => 0) (interior S) := by
    intro y hy
    have a := interior_subset hy
    exact criticalImage ((t y a).differentiableAt one_ne_zero) (d _ (m a))
      ((isOpen_interior.eventually_mem hy).mono fun _ hw => z _ (interior_subset hw)) (b _ (m a))
  exact q.of_subset_closure v continuousOn_const interior_subset (Chapter05.p307_l22 s).2 hx

abbrev OrderedJacobianMinor := @p436_l40 -- 436:40-80
abbrev ReorderVariablesBeforeApplyingImplicitTheorem := @p437_l108 -- 437:108-117
abbrev TwoUnknownsOverOneParameter := @example_6_4_6 -- 438:3-69
abbrev DistinctInitialCoordinates := @exercise_6_4_13_counterexample -- 443:3-17
abbrev SixOrderedReplacementRatios := @exercise_6_4_13_corrected -- 443:3-17
abbrev HigherRegularityOfImplicitGraphs := @exercise_6_4_17_corrected -- 443:44-47
abbrev RegularLevelConstraintForcesZeroJacobian := @exercise_6_4_20 -- 444:17-37

end Trench.IntroductionToRealAnalysis.Chapter06
