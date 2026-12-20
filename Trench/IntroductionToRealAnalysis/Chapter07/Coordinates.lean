import Trench.IntroductionToRealAnalysis.Chapter07.Boundaries

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Matrix Real WithLp
open scoped Classical Matrix

def plain {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : X (Fin n)) : X (Fin n) := ofLp (g (toLp 2 x))

lemma plainJac {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : X (Fin n)}
    (p : HasFDerivAt g (Chapter06.act A) (toLp 2 x)) :
    Jac (plain g) x = Chapter06.J g (toLp 2 x) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have v : HasFDerivAt (plain g) A.toLin'.toContinuousLinearMap x := by
    have w := e.toContinuousLinearMap.hasFDerivAt.comp x
      (p.comp x e.symm.toContinuousLinearMap.hasFDerivAt)
    convert! w using 1 <;> ext u i <;> rfl
  rw [Jac,p134_l65,v.fderiv,Chapter06.J,Chapter06.p394_l40,Chapter06.valueOfDerivative p]
  exact LinearMap.det_toLin' A

abbrev p515_l23 := plain Chapter06.polar
abbrev p517_l34 := plain Chapter06.latitude
theorem p513_l03 (x : Plane) : Jac p515_l23 x = x 0 :=
  (plainJac (Chapter06.exercise_6_2_14_a (toLp 2 x)).1).trans
    (Chapter06.exercise_6_2_14_a (toLp 2 x)).2

theorem p517_l48 (x : X (Fin 3)) : Jac p517_l34 x = (x 0)^2*cos (x 2) :=
  (plainJac (Chapter06.exercise_6_2_14_b (toLp 2 x)).1).trans
    (Chapter06.exercise_6_2_14_b (toLp 2 x)).2

theorem p515_l31 {s : Set Plane} (c : IsCompact s) (j : Jordan s)
    (i : InjOn p515_l23 (interior s)) (p : ∀ x ∈ s, 0 ≤ x 0)
    (m : Jordan (p515_l23 '' s)) {f : Plane → ℝ} (v : ContinuousOn f (p515_l23 '' s)) :
    OnRegion (p515_l23 '' s) f ∧ OnRegion s (fun x => f (p515_l23 x)*x 0) ∧
    RegionInt (p515_l23 '' s) f = RegionInt s (fun x => f (p515_l23 x)*x 0) := by
  have d : ContDiff ℝ 1 p515_l23 := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp [p515_l23,plain,Chapter06.polar] <;> fun_prop
  obtain ⟨r,w,e⟩ := substituteInterior c j isOpen_univ (subset_univ _) d.contDiffOn i m v
  have a : (s.indicator fun x => f (p515_l23 x)*|Jac p515_l23 x|) =
      s.indicator (fun x => f (p515_l23 x)*x 0) := by
    ext x; by_cases h : x ∈ s
    · simp [h,p513_l03,abs_of_nonneg (p x h)]
    simp [h]
  exact ⟨r,by simpa only [OnRegion,definition_10_5_4,a] using w,
    by simpa only [RegionInt,p125_l03,a] using e⟩

theorem p517_l70 {s : Set (X (Fin 3))} (c : IsCompact s) (j : Jordan s)
    (i : InjOn p517_l34 (interior s)) (p : ∀ x ∈ s, 0 ≤ x 0 ∧ x 2 ∈ Icc (-(π/2)) (π/2))
    (m : Jordan (p517_l34 '' s)) {f : X (Fin 3) → ℝ} (v : ContinuousOn f (p517_l34 '' s)) :
    OnRegion (p517_l34 '' s) f ∧ OnRegion s (fun x => f (p517_l34 x)*((x 0)^2*cos (x 2))) ∧
    RegionInt (p517_l34 '' s) f = RegionInt s (fun x => f (p517_l34 x)*((x 0)^2*cos (x 2))) := by
  have d : ContDiff ℝ 1 p517_l34 := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp [p517_l34,plain,Chapter06.latitude] <;> fun_prop
  obtain ⟨r,w,e⟩ := substituteInterior c j isOpen_univ (subset_univ _) d.contDiffOn i m v
  have a : (s.indicator fun x => f (p517_l34 x)*|Jac p517_l34 x|) =
      s.indicator (fun x => f (p517_l34 x)*((x 0)^2*cos (x 2))) := by
    ext x; by_cases h : x ∈ s
    · simp only [indicator_of_mem h,p517_l48,abs_of_nonneg (mul_nonneg (sq_nonneg (x 0)) (cos_nonneg_of_mem_Icc (p x h).2))]
    simp [h]
  exact ⟨r,by simpa only [OnRegion,definition_10_5_4,a] using w,
    by simpa only [RegionInt,p125_l03,a] using e⟩

theorem p513_l26 : ¬ InjOn p515_l23 (planeBox 0 1 0 (2*π)) := by
  intro h
  have e := @h ![1,0]
    (by simp [planeBox,Pi.le_def,Fin.forall_fin_two,pi_pos.le])
    ![1,2*π]
    (by simp [planeBox,Pi.le_def,Fin.forall_fin_two,pi_pos.le])
    (by ext i; fin_cases i <;> simp [p515_l23,plain,Chapter06.polar])
  exact two_pi_pos.ne (congrFun e 1)

def radiusSq (x : Plane) := (x 0)^2+(x 1)^2
def annulus (a b : ℝ) := {x : Plane | radiusSq x ∈ Icc (a^2) (b^2)}

lemma polarSq (x : Plane) : radiusSq (p515_l23 x) = (x 0)^2 := by
  change (x 0*cos (x 1))^2+(x 0*sin (x 1))^2 = _
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

lemma annulusData {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    let s := planeBox a b 0 (2*π)
    p515_l23 '' s = annulus a b ∧ InjOn p515_l23 (interior s) ∧
      Jordan (annulus a b) := by
  intro s
  have E : p515_l23 '' s = annulus a b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change radiusSq (p515_l23 y) ∈ Icc (a^2) (b^2)
      rw [polarSq]
      constructor <;> nlinarith [show a ≤ y 0 from hy.1 0,show y 0 ≤ b from hy.2 0]
    intro k
    have v : 0 ≤ radiusSq x := by unfold radiusSq; positivity
    have w := sq_sqrt v
    obtain ⟨t,q,u,l⟩ := angleFor (x := x 0) (y := x 1) (sqrt_nonneg _) w.symm
    refine ⟨![√(radiusSq x),t],⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · fin_cases i
      · change a ≤ √(radiusSq x); nlinarith [k.1,sqrt_nonneg (radiusSq x)]
      exact q.1
    · fin_cases i
      · change √(radiusSq x) ≤ b; nlinarith [k.2]
      exact q.2
    ext i; fin_cases i; exact u; exact l
  refine ⟨E,?_,?_⟩
  · have v (x) (k : x ∈ interior s) : toLp 2 x ∈ Chapter06.sector 0 := by
      unfold s planeBox at k
      rw [← pi_univ_Icc,interior_pi_set finite_univ] at k
      simp only [interior_Icc] at k
      exact ⟨ha.trans_lt (k 0 trivial).1,(k 1 trivial).1.le,by simpa using (k 1 trivial).2⟩
    intro x hx y hy h
    have e := (Chapter06.p408_l13 0).injOn (v x hx) (v y hy)
      (show Chapter06.polar (toLp 2 x) = Chapter06.polar (toLp 2 y) from
        congrArg (toLp 2) h)
    exact congrArg ofLp e
  have d : Continuous p515_l23 := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [p515_l23,plain,Chapter06.polar] <;> fun_prop
  apply fromBoundary (by rw [← E]; exact (isCompact_Icc.image d).isBounded)
  apply levelBand radiusSq (a^2) (b^2) (by unfold radiusSq; fun_prop)
  intro u
  apply measure_mono_null _ (twoGraphs (fun x => u-x^2) (by fun_prop))
  exact fun x hx => show (x 1)^2 = u-(x 0)^2 by linarith [show (x 0)^2+(x 1)^2 = u from hx]

lemma annulusIntegral {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) {f : Plane → ℝ}
    (h : ContinuousOn f (annulus a b)) :
    OnRegion (annulus a b) f ∧ RegionInt (annulus a b) f =
      ∫ x in planeBox a b 0 (2*π), f (p515_l23 x)*x 0 := by
  obtain ⟨E,i,m⟩ := annulusData ha hb
  rw [← E] at h m ⊢
  have j := fromBoundary (s := planeBox a b 0 (2*π)) isCompact_Icc.isBounded (boxNull _ _)
  obtain ⟨r,w,e⟩ := p515_l31 isCompact_Icc j i (fun x hx => ha.trans (hx.1 0)) m h
  exact ⟨r,e.trans (regionBridge j w)⟩

theorem p512_l27 : Jordan (ballOne (Fin 2)) ∧ Lebl.BasicAnalysis2.Chapter10.Content (ballOne (Fin 2)) = π := by
  have v := annulusIntegral le_rfl (show (0:ℝ) ≤ 1 from zero_le_one)
    (f := fun _ => 1) continuousOn_const
  have w : annulus 0 1 = ballOne (Fin 2) := by
    ext x; simp [annulus,radiusSq,ballOne,Fin.sum_univ_two]; intro; positivity
  rw [w] at v
  refine ⟨v.1,v.2.trans ?_⟩
  have h := pairIntegral 0 1 0 (2*π) id (fun _ => 1)
  simp only [id_eq,mul_one] at h
  simp only [one_mul]; refine h.trans ?_
  simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le two_pi_pos.le,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_id]
  ring

theorem example_7_3_2 :
    let f := fun x : Plane => (x 0)^2+x 1
    OnRegion (annulus 1 2) f ∧ RegionInt (annulus 1 2) f = 15*π/4 := by
  intro f
  obtain ⟨r,e⟩ := annulusIntegral zero_le_one (show (1:ℝ) ≤ 2 by norm_num)
    (f := f) (by unfold f; fun_prop)
  refine ⟨r,e.trans ?_⟩
  have v (x : Plane) : f (p515_l23 x)*x 0 =
      (x 0)^3*(cos (x 1))^2+(x 0)^2*sin (x 1) := by
    change ((x 0*cos (x 1))^2+x 0*sin (x 1))*x 0 = _
    ring
  simp_rw [v]
  rw [integral_add,pairIntegral 1 2 0 (2*π) (fun x => x^3) (fun u => cos u^2),
    pairIntegral 1 2 0 (2*π) (fun x => x^2) sin]
  · simp only [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show (1:ℝ) ≤ 2 by norm_num),
      ← intervalIntegral.integral_of_le two_pi_pos.le,integral_pow,integral_sin,integral_cos_sq,
      cos_two_pi,sin_two_pi,cos_zero,sin_zero]
    norm_num; ring
  all_goals apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop

abbrev PolarCoordinates := @p515_l23 -- 515:22-30
abbrev LatitudeCoordinates := @p517_l34 -- 517:32-47
abbrev PolarVolumeDensity := @p513_l03 -- 513:3-16
abbrev LatitudeVolumeDensity := @p517_l48 -- 517:48-69
abbrev PolarIntegralOnRightHalfPlane := @p515_l31 -- 515:31-43
abbrev LatitudeIntegralOnStandardRange := @p517_l70 -- 517:70-94
abbrev IdentifiedPolarEdges := @p513_l26 -- 513:26-29
abbrev UnitDiscByPolarIntegration := @p512_l27 -- 512:27-513:25
abbrev AnnularQuadraticMoment := @example_7_3_2 -- 515:44-516:62
end Trench.IntroductionToRealAnalysis.Chapter07
