import Trench.IntroductionToRealAnalysis.Chapter07.Radial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Real Set Matrix
open scoped Classical Matrix

private lemma productBoundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (frontier {z : Plane | z 0*z 1 ∈ Icc a b}) = 0 := by
  have L (t : ℝ) (p : 0 < t) : volume {z : Plane | z 0*z 1 = t} = 0 := by
    have q : volume {z : ℝ × ℝ | z.2 = t/z.1} = 0 := by
      rw [Measure.volume_eq_prod]
      apply Measure.measure_prod_null_of_ae_null
        (measurableSet_graph (show Measurable (fun x : ℝ => t/x) by fun_prop))
      exact Filter.Eventually.of_forall fun x => measure_singleton (t/x)
    rw [← (volume_preserving_finTwoArrow ℝ).map_eq,MeasurableEquiv.map_apply] at q
    apply measure_mono_null _ q
    intro x h
    change x 0*x 1 = t at h
    change x 1 = t/x 0
    exact (eq_div_iff (show x 0 ≠ 0 by intro e; rw [e,zero_mul] at h; exact p.ne h)).mpr
      ((mul_comm _ _).trans h)
  have c : Continuous (fun x : Plane => x 0*x 1) := by fun_prop
  apply null_frontier_inter (s := {x : Plane | a ≤ x 0*x 1}) (s' := {x : Plane | x 0*x 1 ≤ b})
  · exact measure_mono_null ((frontier_le_subset_eq continuous_const c).trans
      (fun _ h => Eq.symm h)) (L a ha)
  exact measure_mono_null (frontier_le_subset_eq c continuous_const) (L b hb)

private lemma pullProduct {s : Set Plane} {a b c d : ℝ} {v : Plane → ℝ}
    {P Q : ℝ → ℝ} {f : Plane → ℝ} {m : ℝ}
    (k : IsCompact s) (n : volume (frontier s) = 0) (h : ContinuousOn f s)
    (h₁ : ∀ z ∈ s, z 0*z 1 ∈ Icc a b ∧ v z ∈ Icc c d)
    (h₂ : ∀ u ∈ Icc a b, ∀ w ∈ Icc c d, ∃ z ∈ s, z 0*z 1 = u ∧ v z = w)
    (i : ∀ x ∈ s, ∀ y ∈ s, x 0*x 1 = y 0*y 1 → v x = v y → x = y)
    (D : ∀ z ∈ s, ∃ r t : ℝ, ∃ l : Plane →L[ℝ] ℝ,
      HasFDerivAt v l z ∧ (∀ y, l y = r*y 0+t*y 1) ∧
      |z 1*t-z 0*r| * (P (z 0*z 1)*Q (v z)) = f z)
    (E : (∫ u in Icc a b, P u)*(∫ w in Icc c d, Q w) = m) :
    OnRegion s f ∧ RegionInt s f = m := by
  let g := fun z : Plane => ![z 0*z 1,v z]
  have e : g '' s = planeBox a b c d := by
    ext z; constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨⟨p,q⟩,l,r⟩ := h₁ x hx
      constructor <;> intro j <;> fin_cases j <;> assumption
    intro hz
    obtain ⟨x,hx,p,q⟩ := h₂ (z 0) ⟨hz.1 0,hz.2 0⟩ (z 1) ⟨hz.1 1,hz.2 1⟩
    exact ⟨x,hx,by ext j; fin_cases j <;> simp [g,p,q]⟩
  have inj : InjOn g s := fun x hx y hy H => i x hx y hy (congrFun H 0) (congrFun H 1)
  have der (z : Plane) (hz : z ∈ s) : DifferentiableAt ℝ g z ∧
      |Jac g z| * (P (g z 0)*Q (g z 1)) = f z := by
    obtain ⟨r,t,l,w,b₁,b₂⟩ := D z hz
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![z 1,z 0;r,t]
    have R : HasFDerivAt g A.toLin'.toContinuousLinearMap z := by
      rw [hasFDerivAt_pi']; intro j; fin_cases j
      · convert! (hasFDerivAt_apply (𝕜 := ℝ) 0 z).mul (hasFDerivAt_apply 1 z) using 1
        ext y; simp [A,mulVec,dotProduct,Fin.sum_univ_two]; ring
      convert! w using 1
      ext y; simp [A,mulVec,dotProduct,Fin.sum_univ_two,b₁]
    refine ⟨R.differentiableAt,?_⟩
    rw [Jac,p134_l65,R.fderiv]
    change |A.toLin'.det| * _ = _
    rw [LinearMap.det_toLin',det_fin_two]; exact b₂
  have j := fromBoundary k.isBounded n
  have r := compactRegion k j h
  refine ⟨r,?_⟩
  rw [regionBridge j r,← E,← pairIntegral,← e,integral_image_eq_integral_abs_det_fderiv_smul
    volume k.measurableSet (fun x hx => (der x hx).1.hasFDerivAt.hasFDerivWithinAt) inj]
  exact setIntegral_congr_fun k.measurableSet fun z hz => (der z hz).2.symm

private lemma recoverPair {x y : Plane} (p : 0 < x 0) (q : 0 < y 0)
    (r : 0 < x 1) (s : 0 < y 1) (e : x 0*x 1 = y 0*y 1)
    (k : x 0 ≤ y 0 → x 1 ≤ y 1) (l : y 0 ≤ x 0 → y 1 ≤ x 1) : x = y := by
  have a : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with h|h|h
    · exact False.elim ((mul_lt_mul_of_pos_right h r).not_ge
        ((mul_le_mul_of_nonneg_left (k h.le) q.le).trans e.ge))
    · exact h
    exact False.elim ((mul_lt_mul_of_pos_right h s).not_ge
      ((mul_le_mul_of_nonneg_left (l h.le) p.le).trans e.le))
  ext j; fin_cases j; exact a; exact le_antisymm (k a.le) (l a.ge)

def slopingBand := {z : Plane | z 0*z 1 ∈ Icc 2 4 ∧ 2*z 0 ≤ z 1 ∧ z 1 ≤ 5*z 0}

theorem exercise_7_3_14_b :
    Jordan slopingBand ∧ Lebl.BasicAnalysis2.Chapter10.Content slopingBand = log (5/2) := by
  have b (z : Plane) (hz : z ∈ slopingBand) :
      0 < z 0 ∧ 0 < z 1 ∧ z 0 ≤ 2 ∧ z 1 ≤ 10 := by
    obtain ⟨⟨p,q⟩,r,t⟩ := hz
    have h : 0 < z 0 := by
      have l : 0 ≤ z 0 := by linarith
      exact lt_of_le_of_ne l (by intro w; rw [← w,zero_mul] at p; norm_num at p)
    have j : z 0 ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left r h.le]
    exact ⟨h,by linarith,j,by linarith⟩
  have k : IsCompact slopingBand := by
    apply (show IsCompact (planeBox 0 2 0 10) from isCompact_Icc).of_isClosed_subset
    · exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun z : Plane => z 0*z 1))).inter
        ((isClosed_le (by fun_prop) (continuous_apply 1)).inter (isClosed_le (continuous_apply 1) (by fun_prop)))
    intro z hz
    obtain ⟨p,q,r,t⟩ := b z hz
    constructor <;> intro i <;> fin_cases i
    exact p.le; exact q.le; exact r; exact t
  have n : volume (frontier slopingBand) = 0 := by
    apply null_frontier_inter (productBoundary (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 4))
    apply null_frontier_inter
    · exact measure_mono_null ((frontier_le_subset_eq (by fun_prop) (continuous_apply 1)).trans
        (fun _ h => Eq.symm h)) (graphNull (fun x => 2*x) (by fun_prop))
    exact measure_mono_null (frontier_le_subset_eq (continuous_apply 1) (by fun_prop))
      (graphNull (fun x => 5*x) (by fun_prop))
  let v := fun z : Plane => log (z 1)-log (z 0)
  have ratio (z) (hz : z ∈ slopingBand) : exp (v z) * z 0 = z 1 := by
    obtain ⟨p,q,_⟩ := b z hz
    unfold v
    rw [exp_sub,exp_log q,exp_log p,div_mul_cancel₀ _ p.ne']
  refine pullProduct (a := 2) (b := 4) (c := log 2) (d := log 5) (v := v)
    (P := fun _ => 1/2) (Q := fun _ => 1) (f := fun _ => 1) k n continuousOn_const ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have p := (b z hz).1
    refine ⟨hz.1,exp_le_exp.mp ?_,exp_le_exp.mp ?_⟩
    · rw [exp_log (by norm_num : (0:ℝ) < 2)]
      exact le_of_mul_le_mul_right ((hz.2.1).trans_eq (ratio z hz).symm) p
    rw [exp_log (by norm_num : (0:ℝ) < 5)]
    exact le_of_mul_le_mul_right ((ratio z hz).trans_le hz.2.2) p
  · intro u hu w hw
    let x := √(u/exp w)
    have up : 0 < u := by linarith [hu.1]
    have p : 0 < x := sqrt_pos.mpr (div_pos up (exp_pos _))
    have r : x*(exp w*x) = u := by
      rw [show x*(exp w*x) = x^2*exp w by ring,show x^2 = u/exp w from
        sq_sqrt (by positivity : 0 ≤ u/exp w),div_mul_cancel₀ _ (exp_pos _).ne']
    have l := exp_le_exp.mpr hw.1
    have t := exp_le_exp.mpr hw.2
    rw [exp_log (by norm_num : (0:ℝ) < 2)] at l
    rw [exp_log (by norm_num : (0:ℝ) < 5)] at t
    exact ⟨![x,exp w*x],⟨r.symm ▸ hu,mul_le_mul_of_nonneg_right l p.le,
      mul_le_mul_of_nonneg_right t p.le⟩,r,by simp [v,log_mul (exp_pos w).ne' p.ne']⟩
  · intro x hx y hy m h
    obtain ⟨p,q,_⟩ := b x hx
    obtain ⟨r,t,_⟩ := b y hy
    apply recoverPair p r q t m <;> rw [← ratio x hx,← ratio y hy,h] <;>
      exact fun l => mul_le_mul_of_nonneg_left l (exp_pos _).le
  · intro z hz
    obtain ⟨p,q,_⟩ := b z hz
    refine ⟨-(z 0)⁻¹,(z 1)⁻¹,_,((hasFDerivAt_apply (𝕜 := ℝ) 1 z).log q.ne').sub
      ((hasFDerivAt_apply 0 z).log p.ne'),?_,?_⟩
    · intro y; simp; ring
    rw [mul_neg,mul_inv_cancel₀ q.ne',mul_inv_cancel₀ p.ne']; norm_num
  have l : log 2 ≤ log 5 := log_le_log (by norm_num) (by norm_num)
  rw [setIntegral_const,setIntegral_const,volume_real_Icc_of_le l,
    volume_real_Icc_of_le (by norm_num : (2:ℝ) ≤ 4),log_div (by norm_num) (by norm_num)]
  simp only [smul_eq_mul]; ring

def parabolicBand := {z : Plane | z 0*z 1 ∈ Icc 1 2 ∧ z 1-(z 0)^2 ∈ Icc 0 1}

theorem exercise_7_3_16 :
    let f := fun z : Plane => (z 1)^2+(z 0)^2*z 1-2*(z 0)^4
    OnRegion parabolicBand f ∧ RegionInt parabolicBand f = 1/2 := by
  intro f
  have b (z : Plane) (hz : z ∈ parabolicBand) :
      0 < z 0 ∧ 0 < z 1 ∧ z 0 ≤ 2 ∧ z 1 ≤ 5 := by
    obtain ⟨⟨p,q⟩,r,t⟩ := hz
    have a : 0 ≤ z 1 := by nlinarith [sq_nonneg (z 0)]
    have h : 0 < z 0 := pos_of_mul_pos_left (by linarith : 0 < z 0*z 1) a
    have l : z 0 ≤ 2 := by
      by_contra! e
      have m : 1 < z 1 := by nlinarith
      nlinarith
    exact ⟨h,by nlinarith,l,by nlinarith⟩
  have k : IsCompact parabolicBand := by
    apply (show IsCompact (planeBox 0 2 0 5) from isCompact_Icc).of_isClosed_subset
    · exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun z : Plane => z 0*z 1))).inter
        (isClosed_Icc.preimage (by fun_prop : Continuous (fun z : Plane => z 1-(z 0)^2)))
    intro z hz
    obtain ⟨p,q,r,t⟩ := b z hz
    constructor <;> intro i <;> fin_cases i
    exact p.le; exact q.le; exact r; exact t
  have n : volume (frontier parabolicBand) = 0 := by
    apply null_frontier_inter (productBoundary zero_lt_one (by norm_num : (0:ℝ) < 2))
    apply levelBand (fun x => x 1-(x 0)^2) 0 1 (by fun_prop)
    intro t
    apply measure_mono_null _ (graphNull (fun x => x^2+t) (by fun_prop))
    intro x hx
    exact show x 1 = (x 0)^2+t by linarith [show x 1-(x 0)^2 = t from hx]
  refine pullProduct (a := 1) (b := 2) (c := 0) (d := 1) (v := fun z => z 1-(z 0)^2)
    (P := fun _ => 1) (Q := id) k n (by unfold f; fun_prop) (fun _ h => h) ?_ ?_ ?_ ?_
  · intro u hu w hw
    obtain ⟨x,_,l⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
      (show ContinuousOn (fun t => t*(t^2+w)) (Icc 0 2) by fun_prop)
      (show u ∈ Icc (0*(0^2+w)) (2*(2^2+w)) by constructor <;> linarith [hu.1,hu.2,hw.1])
    dsimp only at l
    have r : x^2+w-x^2 = w := by ring
    exact ⟨![x,x^2+w],⟨show x*(x^2+w) ∈ Icc 1 2 by rw [l]; exact hu,show x^2+w-x^2 ∈ Icc 0 1 by rw [r]; exact hw⟩,l,r⟩
  · intro x hx y hy m h
    obtain ⟨p,q,_⟩ := b x hx
    obtain ⟨r,t,_⟩ := b y hy
    apply recoverPair p r q t m <;> intro l <;> nlinarith
  · intro z hz
    refine ⟨-2*z 0,1,_,(hasFDerivAt_apply (𝕜 := ℝ) 1 z).sub
      ((hasFDerivAt_apply 0 z).pow 2),?_,?_⟩
    · intro y; simp; ring
    rw [abs_of_nonneg (by nlinarith [(b z hz).2.1,sq_nonneg (z 0)])]
    unfold f; simp only [id_eq]; ring
  rw [setIntegral_const,volume_real_Icc_of_le (by norm_num : (1:ℝ) ≤ 2),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [id_eq,integral_id]
  norm_num

def quadraticBand := {z : Plane | z 0*z 1 ∈ Icc 1 2 ∧
  (z 0)^2-(z 1)^2 ∈ Icc 2 3 ∧ 0 ≤ z 0}

theorem exercise_7_3_17 :
    let f := fun z : Plane => ((z 0)^4-(z 1)^4)*exp (z 0*z 1)
    OnRegion quadraticBand f ∧ RegionInt quadraticBand f = 5/4*exp 1*(exp 1-1) := by
  intro f
  have b (z : Plane) (hz : z ∈ quadraticBand) :
      0 < z 0 ∧ 0 < z 1 ∧ z 0 ≤ 3 ∧ z 1 ≤ 2 := by
    obtain ⟨⟨p,q⟩,⟨r,t⟩,k⟩ := hz
    have a : 1 < z 0 := by nlinarith [sq_nonneg (z 1)]
    have h : 0 < z 1 := pos_of_mul_pos_right (by linarith : 0 < z 0*z 1) k
    have l : z 1 ≤ 2 := by nlinarith
    exact ⟨by linarith,h,by nlinarith,l⟩
  have k : IsCompact quadraticBand := by
    apply (show IsCompact (planeBox 0 3 0 2) from isCompact_Icc).of_isClosed_subset
    · exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun z : Plane => z 0*z 1))).inter
        ((isClosed_Icc.preimage (by fun_prop : Continuous (fun z : Plane => (z 0)^2-(z 1)^2))).inter
          (isClosed_le continuous_const (continuous_apply 0)))
    intro z hz
    obtain ⟨p,q,r,t⟩ := b z hz
    constructor <;> intro i <;> fin_cases i
    exact p.le; exact q.le; exact r; exact t
  have n : volume (frontier quadraticBand) = 0 := by
    apply null_frontier_inter (productBoundary zero_lt_one (by norm_num : (0:ℝ) < 2))
    apply null_frontier_inter
    · apply levelBand (fun x => (x 0)^2-(x 1)^2) 2 3 (by fun_prop)
      intro t
      apply measure_mono_null _ (twoGraphs (fun x => x^2-t) (by fun_prop))
      intro x hx
      exact show (x 1)^2 = (x 0)^2-t by linarith [show (x 0)^2-(x 1)^2 = t from hx]
    exact measure_mono_null ((frontier_le_subset_eq continuous_const (continuous_apply 0)).trans
      (fun _ h => Eq.symm h)) (Measure.pi_hyperplane (fun _ => volume) 0 0)
  refine pullProduct (a := 1) (b := 2) (c := 2) (d := 3)
    (v := fun z => (z 0)^2-(z 1)^2) (P := exp) (Q := fun w => w/2)
    k n (by unfold f; fun_prop) (fun _ h => ⟨h.1,h.2.1⟩) ?_ ?_ ?_ ?_
  · intro u hu w hw
    obtain ⟨x,hx,l⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
      (show ContinuousOn (fun t => t^2*(t^2-w)) (Icc 1 2) by fun_prop)
      (show u^2 ∈ Icc (1^2*(1^2-w)) (2^2*(2^2-w)) by
        constructor <;> nlinarith [hu.1,hu.2,hw.1,hw.2])
    have p : 0 < x := by linarith [hx.1]
    have e : x*(u/x) = u := by field_simp
    have r : x^2-(u/x)^2 = w := by field_simp; nlinarith
    exact ⟨![x,u/x],⟨e.symm ▸ hu,r.symm ▸ hw,p.le⟩,e,r⟩
  · intro x hx y hy m h
    obtain ⟨p,q,_⟩ := b x hx
    obtain ⟨r,t,_⟩ := b y hy
    apply recoverPair p r q t m <;> intro l <;> nlinarith
  · intro z hz
    refine ⟨2*z 0,-2*z 1,_,((hasFDerivAt_apply (𝕜 := ℝ) 0 z).pow 2).sub
      ((hasFDerivAt_apply 1 z).pow 2),?_,?_⟩
    · intro y; simp; ring
    rw [abs_of_nonpos (by nlinarith [sq_nonneg (z 1),sq_nonneg (z 0)])]
    unfold f; ring
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3),intervalIntegral.integral_div,
    integral_id,integral_exp,show exp 2 = exp 1*exp 1 by rw [← exp_add]; norm_num]
  ring

abbrev LogSlopeStripArea := @exercise_7_3_14_b -- 526:3-8
abbrev HyperbolicParabolicCoordinates := @exercise_7_3_16 -- 526:17-26
abbrev ProductDifferenceCoordinates := @exercise_7_3_17 -- 526:27-36
end Trench.IntroductionToRealAnalysis.Chapter07
