import Trench.IntroductionToRealAnalysis.Chapter07.Calculations

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Real Matrix
open Lebl.BasicAnalysis1.Chapter05 (Has continuousBridge)
open scoped Classical Matrix

lemma compactRing {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IsCompact (annulus a b) ∧ Jordan (annulus a b) := by
  obtain ⟨e,_,j⟩ := annulusData ha hb
  refine ⟨?_,j⟩
  rw [← e]
  apply isCompact_Icc.image
  rw [continuous_pi_iff]; intro i; fin_cases i <;>
    simp [p515_l23,plain,Chapter06.polar] <;> fun_prop

lemma radial {a b v : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (g : ℝ → ℝ) (c : Continuous g)
    (p : Has (fun r => g (r^2)*r) a b v) :
    OnRegion (annulus a b) (fun x => g (radiusSq x)) ∧
    RegionInt (annulus a b) (fun x => g (radiusSq x)) = v*(2*π) := by
  obtain ⟨r,e⟩ := annulusIntegral ha hb (f := fun x => g (radiusSq x))
    (by unfold radiusSq; fun_prop)
  have h := pairIntegral a b 0 (2*π) (fun r => g (r^2)*r) (fun _ => 1)
  simp only [mul_one,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le two_pi_pos.le,
    sub_zero,integral_Icc_eq_integral_Ioc (x := a),← intervalIntegral.integral_of_le hb,
    ← continuousBridge hb (show ContinuousOn (fun r => g (r^2)*r) (Icc a b) by fun_prop),p.2] at h
  exact ⟨r,e.trans (by simp_rw [polarSq]; exact h)⟩

def quarticDensity (x : Plane) :=
  exp (((x 0)^2-(x 1)^2)^2)*exp (4*(x 0)^2*(x 1)^2)*radiusSq x

lemma quarticIdentity (x : Plane) : quarticDensity x = exp (radiusSq x ^ 2)*radiusSq x := by
  unfold quarticDensity radiusSq
  rw [← exp_add]; congr 2; ring

theorem example_7_3_7_corrected {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    OnRegion (annulus a b) quarticDensity ∧
    RegionInt (annulus a b) quarticDensity = π/2*(exp (b^4)-exp (a^4)) := by
  have p : Has (fun r => exp ((r^2)^2)*r^2*r) a b ((exp (b^4)-exp (a^4))/4) := by
    refine calcArea (fun r => exp ((r^2)^2)/4) hb (by fun_prop) ?_ ?_
    · intro r _
      convert! ((((hasDerivAt_id' r).pow 2).pow 2).exp).div_const 4 using 1
      norm_num; ring
    rw [← pow_mul,← pow_mul]; norm_num; ring
  rw [funext quarticIdentity]
  obtain ⟨r,e⟩ := radial ha.le hb (fun t => exp (t^2)*t) (by fun_prop) p
  exact ⟨r,e.trans (by ring)⟩

lemma reversedRing {a b : ℝ} (p : 0 ≤ b) (h : b < a) : annulus a b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact h.not_ge ((sq_le_sq₀ (p.trans h.le) p).mp (hx.1.trans hx.2))

theorem example_7_3_7_counterexample :
    annulus 2 1 = ∅ ∧ OnRegion (annulus 2 1) quarticDensity ∧
      RegionInt (annulus 2 1) quarticDensity ≠ π/2*(exp (1^4)-exp (2^4)) := by
  have e : annulus 2 1 = ∅ := reversedRing zero_le_one (by norm_num)
  have v := exercise_7_1_18_a (s := (∅ : Set Plane)) (f := quarticDensity)
    (finite_empty.isBounded) ⟨0,le_rfl,by simp⟩ (example_7_1_3 (finite_empty : (∅ : Set Plane).Finite))
    (by simp)
  refine ⟨e,by rw [e]; exact v.1,?_⟩
  rw [e,v.2]
  exact (mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr (exp_lt_exp.mpr (by norm_num)))).ne'

def quarter (a b : ℝ) := annulus a b ∩ {x : Plane | 0 ≤ x 0 ∧ 0 ≤ x 1}
def signs (u v : ℝ) := diagonal (![u,v] : Plane)

lemma quarterData {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IsCompact (quarter a b) ∧ Jordan (quarter a b) := by
  have w := compactRing ha hb
  have h : IsCompact (quarter a b) := w.1.inter_right ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const (continuous_apply 1)))
  refine ⟨h,fromBoundary h.isBounded (null_frontier_inter (nullBoundary w.2) ?_)⟩
  apply null_frontier_inter
  · exact measure_mono_null ((frontier_le_subset_eq continuous_const (continuous_apply 0)).trans
      (fun _ k => Eq.symm k)) (Measure.pi_hyperplane (fun _ => volume) 0 0)
  exact measure_mono_null ((frontier_le_subset_eq continuous_const (continuous_apply 1)).trans
    (fun _ k => Eq.symm k)) (Measure.pi_hyperplane (fun _ => volume) 1 0)

theorem exercise_7_3_12 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ)
    (hu : |u| = 1) (hv : |v| = 1) :
    RegionInt ((signs u v).toLin' '' quarter a b) quarticDensity =
      RegionInt (quarter a b) quarticDensity := by
  by_cases h : b < a
  · simp [quarter,reversedRing hb.le h]
  have c : Continuous quarticDensity := by unfold quarticDensity radiusSq; fun_prop
  obtain ⟨k,j⟩ := quarterData ha.le (le_of_not_gt h)
  have d : |(signs u v).det| = 1 := by
    simp [signs,det_diagonal,Fin.prod_univ_two,abs_mul,hu,hv]
  have e (x : Plane) : quarticDensity (signs u v *ᵥ x) = quarticDensity x := by
    have l : u^2 = 1 := by rw [← sq_abs,hu,one_pow]
    have r : v^2 = 1 := by rw [← sq_abs,hv,one_pow]
    simp [quarticIdentity,radiusSq,signs,mul_pow,l,r,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.diagonal_apply]
  have t := linearFormula k j (A := signs u v)
    (fun z => by simp [z] at d) c.continuousOn
  rw [t.2,regionBridge j (compactRegion k j c.continuousOn),d,one_mul]
  simp_rw [e]

theorem exercise_7_2_18_a :
    let S := column (annulus 0 2) radiusSq (fun x => 8-radiusSq x)
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = 16*π := by
  intro S
  have h : (0:ℝ) ≤ 2 := by norm_num
  have p : Has (fun r => (8-2*r^2)*r) 0 2 8 := by
    convert! mixedPowers h 8 (-2) 1 3 using 1
    · funext r; ring
    norm_num
  obtain ⟨r,e⟩ := radial le_rfl h (fun t => 8-2*t) (by fun_prop) p
  obtain ⟨k,j⟩ := compactRing le_rfl h
  have l : Continuous radiusSq := by unfold radiusSq; fun_prop
  exact integrateColumn k j l.continuousOn (continuous_const.sub l).continuousOn
    (F := fun _ => 1) continuousOn_const (fun x hx => by
      convert! constant (show radiusSq x ≤ 8-radiusSq x by linarith [hx.2]) 1 using 1; ring)
    r (e.trans (by ring))

theorem exercise_7_3_20 :
    let S := column (annulus 0 2) (fun _ => 0) (fun x => √(radiusSq x))
    Jordan S ∧ Lebl.BasicAnalysis2.Chapter10.Content S = 16*π/3 := by
  intro S
  have h : (0:ℝ) ≤ 2 := by norm_num
  have p : Has (fun r => √(r^2)*r) 0 2 (8/3) := by
    refine calcArea (fun t => t^3/3) h (by fun_prop) ?_ (by norm_num)
    intro t ht
    rw [sqrt_sq ht.1.le]
    convert! ((hasDerivAt_id' t).pow 3).div_const 3 using 1 <;> norm_num <;> ring
  obtain ⟨r,e⟩ := radial le_rfl h sqrt continuous_sqrt p
  obtain ⟨k,j⟩ := compactRing le_rfl h
  exact integrateColumn k j continuousOn_const (show ContinuousOn (fun x => √(radiusSq x)) (annulus 0 2) by unfold radiusSq; fun_prop)
    (F := fun _ => 1) continuousOn_const
    (fun x _ => by simpa using constant (sqrt_nonneg (radiusSq x)) 1) r (e.trans (by ring))

theorem example_7_3_3_polar :
    twice 0 π (fun _ => 0) (fun t => 1-cos t) (fun t r => (r*sin t)*r) (4/3) := by
  refine rows (fun t => sin t*(1-cos t)^3/3) ?_ ?_
  · intro t _
    convert! power (sub_nonneg.mpr (cos_le_one t)) (sin t) 2 using 1
    · funext r; ring
    norm_num
  refine calcArea (fun t => (1-cos t)^4/12) pi_pos.le (by fun_prop) ?_ (by norm_num)
  intro t _
  convert! (((hasDerivAt_cos t).const_sub 1).pow 4).div_const 12 using 1 <;> norm_num <;> ring

theorem exercise_7_3_19_radial :
    Has (fun r => exp (r^2)/r*r^2) 3 5 ((exp 25-exp 9)/2) := by
  have n (r : ℝ) (h : r ∈ Icc 3 5) : r ≠ 0 := by linarith [h.1]
  refine calcArea (fun r => exp (r^2)/2) (by norm_num)
    (((by fun_prop : ContinuousOn (fun r => exp (r^2)) (Icc 3 5)).div continuousOn_id n).mul
      (by fun_prop)) ?_ (by norm_num; ring)
  intro r hr
  have p := n r (Ioo_subset_Icc_self hr)
  convert! (((hasDerivAt_id' r).pow 2).exp).div_const 2 using 1
  norm_num <;> field_simp <;> ring

abbrev AnnularQuarticExponential := @example_7_3_7_corrected -- 521:49-523:26
abbrev ReversedRadiiGiveEmptyRegion := @example_7_3_7_counterexample -- 521:49-523:26
abbrev QuadrantEqualityByRegularSubstitution := @exercise_7_3_12 -- 525:59-60
abbrev OpposedParaboloids := @exercise_7_2_18_a -- 493:91-94
abbrev VolumeBelowCone := @exercise_7_3_20 -- 526:54-58
abbrev CardioidPolarCalculation := @example_7_3_3_polar -- 516:74-517:21
abbrev ShellRadialCalculation := @exercise_7_3_19_radial -- 526:44-53
end Trench.IntroductionToRealAnalysis.Chapter07
