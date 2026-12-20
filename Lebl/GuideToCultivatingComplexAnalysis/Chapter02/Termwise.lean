import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.SeriesAlgebra
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric FormalMultilinearSeries
open scoped Topology NNReal ENNReal
variable {p z w : ℂ} {f g : ℂ → ℂ} {a b c : ℕ → ℂ} {R : ℝ≥0∞} {U : Set ℂ}

lemma diskOpen (p : ℂ) (R : ℝ≥0∞) : IsOpen (Disk p R) := by
  rw [disk_eq]; exact isOpen_eball

lemma center (p : ℂ) (r : 0 < R) : p ∈ Disk p R := by simp [Disk,p042_l67,r]

lemma sumOn (h : Expands f a p R) (hz : z ∈ Disk p R) :
    HasSum (Term a p z) (f z) := by
  have k := (formal h (bot_le.trans_lt (show ‖z-p‖ₑ < R from hz))).hasSum_sub
    (show z ∈ eball p R by rwa [← disk_eq])
  simpa only [Term,p041_l06,ofScalars_apply_eq,smul_eq_mul] using! k

lemma constantTerm (h : Expands f a p R) (r : 0 < R) : f p = a 0 :=
  tendsto_nhds_unique (h p (center _ r)) (p041_l12 a p)

def slopePoly (n : ℕ) (z w : ℂ) :=
  ∑ i ∈ Finset.range n, z^i * w^(n-1-i)

theorem p046_l22 (n : ℕ) (w : ℂ) :
    (∀ z, z ≠ w → slopePoly n z w = (z^n-w^n)/(z-w)) ∧
    Tendsto (fun z => slopePoly n z w) (𝓝 w) (𝓝 (n*w^(n-1))) := by
  refine ⟨fun z hz => geom₂_sum hz n,?_⟩
  have e : slopePoly n w w = n*w^(n-1) := by
    unfold slopePoly
    trans ∑ _i ∈ Finset.range n, w^(n-1)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_add,Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
    simp
  rw [← e]
  exact (show Continuous (fun z => slopePoly n z w) by unfold slopePoly; fun_prop).tendsto _
abbrev ExtendedPowerSlope := p046_l22

theorem p046_l37 (h : Expands f a 0 R) (hz : z ∈ Disk 0 R) (hw : w ∈ Disk 0 R)
    (ne : z ≠ w) : HasSum (fun n => a n * slopePoly n z w) ((f z - f w)/(z-w)) := by
  convert! ((sumOn h hz).sub (sumOn h hw)).div_const (z-w) using 1
  funext n
  rw [(p046_l22 n w).1 z ne]
  simp only [Term,p041_l06,sub_zero,mul_div_assoc,← mul_sub]
abbrev DividedSeries := @p046_l37

theorem p046_l63 (n : ℕ) {s : ℝ} (hz : ‖z‖ ≤ s) (hw : ‖w‖ ≤ s) (a : ℂ) :
    ‖a * slopePoly n z w‖ ≤ n*‖a‖*s^(n-1) := by
  have hs := (norm_nonneg _).trans hz
  rw [norm_mul,slopePoly]
  calc
    _ ≤ ‖a‖ * ∑ _i ∈ Finset.range n, s^(n-1) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow,norm_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz i)
        (pow_le_pow_left₀ (norm_nonneg _) hw (n-1-i)) (by positivity) (by positivity)).trans
      rw [← pow_add,Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)]
    _ = _ := by simp; ring
abbrev SlopeMajorant := @p046_l63

theorem p046_l89 (h : Expands f a p R) {r : ℝ≥0} (hr : 0 < r) (e : (r:ℝ≥0∞) < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 0 < n → ‖a n‖*(r:ℝ)^(n-1) ≤ M := by
  have A := allInside (fun z hz => ⟨_,h z hz⟩)
  obtain ⟨M,m,b⟩ := (ofScalars ℂ a).norm_mul_pow_le_of_lt_radius (r := r) (e.trans_le A)
  have t : 0 < (r:ℝ) := hr
  refine ⟨M/r,by positivity,fun n hn => ?_⟩
  rw [le_div_iff₀ t,mul_assoc,← pow_succ,Nat.sub_add_cancel hn]
  simpa [ofScalars_norm] using b n
abbrev ShiftedCoefficientBound := @p046_l89

theorem p046_l91_comparison (n : ℕ) {M r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (m : ‖a n‖*r^(n-1) ≤ M) :
    ((n:ℝ)*‖a n‖*s^(n-1))^(1/(n:ℝ)) ≤
      ((n:ℝ)*M*(s/r)^(n-1))^(1/(n:ℝ)) := by
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m
    (Nat.cast_nonneg n)) (show 0 ≤ (s/r)^(n-1) by positivity))
  rw [mul_assoc,mul_assoc,mul_assoc,← mul_pow,mul_div_cancel₀ _ hr.ne']
abbrev SlopeRootComparison := @p046_l91_comparison

theorem p046_l91 {M q : ℝ} (h : 0 < M) (p : 0 < q) (e : q < 1) :
    Tendsto (fun n : ℕ => ((n:ℝ)*M*q^(n-1))^(1/(n:ℝ))) atTop (𝓝 q) ∧ q < 1 := by
  have u : Tendsto (fun n : ℕ => (n:ℝ)^(1/(n:ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => (M/q)^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := M/q)).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl (by positivity))
  refine ⟨?_,e⟩
  have t := (u.mul v).mul_const q
  rw [one_mul,one_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have a : (n:ℝ)*M*q^(n-1) = (n:ℝ)*(M/q)*q^n := by
    rw [show q^n = q^(n-1)*q by rw [← pow_succ,Nat.sub_add_cancel hn]]
    field_simp <;> ring
  rw [a,Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity)
    (by positivity),← Real.rpow_natCast_mul p.le,mul_one_div_cancel hn',Real.rpow_one]
abbrev RootOfSlopeBound := @p046_l91

def nextCoeff (a : ℕ → ℂ) (n : ℕ) := (n+1 : ℂ)*a (n+1)

theorem proposition_2_4_2 (h : Expands f a p R) :
    Holomorphic f (Disk p R) ∧ Expands (deriv f) (nextCoeff a) p R := by
  have H (z) (hz : z ∈ Disk p R) := formal h
    (bot_le.trans_lt (show ‖z-p‖ₑ < R from hz))
  constructor
  · exact fun z hz => ((H z hz).analyticAt_of_mem (by rwa [← disk_eq])).differentiableAt
  intro z hz
  have k := (H z hz).fderiv.hasSum_sub (y := z) (by rwa [← disk_eq])
  have t : Continuous (fun L : ℂ →L[ℂ] ℂ => L 1) := continuous_id.clm_apply continuous_const
  have e := (t.tendsto _).comp k.tendsto_sum_nat
  unfold OrderedSum p041_l11
  simpa only [Function.comp_def,_root_.sum_apply,apply_eq_pow_smul_coeff,
    ContinuousLinearMap.smul_apply,derivSeries_coeff_one,coeff_ofScalars,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,smul_eq_mul,fderiv_apply_one_eq_deriv,Term,p041_l06,
    nextCoeff,mul_comm] using e
abbrev DifferentiateSeries := @proposition_2_4_2

theorem p047_l03 (h : Expands f a 0 R) (s : ℝ≥0) (hs : (s:ℝ≥0∞) < R) (hw : ‖w‖ ≤ s) :
    UniformAbsolute (fun n z => a (n+1) * slopePoly (n+1) z w) (closedBall 0 s) := by
  have r := allInside (fun z hz => ⟨_,(proposition_2_4_2 h).2 z hz⟩)
  have S := (ofScalars ℂ (nextCoeff a)).summable_norm_mul_pow (r := s) (hs.trans_le r)
  apply exercise_2_3_8 _ _ S
  intro n z hz
  rw [ofScalars_norm,nextCoeff,norm_mul]
  rw [norm_mul,← Nat.cast_succ,Complex.norm_natCast]
  simpa using p046_l63 (n+1) (z := z) (by simpa using hz) hw (a (n+1))
abbrev UniformSlopeExpansion := @p047_l03

theorem p047_l14 (h : Expands f a 0 R) (hw : w ∈ Disk 0 R) :
    Tendsto (fun z => (f z-f w)/(z-w)) (𝓝[≠] w)
      (𝓝 (∑' n, a (n+1) * slopePoly (n+1) w w)) ∧
    HasSum (fun n => a (n+1) * slopePoly (n+1) w w) (deriv f w) := by
  obtain ⟨d,e⟩ := proposition_2_4_2 h
  have k : HasSum (fun n => a (n+1) * slopePoly (n+1) w w) (deriv f w) := by
    convert! sumOn e hw using 1
    funext n
    have c : Continuous (fun z => slopePoly (n+1) z w) := by unfold slopePoly; fun_prop
    rw [tendsto_nhds_unique (c.tendsto w) (p046_l22 (n+1) w).2]
    simp [Term,p041_l06,nextCoeff]; ring
  refine ⟨?_,k⟩
  rw [k.tsum_eq]
  rw [show (fun z => (f z-f w)/(z-w)) = slope f w from funext fun z => (slope_def_field f w z).symm]
  exact hasDerivAt_iff_tendsto_slope.mp (d w hw).hasDerivAt
abbrev SlopeLimitInterchange := @p047_l14

def kth (a : ℕ → ℂ) (k n : ℕ) := ((n+k).descFactorial k : ℂ)*a (n+k)

theorem exercise_2_4_4 (h : Expands f a p R) (k : ℕ) :
    Expands (iteratedDeriv k f) (kth a k) p R := by
  induction k with
  | zero => simpa [show kth a 0 = a from funext fun n => by simp [kth]] using h
  | succ k ih =>
    have E : kth a (k+1) = nextCoeff (kth a k) := by
      funext n
      unfold kth nextCoeff
      rw [Nat.descFactorial_succ,show n+(k+1)-k = n+1 by omega,
        show n+(k+1) = n+1+k by omega,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    rw [iteratedDeriv_succ,E]
    exact (proposition_2_4_2 ih).2
abbrev IterateByInduction := @exercise_2_4_4

theorem corollary_2_4_3 (h : Expands f a p R) (r : 0 < R) (k : ℕ) :
    Holomorphic (iteratedDeriv k f) (Disk p R) ∧
    Expands (iteratedDeriv k f) (kth a k) p R ∧
    a k = iteratedDeriv k f p / (k.factorial:ℂ) := by
  have q := exercise_2_4_4 h k
  refine ⟨(proposition_2_4_2 q).1,q,?_⟩
  rw [constantTerm q r,kth,zero_add,Nat.descFactorial_self]
  have n : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
abbrev TaylorRecovery := @corollary_2_4_3

theorem p047_l61 {S : ℝ≥0∞} (h : Expands f a p R) (r : 0 < R)
    (k : Expands g b p S) (s : 0 < S) (e : f =ᶠ[𝓝 p] g) : a = b := by
  funext n
  rw [(corollary_2_4_3 h r n).2.2,(corollary_2_4_3 k s n).2.2,e.iteratedDeriv_eq n]
abbrev GermDeterminesCoefficients := @p047_l61

theorem corollary_2_4_4 (o : IsOpen U) (h : Analytic f U) (k : ℕ) :
    Analytic (iteratedDeriv k f) U ∧ Holomorphic (iteratedDeriv k f) U := by
  have t : AnalyticOnNhd ℂ (iteratedDeriv k f) U := by
    induction k with
    | zero => simpa using (scalarAnalytic o).mp h
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact ⟨(scalarAnalytic o).mpr t,fun z hz => (t z hz).differentiableAt⟩
abbrev AnalyticAllOrders := @corollary_2_4_4

theorem p046_l04 (o : IsOpen U) : Analytic f U ↔ Holomorphic f U := by
  rw [scalarAnalytic o,p027_l15 o]
  exact ⟨fun h => h.differentiableOn,fun h => h.analyticOnNhd o⟩
abbrev AnalyticIffHolomorphic := @p046_l04

theorem remark_2_4_5 (h : Expands f a p R) (r : 0 < R) : Analytic f (Disk p R) := by
  apply (scalarAnalytic (diskOpen _ _)).mpr
  rw [disk_eq]; exact (formal h r).analyticOnNhd
abbrev ChangeSeriesCentre := @remark_2_4_5

theorem exercise_2_4_5 (h : Expands f a 0 R) (r : 0 < R) {ε : ℝ} (he : 0 < ε)
    (e : ∀ x : ℝ, |x| < ε → f x = 0) : a = 0 ∧ EqOn f 0 (Disk 0 R) := by
  have inside : ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ) ∈ Disk 0 R :=
    (continuous_ofReal.tendsto 0).eventually
      ((diskOpen 0 R).eventually_mem (by simpa using center 0 r))
  have vanish (k : ℕ) : ∀ᶠ x : ℝ in 𝓝 0, iteratedDeriv k f x = 0 := by
    induction k with
    | zero =>
      filter_upwards [continuous_abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))] with x hx
      simpa using e x hx
    | succ k ih =>
      filter_upwards [inside,ih.eventually_nhds] with x hx hx'
      rw [iteratedDeriv_succ]
      have d := ((corollary_2_4_3 h r k).1 _ hx).hasDerivAt.comp_ofReal
      exact d.unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hx')
  have A : a = 0 := by
    funext k
    have v : iteratedDeriv k f 0 = 0 := by simpa using (vanish k).self_of_nhds
    simpa only [v,zero_div,Pi.zero_apply] using (corollary_2_4_3 h r k).2.2
  subst a
  exact ⟨rfl,fun x hx => by simpa [Term,p041_l06] using (sumOn h hx).tsum_eq.symm⟩
abbrev VanishingRealInterval := @exercise_2_4_5

def primitive (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => a n / (n+1:ℂ)

theorem exercise_2_4_6 (h : Expands f a p R) :
    ∃ g b, Expands g b p R ∧ ∀ z ∈ Disk p R, HasDerivAt g (f z) z := by
  have t : Expands (value (primitive a) p) (primitive a) p R := by
    intro z hz
    apply p042_l29
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((sumOn h hz).summable.norm.mul_right ‖z-p‖)
    intro n
    simp only [Term,p041_l06,primitive,norm_mul,norm_div,norm_pow,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (norm_nonneg _) (by rw [← Nat.cast_succ,Complex.norm_natCast]; simp)) (by positivity)) (norm_nonneg _)
  obtain ⟨d,D⟩ := proposition_2_4_2 t
  have k : nextCoeff (primitive a) = a := by
    funext n; rw [nextCoeff,primitive]; field_simp
  rw [k] at D
  refine ⟨_,_,t,fun z hz => ?_⟩
  rw [← tendsto_nhds_unique (D z hz) (h z hz)]
  exact (d z hz).hasDerivAt
abbrev PowerPrimitive := @exercise_2_4_6

theorem exercise_2_4_7 (h : Expands f a 0 R) (r : 1 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖iteratedDeriv n f 0‖ ≤ (n.factorial:ℝ)*M := by
  obtain ⟨M,m,b⟩ := (proposition_2_3_3 0 a R).mp (fun z hz => ⟨_,h z hz⟩)
    1 zero_lt_one (by simpa using r)
  refine ⟨M,m,fun n => ?_⟩
  rw [constantTerm (exercise_2_4_4 h n) (zero_lt_one.trans r),kth,zero_add,
    Nat.descFactorial_self,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (by simpa using b n) (by positivity)
abbrev FactorialBound := @exercise_2_4_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
