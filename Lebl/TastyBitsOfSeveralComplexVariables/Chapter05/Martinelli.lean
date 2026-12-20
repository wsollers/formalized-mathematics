import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Support
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Leibniz
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Regularity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric
open scoped Real ComplexConjugate ContDiff Topology

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
variable {n : ℕ} {x z : E n} {a : ℝ} {f g : E n → ℂ}

lemma analytic_euclid {U : Set (E n)} (o : IsOpen U) (h : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  let L := Chapter01.euclid n
  have d := Chapter03.p106_l38 (o.preimage L.continuous)
    (h.comp L.differentiable.differentiableOn (mapsTo_preimage _ _))
  intro x hx
  have a := d (L.symm x) (by simpa)
  simpa [Function.comp_def] using a.comp (L.symm.toContinuousLinearMap.analyticAt x)

lemma dimension (n : ℕ) : Module.finrank ℝ (E n) = 2*n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, finrank_real_complex, finrank_euclideanSpace_fin]

def prefactor (n : ℕ) : ℂ := (Nat.factorial (n-1) : ℂ) / (2 * π * I)^n
def scale (n : ℕ) : ℝ := (Nat.factorial (n-1) : ℝ) / π^n

lemma scale_eq (n : ℕ) : prefactor n * (2*I)^n = (scale n : ℂ) := by
  unfold prefactor scale
  push_cast
  rw [show (2 * π * I : ℂ) = π * (2 * I) by ring, mul_pow]
  field_simp [I_ne_zero, Real.pi_ne_zero]

-- Slot i is the interleaved word (dbar j, dz j) with just dbar i deleted.
-- Reinsertion from the left crosses 2*i.val factors.
def raw (a : ℝ) (z : E n) (i : Fin n) (x : E n) : ℂ :=
  conj (x i - z i) / ((‖x-z‖ : ℂ)^(2*n) + a)

def p157_l07 (x z : E n) (i : Fin n) : ℂ := prefactor n * raw 0 z i x
abbrev BochnerMartinelli := @p157_l07

def p157_l36 (v w : Fin n → ℂ) : ℂ :=
  ∏ j, ((v j).re * ((w j).im : ℂ) - (w j).re * ((v j).im : ℂ))
abbrev OrientedBlockVolume := @p157_l36

theorem p157_l38 (v w : Fin n → ℂ) :
    (∏ j, (v j * conj (w j) - w j * conj (v j))) = (-2*I)^n * p157_l36 v w := by
  simp_rw [Chapter04.p130_l29]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; rfl
abbrev UnbarredFirstOrientation := @p157_l38

theorem p157_l40 (v w : Fin n → ℂ) :
    (∏ j, (conj (v j) * w j - conj (w j) * v j)) = (2*I)^n * p157_l36 v w := by
  have e (j) : conj (v j) * w j - conj (w j) * v j =
      2*I*((v j).re * ((w j).im : ℂ) - (w j).re * ((v j).im : ℂ)) := by
    linear_combination -Chapter04.p130_l29 (v j) (w j)
  simp [e,Finset.prod_mul_distrib,p157_l36]
abbrev BarredFirstOrientation := @p157_l40

def db (i : Fin n) (f : E n → ℂ) (x : E n) :=
  Chapter04.barred (EuclideanSpace.single i 1) (EuclideanSpace.single i I) f x

def wedge (g : Fin n → E n → ℂ) (z x : E n) : ℂ :=
  ∑ i, (scale n : ℂ) * g i x * raw 0 z i x

abbrev p158_l08 := @Chapter04.exercise_4_4_1
abbrev ExteriorDerivativeSplit := @p158_l08

theorem p158_l14 (g : Fin n → E n → ℂ) (x z : E n) :
    (∑ i, (-1:ℂ)^(2*i.val) * g i x * p157_l07 x z i) * (2*I)^n = wedge g z x := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul, neg_one_sq,one_pow,p157_l07,← scale_eq]
  ring
abbrev WedgeVolumeCoefficient := @p158_l14

theorem exercise_5_1_2 (x z : E 1) (h : x 0 ≠ z 0) (g : Fin 1 → E 1 → ℂ) :
    p157_l07 x z 0 = (2*π*I : ℂ)⁻¹ / (x 0-z 0) ∧
    wedge g z x = (π : ℂ)⁻¹ * (g 0 x / (x 0-z 0)) := by
  have d : (‖x-z‖ : ℂ)^2 = (x 0-z 0) * conj (x 0-z 0) := by
    rw [← ofReal_pow, EuclideanSpace.norm_sq_eq, (Chapter00.p006_l28 _).1]
    simp
  have u : raw 0 z 0 x = (x 0-z 0)⁻¹ := by
    simp only [raw,mul_one,ofReal_zero,add_zero,d]
    field_simp [sub_ne_zero.mpr h]
    exact div_self (by simpa using (starRingEnd ℂ).injective.ne (sub_ne_zero.mpr h))
  simp [p157_l07,wedge,u,prefactor,scale,div_eq_mul_inv,mul_assoc]
abbrev CauchyPompeiuCoefficients := exercise_5_1_2

lemma db_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    db i (fun y => f y * g y) x = db i f x * g x + f x * db i g x := by
  simp [db,Chapter04.barred,fderiv_fun_mul hf hg]; ring

lemma db_holo (hf : DifferentiableAt ℂ f x) (i : Fin n) : db i f x = 0 := by
  have e : (EuclideanSpace.single i I : E n) = I • EuclideanSpace.single i 1 := by
    ext j; by_cases h : j = i <;> simp [PiLp.single_apply,h]
  simp [db,Chapter04.barred,e,(hf.hasFDerivAt.restrictScalars ℝ).fderiv,
    ← mul_assoc,I_mul_I]

lemma db_conj (z x : E n) (i j : Fin n) :
    db i (fun y => conj (y j - z j)) x = if j = i then 1 else 0 := by
  let P := (EuclideanSpace.proj j : E n →L[ℂ] ℂ).restrictScalars ℝ
  have h := conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (P.hasFDerivAt.sub_const (z j))
  change db i (conjCLE.toContinuousLinearMap ∘ (fun y => P y - z j)) x = _
  unfold db Chapter04.barred
  erw [h.fderiv]
  by_cases e : j = i
  · subst j
    simp [P,PiLp.single_apply,I_mul_I]
    <;> ring
  simp [P,PiLp.single_apply,e]

def squareDist (z x : E n) := ∑ i, (x i-z i)*conj (x i-z i)

lemma sq_dist (z x : E n) : squareDist z x = (‖x-z‖ : ℂ)^2 := by
  rw [← ofReal_pow,EuclideanSpace.norm_sq_eq,ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => (Chapter00.p006_l28 _).1

lemma db_dist (z x : E n) (i : Fin n) : db i (squareDist z) x = x i-z i := by
  let H (j : Fin n) (y : E n) := (y j-z j)*conj (y j-z j)
  have d (j) : DifferentiableAt ℝ (H j) x := by unfold H; fun_prop
  have e : db i (squareDist z) x = ∑ j, db i (H j) x := by
    change db i (fun y => ∑ j, H j y) x = _
    unfold db Chapter04.barred
    rw [fderiv_fun_sum (fun j _ => d j)]
    simp [ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div]
  rw [e]
  have q (j) : db i (H j) x = (x j-z j) * (if j = i then 1 else 0) := by
    have h : DifferentiableAt ℂ (fun y : E n => y j-z j) x := by fun_prop
    unfold H; rw [db_mul (h.restrictScalars ℝ) (by fun_prop),db_holo h,db_conj,zero_mul,zero_add]
  simp [q]

lemma db_pow (h : DifferentiableAt ℝ f x) (i : Fin n) (m : ℕ) :
    db i (fun y => f y ^ m) x = m * f x ^ (m-1) * db i f x := by
  simp [db,Chapter04.barred,(h.hasFDerivAt.pow m).fderiv]; ring

lemma db_raw (ha : (‖x-z‖ : ℂ)^(2*n) + a ≠ 0) (i : Fin n) :
    db i (raw a z i) x =
      (((‖x-z‖ : ℂ)^(2*n) + a) -
        n * ((‖x-z‖ : ℂ)^2)^(n-1) * ((x i-z i)*conj (x i-z i))) /
        ((‖x-z‖ : ℂ)^(2*n) + a)^2 := by
  let D (y : E n) := squareDist z y ^ n + (a : ℂ)
  have eq (y : E n) : D y = (‖y-z‖ : ℂ)^(2*n) + a := by simp [D,sq_dist,pow_mul]
  have nz : D x ≠ 0 := by rwa [eq]
  have c : DifferentiableAt ℝ (squareDist z) x := by unfold squareDist; fun_prop
  have d : DifferentiableAt ℝ D x := (c.pow n).add_const (a : ℂ)
  have dr : DifferentiableAt ℝ (raw a z i) x := by
    unfold raw; simp only [← eq,div_eq_mul_inv]
    exact (show DifferentiableAt ℝ (fun y : E n => conj (y i-z i)) x by fun_prop).mul (d.inv nz)
  have b : db i D x = n * squareDist z x ^ (n-1) * (x i-z i) := by
    rw [← db_dist z x i,← db_pow c i]
    simp only [db,Chapter04.barred,D,fderiv_add_const]
  have e : (fun y => raw a z i y * D y) =ᶠ[𝓝 x] fun y => conj (y i-z i) := by
    filter_upwards [d.continuousAt.eventually_ne nz] with y hy
    dsimp only [raw]; rw [← eq]; exact div_mul_cancel₀ _ hy
  have m : db i (fun y => raw a z i y * D y) x = 1 := by
    have k := db_conj z x i i
    unfold db Chapter04.barred at k ⊢
    rw [e.fderiv_eq]; simpa using k
  rw [db_mul dr d,b,eq,sq_dist] at m
  unfold raw at m ⊢
  field_simp [ha] at m ⊢
  linear_combination m

theorem p158_l31 [NeZero n] (ha : (‖x-z‖ : ℂ)^(2*n) + a ≠ 0) :
    ∑ i, db i (raw a z i) x = n * (a:ℂ) / ((‖x-z‖ : ℂ)^(2*n) + a)^2 := by
  simp_rw [db_raw ha]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [show ∑ i, (x i-z i)*conj (x i-z i) = _ from sq_dist z x,
    mul_assoc (n:ℂ) _ ((‖x-z‖ : ℂ)^2),← pow_succ,Nat.sub_add_cancel (NeZero.pos n),← pow_mul]
  ring
abbrev RegularizedDivergence := @p158_l31

theorem p158_l50 [NeZero n] (h : x ≠ z) (d : DifferentiableAt ℝ f x) :
    (scale n : ℂ) * ∑ i, db i (fun y => f y * raw 0 z i y) x =
      wedge (fun i => db i f) z x := by
  have nz : (‖x-z‖ : ℂ)^(2*n) + (↑(0:ℝ) : ℂ) ≠ 0 := by simp [sub_ne_zero.mpr h]
  have t (i : Fin n) : DifferentiableAt ℝ (raw 0 z i) x := by
    unfold raw; simp only [pow_mul,← sq_dist,div_eq_mul_inv]
    apply DifferentiableAt.mul (by fun_prop)
    apply DifferentiableAt.inv (by unfold squareDist; fun_prop)
    simpa only [sq_dist,← pow_mul] using nz
  simp_rw [fun i => db_mul d (t i) i]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,p158_l31 nz]
  simp [wedge,Finset.mul_sum,mul_assoc]
abbrev ClosedOffPole := @p158_l50

theorem p159_l06 [NeZero n] (z : E n) {r : ℝ} (h : 0 < r) :
    volume.real (ball z r) = r^(2*n) * (π^n / Nat.factorial n) := by
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (dimension n),dimension,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal h.le,
    ENNReal.toReal_ofReal (by positivity)]
abbrev ComplexBallVolume := @p159_l06

theorem p159_l53 [NeZero n] (z : E n) {r : ℝ} (h : 0 < r) :
    scale n / r^(2*n) * n * volume.real (ball z r) = 1 := by
  rw [p159_l06 z h,scale,show Nat.factorial n = n * Nat.factorial (n-1) by
    simpa [Nat.sub_add_cancel (NeZero.pos n)] using Nat.factorial_succ (n-1)]
  push_cast
  field_simp [Real.pi_ne_zero,NeZero.ne (n:ℝ)]
abbrev UnitFluxConstant := @p159_l53

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
