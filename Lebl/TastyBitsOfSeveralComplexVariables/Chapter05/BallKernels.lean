import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Moments
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Set Complex Filter Metric
open scoped Real InnerProductSpace ComplexConjugate
variable {n : ℕ} [NeZero n] {z w : Space n}

abbrev pairing := @p013_l41

-- The scalar product in the book is linear in z.
lemma pairing_euclid (z w : Space n) : pairing z w = ⟪euclid n w,euclid n z⟫_ℂ := by
  simp only [pairing,p013_l41,PiLp.inner_apply,RCLike.inner_apply]
  <;> rfl

lemma pairing_lt (hz : z ∈ UnitBall n) (hw : w ∈ closure (UnitBall n)) :
    ‖pairing z w‖ < 1 := by
  have t := mem_ball_zero_iff.mp (mem_ball_euclid.mp hz)
  have s : ‖euclid n w‖ ≤ 1 := (norm_euclid w).trans_le (ball_closure.mp hw)
  rw [pairing_euclid]
  exact (norm_inner_le_norm _ _).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) s).trans_lt t)

private lemma sum_degree {K : ℂ} (m : ℕ) (C : ℝ) (p : 0 < C)
    (hz : z ∈ UnitBall n) (hw : w ∈ closure (UnitBall n))
    (h : HasSum (fun a : MultiIndex n =>
      p018_l35 z a * conj (p018_l35 w a) /
        ((C * multiFact a / (deg a+m).factorial : ℝ) : ℂ)) K) :
    K = (m.factorial:ℂ) / C / (1-pairing z w)^(m+1) := by
  classical
  have h' := h.tsum_fiberwise deg
  have g := (hasSum_choose_mul_geometric_of_norm_lt_one m (pairing_lt hz hw)).mul_left
    ((m.factorial:ℂ) / C)
  rw [← mul_div_assoc, mul_one] at g
  apply h'.unique
  refine g.congr_fun fun k => ?_
  have D : deg (n := n) ⁻¹' {k} = (↑(Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) :
      Set (MultiIndex n)) := by ext a; simp [deg,p018_l79]
  rw [tsum_subtype _ (fun a : MultiIndex n => p018_l35 z a * conj (p018_l35 w a) /
    ((C * multiFact a / (deg a+m).factorial : ℝ) : ℂ)),D,← sum_eq_tsum_indicator,pairing,p013_l41,Finset.sum_pow_eq_sum_piAntidiag,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have d : deg a = k := (Finset.mem_piAntidiag.mp ha).1
  have mf : 0 < multiFact a := multiFact_pos _
  have fac : (k+m).factorial = (k+m).choose m *
      (multiFact a * Nat.multinomial Finset.univ a) * m.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial,← d]
    simp only [multiFact,p018_l82,Nat.multinomial_spec,deg,p018_l79]
  simp only [d,fac,p018_l35,map_prod,map_pow,mul_pow,Finset.prod_mul_distrib]
  push_cast
  field_simp [show (multiFact a : ℂ) ≠ 0 by exact_mod_cast mf.ne']
  <;> ring

private lemma weighted {K : ℂ} {u : MultiIndex n → ℝ}
    (m : ℕ) (C : ℝ) (p : 0 < C) (hz : z ∈ UnitBall n) (hw : w ∈ UnitBall n)
    (a : ∀ i, u i ^ 2 = C * multiFact i / (deg i+m).factorial)
    (h : HasSum (fun i => p018_l35 z i / (u i:ℂ) * conj (p018_l35 w i / (u i:ℂ))) K) :
    K = (m.factorial:ℂ) / C / (1-pairing z w)^(m+1) := by
  apply sum_degree m C p hz (subset_closure hw)
  refine h.congr_fun fun i => ?_
  rw [map_div₀,conj_ofReal,div_mul_div_comm,← sq,← ofReal_pow,a]

theorem exercise_5_2_10 (hz : z ∈ UnitBall n) (hw : w ∈ UnitBall n) :
    p162_l09 (complete_ball n).1.1 z w =
      (n.factorial:ℂ) / (π:ℂ)^n / (1-pairing z w)^(n+1) := by
  obtain ⟨_,b,t⟩ := exercise_5_2_9 n
  have h := (proposition_5_2_5 (complete_ball n).1.1 b isCompact_empty (empty_subset _)).1
    z hz w hw
  simp only [fun i => t i z hz,fun i => t i w hw] at h
  simpa only [ofReal_pow] using weighted n (π^n) (by positivity) hz hw
    (u := fun i => ‖bulkMono i‖) p164_l77 h
abbrev BallBergmanKernel := @exercise_5_2_10

def sphereBasis (n : ℕ) [NeZero n] : HilbertBasis (MultiIndex n) ℂ (H (surfaceArea n)) :=
  normalizedBasis _ (exercise_5_3_1 n).1 (exercise_5_3_1 n).2.1 (exercise_5_3_1 n).2.2

lemma sphereBasis_apply (a : MultiIndex n) :
    sphereBasis n a = (‖edgeMono (surfaceArea n) a‖:ℂ)⁻¹ • edgeMono (surfaceArea n) a :=
  normalizedBasis_apply _ _ _ _ _

private lemma sphere_norm_ge (a : MultiIndex n) :
    ‖bulkMono a‖ ≤ ‖edgeMono (surfaceArea n) a‖ := by
  have pn := NeZero.pos n
  have fact : (deg a + n).factorial = (deg a+n) * (deg a+(n-1)).factorial := by
    simpa only [show deg a+(n-1)+1 = deg a+n by omega] using
      Nat.factorial_succ (deg a+(n-1))
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),p164_l77,p165_l27,fact]
  have t : 1 ≤ ((deg a+n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ deg a+n)
  rw [Nat.cast_mul,div_mul_eq_div_div, mul_assoc 2]
  have p : 0 ≤ π^n * multiFact a := by positivity
  exact div_le_div_of_nonneg_right
    ((div_le_self p t).trans (by linarith)) (by positivity)

lemma sphere_eval (hz : z ∈ UnitBall n) :
    ∃ v : H (surfaceArea n), ∀ a, ⟪v,edgeMono (surfaceArea n) a⟫_ℂ = p018_l35 z a := by
  let c (a) := ‖edgeMono (surfaceArea n) a‖
  let f (a) := conj (p018_l35 z a / (c a:ℂ))
  obtain ⟨p,b,t⟩ := exercise_5_2_9 n
  have q (a) : 0 < c a := (p a).trans_le (sphere_norm_ge a)
  have s := (p164_l05 b (point (complete_ball n).1.1) z).summable
  have a : Memℓp f 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ s
    intro i
    unfold f
    rw [reproduces _ hz,t i z hz,norm_div,norm_conj,norm_div,norm_real,norm_real,
      Real.norm_of_nonneg (q i).le,Real.norm_of_nonneg (p i).le]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (norm_nonneg _) (p i) (sphere_norm_ge i)) _
  let v := (sphereBasis n).repr.symm ⟨f,a⟩
  refine ⟨v,fun i => ?_⟩
  have h : ⟪sphereBasis n i,v⟫_ℂ = f i := by
    unfold v
    erw [← HilbertBasis.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  have e := congrArg (starRingEnd ℂ) h
  unfold f at e
  erw [inner_conj_symm,sphereBasis_apply,inner_smul_right v (edgeMono (surfaceArea n) i) (c i:ℂ)⁻¹,starRingEnd_self_apply,
    div_eq_inv_mul] at e
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (q i).ne' : (c i:ℂ) ≠ 0)) e

-- Choose the reproducing vector from bounded evaluation on the dense
-- monomial span. It is independent of a realization by harmonic extension.
def spherePoint (z : Space n) : H (surfaceArea n) := by
  classical
  exact if h : z ∈ UnitBall n then (sphere_eval h).choose else 0

lemma spherePoint_apply (hz : z ∈ UnitBall n) (a : MultiIndex n) :
    ⟪spherePoint z,edgeMono (surfaceArea n) a⟫_ℂ = p018_l35 z a := by
  classical
  rw [spherePoint,dif_pos hz]
  exact (sphere_eval hz).choose_spec a

theorem exercise_5_3_3 (hz : z ∈ UnitBall n) (hw : w ∈ UnitBall n) :
    ⟪spherePoint z,spherePoint w⟫_ℂ =
      ((n-1).factorial:ℂ) / (2*(π:ℂ)^n) / (1-pairing z w)^n := by
  have e {x : Space n} (hx : x ∈ UnitBall n) (a : MultiIndex n) :
      ⟪spherePoint x,sphereBasis n a⟫_ℂ = p018_l35 x a / ‖edgeMono (surfaceArea n) a‖ := by
    erw [sphereBasis_apply,inner_smul_right (spherePoint x) (edgeMono (surfaceArea n) a) (‖edgeMono (surfaceArea n) a‖:ℂ)⁻¹,spherePoint_apply hx,div_eq_inv_mul]
  have h := p163_l75 (sphereBasis n) spherePoint z w
  simp only [e hz,e hw] at h
  simpa only [ofReal_mul,ofReal_ofNat,ofReal_pow,Nat.sub_add_cancel (NeZero.pos n)] using
    weighted (n-1) (2*π^n) (by positivity) hz hw
      (u := fun i => ‖edgeMono (surfaceArea n) i‖) p165_l27 h
abbrev BallSzegoKernel := @exercise_5_3_3

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
