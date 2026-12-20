import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Reproducing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Support
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Filter Set Metric Complex Polynomial
open scoped InnerProductSpace ComplexConjugate Real Topology ENNReal
variable {n : ℕ} {U : Set (Space n)}

lemma power_independent {H : Type*} [AddCommGroup H] [Module ℂ H] (v : ℕ → H)
    {X : Type*} {D : Set X} {t w : X → ℂ} (inf : (t '' D).Infinite)
    (nz : ∀ x ∈ D, w x ≠ 0) (eval : ∀ x ∈ D, ∃ L : H →ₗ[ℂ] ℂ,
      ∀ j, L (v j) = w x * t x ^ j) : LinearIndependent ℂ v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c e
  let P : Polynomial ℂ := ∑ j ∈ s, C (c j) * Polynomial.X^j
  have zero : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    apply inf.mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨L,h⟩ := eval x hx
    have a := congrArg L e
    simp only [map_sum,map_smul,map_zero,smul_eq_mul,h] at a
    change P.eval (t x) = 0
    apply (mul_eq_zero.mp (show w x * P.eval (t x) = 0 by
      simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
      simpa [mul_left_comm,mul_comm,mul_assoc] using a)).resolve_left (nz x hx)
  intro i hi
  simpa [P,coeff_sum,coeff_C_mul,coeff_X_pow,hi] using congrArg (fun Q => coeff Q i) zero

lemma infinite_coordinate (u : Chapter00.p006_l08 U) (i : Fin n) :
    ((fun x : Space n => x i) '' U).Infinite := by
  obtain ⟨x,hx⟩ := u.2.nonempty
  apply infinite_of_mem_nhds (x i)
  have c : Continuous (fun t => Function.update x i t) := (update_diff x i).continuous
  filter_upwards [c.continuousAt.preimage_mem_nhds
    (u.1.mem_nhds (show Function.update x i (x i) ∈ U by simpa))] with t ht
  exact ⟨_,ht,Function.update_self ..⟩

lemma bounded_mem {f : Space n → ℂ} (o : IsOpen U) (b : Bornology.IsBounded U)
    (c : ContinuousOn f (closure U)) : MemLp f 2 (bulk U) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((c.mono subset_closure).aestronglyMeasurable o.measurableSet)).mpr
  exact ((c.norm.pow 2).integrableOn_compact b.isCompact_closure).mono_set subset_closure

theorem exercise_5_2_1 [NeZero n] (u : Chapter00.p006_l08 U) (b : Bornology.IsBounded U) :
    ¬ Module.Finite ℂ (A U) := by
  let i : Fin n := 0
  let f (j : ℕ) (x : Space n) := x i ^ j
  have d (j) : Differentiable ℂ (f j) := by unfold f; fun_prop
  let v (j : ℕ) := embed (d j).differentiableOn
    (bounded_mem u.1 b (d j).continuous.continuousOn)
  intro finite
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  apply power_independent v (w := fun _ => 1) (infinite_coordinate u i) (by simp)
  intro x hx
  exact ⟨(p162_l03 u.1 hx).toLinearMap,fun j => by
    rw [one_mul]; exact rep_embed u.1 _ _ hx⟩
abbrev InfiniteBoundedBergman := @exercise_5_2_1

lemma arbitrary_box_estimate (o : IsOpen U) (F : A U) (x : Space n) (r : Radius n)
    (s : closure (definition_1_1_1 x r) ⊆ U) :
    Real.sqrt (∏ i, (r.val i)^2 * π) * ‖rep F x‖ ≤ ‖F‖ := by
  let D := definition_1_1_1 x r
  have e := exercise_1_2_10 o s (of_joint o (rep_diff F))
  have t := pair_bound (box_open x r).measurableSet (subset_closure.trans s)
    ((measure_mono subset_closure).trans_lt (compact_box x r).measure_lt_top) (rep_ae F)
  have vol : volume.real D = ∏ i, (r.val i)^2 * π := by
    rw [Measure.real,show D = univ.pi (fun i => ball (x i) (r.val i)) by
      ext; simp [D,definition_1_1_1],volume_pi_pi,ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_ofReal (r.property i).le,
      NNReal.coe_real_pi]
  have p : 0 < volume.real D := by
    rw [vol]; exact Finset.prod_pos fun i _ => mul_pos (pow_pos (r.property i) _) Real.pi_pos
  rw [eq_inv_smul_iff₀ p.ne'] at e
  rw [← e,norm_smul,Real.norm_eq_abs,abs_of_pos p] at t
  rw [← vol]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr p)
  rwa [← mul_assoc,Real.mul_self_sqrt p.le]

lemma vanishes_on_cylinder (o : IsOpen U) (F : A U) (x : Space n) (j : Fin n)
    {δ : ℝ} (p : 0 < δ) (s : ∀ y : Space n, (∀ i ≠ j, dist (y i) (x i) ≤ δ) → y ∈ U) :
    rep F x = 0 := by
  classical
  by_contra ne
  let C := (δ^2 * π)^n
  have c : 0 < C := by unfold C; positivity
  have d := mul_pos (Real.sqrt_pos.mpr c) (norm_pos_iff.mpr ne)
  let R := ‖F‖ / (Real.sqrt C * ‖rep F x‖) + 1
  have q : 0 < R := by unfold R; positivity
  let r : Radius n := ⟨fun i => δ * (if i = j then R else 1),fun i =>
    mul_pos p (by split <;> positivity)⟩
  have a : closure (definition_1_1_1 x r) ⊆ U := by
    rw [closed_box]
    intro y hy
    exact s y fun i ni => by simpa [r,ni,mem_closedBall] using hy i
  have h := arbitrary_box_estimate o F x r a
  have vol : (∏ i, (r.val i)^2 * π) = C * R^2 := by
    have k (i) : (r.val i)^2 * π = δ^2 * π * (if i = j then R^2 else 1) := by
      by_cases e : i = j <;> simp [r,e] <;> ring
    simp only [k,Finset.prod_mul_distrib]
    simp [C,mul_pow]
  rw [vol,Real.sqrt_mul c.le,Real.sqrt_sq q.le] at h
  have t : ‖F‖ < R * (Real.sqrt C * ‖rep F x‖) := by
    unfold R
    rw [add_mul,div_mul_cancel₀ _ d.ne',one_mul]
    linarith
  exact t.not_ge (by convert! h using 1 <;> ring)

theorem exercise_5_2_2_a [NeZero n] : Subsingleton (A (univ : Set (Space n))) := by
  constructor
  intro F G
  have v (H : A (univ : Set (Space n))) (x) : rep H x = 0 :=
    vanishes_on_cylinder isOpen_univ H x 0 zero_lt_one (fun _ _ => mem_univ _)
  apply Subtype.ext
  exact Lp.ext ((rep_ae F).symm.trans (EventuallyEq.trans (Eventually.of_forall fun x =>
    (v F x).trans (v G x).symm) (rep_ae G)))
abbrev EntireSquareIntegrableTrivial := @exercise_5_2_2_a

theorem exercise_5_2_2_b :
    Subsingleton (A {x : Space 2 | ‖x 0‖ < 1}) := by
  let D := {x : Space 2 | ‖x 0‖ < 1}
  have o : IsOpen D := isOpen_lt (continuous_apply _).norm continuous_const
  have v (H : A D) (x) (hx : x ∈ D) : rep H x = 0 := by
    change ‖x 0‖ < 1 at hx
    apply vanishes_on_cylinder o H x 1 (half_pos (sub_pos.mpr hx))
    intro y t
    change ‖y 0‖ < 1
    have h := t 0 (by decide)
    rw [dist_eq_norm_sub] at h
    linarith [norm_sub_norm_le (y 0) (x 0)]
  constructor
  intro F G
  apply Subtype.ext
  refine Lp.ext ((rep_ae F).symm.trans (EventuallyEq.trans ?_ (rep_ae G)))
  filter_upwards [ae_restrict_mem o.measurableSet] with x hx
  rw [v F x hx,v G x hx]
abbrev DiscTimesPlaneTrivial := exercise_5_2_2_b

theorem example_5_2_4 [NeZero n] (z w : Space n) :
    p162_l09 isOpen_univ z w = 0 := by
  letI := exercise_5_2_2_a (n := n)
  rw [p162_l09,Subsingleton.elim (point isOpen_univ z) 0,inner_zero_left]
abbrev EntireKernelZero := @example_5_2_4

theorem exercise_5_2_4_b [NeZero n] :
    ∃ U : Set (Space n), ∃ o : IsOpen U, IsConnected U ∧ ¬ Bornology.IsBounded U ∧
      ∃ z ∈ U, p162_l09 o z z = 0 :=
  ⟨univ,isOpen_univ,isConnected_univ,Chapter04.unbounded_space 0,0,mem_univ _,example_5_2_4 _ _⟩
abbrev UnboundedZeroDiagonal := @exercise_5_2_4_b

theorem exercise_5_2_2_c :
    ∃ D : Set (Space 1), Chapter00.p006_l08 D ∧ ¬ Bornology.IsBounded D ∧
      ¬ Module.Finite ℂ (A D) := by
  let D := {x : Space 1 | 0 < (x 0).re}
  have o : IsOpen D := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))
  have u : Chapter00.p006_l08 D := by
    have c : Convex ℝ D := by
      intro x hx y hy a b ha hb h
      change 0 < (x 0).re at hx
      change 0 < (y 0).re at hy
      change 0 < ((a • x + b • y) 0).re
      simp only [Pi.add_apply,Pi.smul_apply,add_re,Complex.smul_re,smul_eq_mul]
      rcases ha.eq_or_lt with e | e
      · subst a; simpa [show b = 1 by linarith] using hy
      positivity
    exact ⟨o,c.isConnected ⟨fun _ => 1,by simp [D]⟩⟩
  refine ⟨D,u,?_,?_⟩
  · intro b
    obtain ⟨R,p,s⟩ := b.exists_pos_norm_lt
    have h := (norm_le_pi_norm (fun _ : Fin 1 => (R:ℂ)) 0).trans_lt
      (s _ (by simpa [D] using p))
    simpa [abs_of_pos p] using h
  let t (x : Space 1) := (1 + x 0)⁻¹
  have low (x) (hx : x ∈ D) : 1 ≤ ‖1+x 0‖ := by
    apply le_trans _ (re_le_norm _)
    simpa using (show 0 < (x 0).re from hx).le
  have d : DifferentiableOn ℂ t D :=
    (show Differentiable ℂ (fun x : Space 1 => 1+x 0) by fun_prop).differentiableOn.inv
      (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le one_pos (low x hx)))
  have m (j : ℕ) : MemLp (fun x => t x^(j+2)) 2 (bulk D) := by
    have a := ((d.pow (j+2)).continuousOn.aestronglyMeasurable (μ := volume) o.measurableSet)
    apply (memLp_two_iff_integrable_sq_norm a).mpr
    have k : Integrable (fun x : Space 1 => (1+‖x‖)^(-(4:ℝ))) volume :=
      integrable_one_add_norm (by norm_num [Space,p013_l04,Module.finrank_pi_fintype])
    refine Integrable.mono' ((k.const_mul (3^4:ℝ)).integrableOn) (a.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem o.measurableSet] with x hx
    have b : 1 + ‖x‖ ≤ 3*‖1+x 0‖ := by
      have v : ‖x‖ ≤ ‖x 0‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun i => by rw [Subsingleton.elim i 0])
      have j := norm_sub_le (1+x 0) 1
      rw [add_sub_cancel_left,norm_one] at j
      linarith [low x hx]
    have p := low x hx
    simp only [Real.norm_eq_abs,abs_pow,abs_norm,Pi.pow_apply,t,norm_pow,norm_inv,
      Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),Real.rpow_ofNat]
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ p)
        (by omega : 2 ≤ j+2)) 2)
    rw [← pow_mul,show 2*2 = (4:ℕ) from rfl,inv_pow,← div_eq_mul_inv,← div_pow]
    have h : ‖1+x 0‖⁻¹ ≤ 3 / (1+‖x‖) := by
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]; exact b
    simpa only [inv_pow] using pow_le_pow_left₀ (by positivity) h 4
  let v (j : ℕ) := embed (d.pow (j+2)) (m j)
  intro fin
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  have inf : (t '' D).Infinite := by
    have inj : InjOn t D := by
      intro x _ y _ e
      have a : x 0 = y 0 := by simpa [t] using e
      funext i; rwa [Subsingleton.elim i 0]
    exact (infinite_image_iff inj).mpr (infinite_of_mem_nhds _ (o.mem_nhds u.2.nonempty.choose_spec))
  apply power_independent v inf (w := fun x => t x^2)
  · intro x hx
    exact pow_ne_zero _ (inv_ne_zero (norm_pos_iff.mp (one_pos.trans_le (low x hx))))
  intro x hx
  refine ⟨(p162_l03 o hx).toLinearMap,fun j => ?_⟩
  change rep (v j) x = _
  unfold v
  rw [rep_embed o _ _ hx,pow_add,mul_comm]; rfl
abbrev HalfPlaneInfiniteBergman := exercise_5_2_2_c

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
