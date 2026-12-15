import Zorich.MathematicalAnalysis1.Chapter03.Products
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics
variable {a b : ℕ → ℝ} {p : ℝ}

-- 169:10-15 exercise SummableRatioErrors | Start the product at the second term because the initial numerator may vanish.
theorem exercise_3_2_10_a (d : ∀ n, b (n+1) ≠ 0)
    (r : ∀ n, b n/b (n+1) = 1+a n) (s : conv (fun n => |a n|)) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto b atTop (𝓝 c) := by
  have k (n) : 1+a (n+1) ≠ 0 := by rw [← r]; exact div_ne_zero (d n) (d _)
  obtain ⟨x,h,t⟩ := productSmall k ((summable_nat_add_iff 1).mpr (absSeries.mp s))
  have u (n : ℕ) : partialProduct (fun i => 1+a (i+1)) n = b 1/b (n+1) := by
    induction n with
    | zero => simp [partialProduct,div_self (d 0)]
    | succ n ih =>
      unfold partialProduct at ih ⊢
      rw [Finset.prod_range_succ,ih,← r,div_mul_div_cancel₀ (d n)]
  refine ⟨b 1/x,div_ne_zero (d 0) h,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  apply ((tendsto_const_nhds (x := b 1)).div t h).congr
  intro n
  rw [Pi.div_apply,u]; have := d n; have z : b 1 ≠ 0 := d 0; field_simp

-- 169:16-23 counterexample CrossedGaussIndices | If the denominator is alpha rather than a, use geometric errors with p zero.
theorem exercise_3_2_10_b_obstruction :
    ∃ u v : ℕ → ℝ, (∀ n, v (n+1) ≠ 0 ∧ u n/v (n+1) = 1+(0:ℝ)/rank n+v n) ∧
      conv (fun n => |v n|) ∧ ¬∃ c : ℝ, u ~[atTop] (fun n => c/(rank n)^(0:ℝ)) := by
  let v (n : ℕ) := (1/2:ℝ)^n
  have p (n) : 0 < v n := by unfold v; positivity
  have s : Summable v := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun n => (1+v n)*v (n+1),v,fun n => ⟨(p _).ne',by simp [(p (n+1)).ne']⟩,
    absSeries.mpr s,?_⟩
  rintro ⟨c,e⟩
  have z := s.tendsto_atTop_zero
  have q := (z.const_add 1).mul (z.comp (tendsto_add_atTop_nat 1))
  rw [mul_zero] at q
  have j := e.tendsto_nhds q
  simp only [rpow_zero,div_one] at j
  have : c = 0 := tendsto_nhds_unique tendsto_const_nhds j
  subst c
  simp only [zero_div] at e
  obtain ⟨n,h⟩ := (isEquivalent_zero_iff_eventually_zero.mp e).exists
  exact (mul_pos (add_pos one_pos (p n)) (p (n+1))).ne' h

def binomDen (p : ℝ) (n : ℕ) := (1+1/rank n)^p
def ratioError (p : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  (a n-(binomDen p n-(1+p/rank n)))/binomDen p n

lemma binomError (p : ℝ) :
    Summable fun n => binomDen p n-(1+p/rank n) := by
  have t := (p165_l92 p 1).comp_tendsto example_3_1_1.1
  have k : Summable (fun n => (1/rank n)^2) := by
    have s := (positiveBridge fun n => (one_div_pos.mpr
      (rpow_pos_of_pos (rank_pos n) (2:ℝ))).le).mp ((corollary_3_1_p 2).mpr (by norm_num))
    simpa [Real.rpow_two,div_pow] using s
  apply summable_of_isBigO_nat' k
  simpa [binomDen,Function.comp_def,Finset.sum_range_succ,falling,div_eq_mul_inv] using t

lemma ratioErrorSum (s : Summable a) (p : ℝ) : Summable (ratioError p a) := by
  have d : Tendsto (binomDen p) atTop (𝓝 1) := by
    change Tendsto (fun n => (1+1/rank n)^p) atTop (𝓝 1)
    simpa using (example_3_1_1.1.const_add 1).rpow_const
      (p := p) (Or.inl (by norm_num))
  refine summable_of_isBigO_nat' (s.sub (binomError p)) ?_
  change (fun n => (a n-(binomDen p n-(1+p/rank n)))/binomDen p n) =O[atTop] _
  simpa [div_eq_mul_inv] using
    (isBigO_refl (fun n => a n-(binomDen p n-(1+p/rank n))) atTop).mul
      ((d.inv₀ one_ne_zero).isBigO_one ℝ)

lemma rankStep (n : ℕ) : rank (n+1) = rank n+1 := by simp [rank,add_assoc]

-- 169:16-23 correction GaussAsymptotics | Use consecutive terms as in part c. The normalized ratio differs from one by a summable error.
theorem exercise_3_2_10_b_corrected (d : ∀ n, b (n+1) ≠ 0)
    (r : ∀ n, b n/b (n+1) = 1+p/rank n+a n) (s : conv (fun n => |a n|)) :
    ∃ c : ℝ, c ≠ 0 ∧ b ~[atTop] (fun n => c/(rank n)^p) := by
  let g (n : ℕ) := b n*(rank n)^p
  have l (n) := rpow_pos_of_pos (rank_pos n) p
  have z (n) : g (n+1) ≠ 0 := mul_ne_zero (d n) (l _).ne'
  have e (n) : g n/g (n+1) = 1+ratioError p a n := by
    have v : binomDen p n = rank (n+1)^p/rank n^p := by
      rw [binomDen,← Real.div_rpow (rank_pos _).le (rank_pos _).le,
        rankStep,add_div,div_self (rank_pos n).ne']
    unfold g ratioError
    rw [mul_div_mul_comm,r n,v]
    have := l n; have := l (n+1)
    field_simp; ring
  obtain ⟨c,h,t⟩ := exercise_3_2_10_a z e (absSeries.mpr (ratioErrorSum (absSeries.mp s) p))
  refine ⟨c,h,isEquivalent_of_tendsto_one ?_⟩
  have w := t.div_const c
  rw [div_self h] at w
  exact w.congr fun n => by simp only [Pi.div_apply,g,div_div_eq_mul_div]

lemma eventuallySigned (h : conv b)
    (s : (∀ᶠ n in atTop, 0 ≤ b n) ∨ (∀ᶠ n in atTop, b n ≤ 0)) : Summable b := by
  rcases s with s|s
  · have e : b =ᶠ[atTop] (fun n => |b n|) := s.mono fun _ p => (abs_of_nonneg p).symm
    exact absSeries.mp ((corollary_3_1_6 e).mp h)
  have e : b =ᶠ[atTop] (fun n => -|b n|) := s.mono fun _ p => by simp [abs_of_nonpos p]
  have k := oneSign (.inr fun n => neg_nonpos.mpr (abs_nonneg (b n))) ((corollary_3_1_6 e).mp h)
  exact k.congr_cofinite (by simpa [Nat.cofinite_eq_atTop] using e.symm)

-- 169:24-35 exercise GaussTest | Below and at the threshold even ordered convergence fails by eventual one-sidedness.
theorem exercise_3_2_10_c (d : ∀ n, b (n+1) ≠ 0)
    (r : ∀ n, b n/b (n+1) = 1+p/rank n+a n) (s : conv (fun n => |a n|)) :
    (1 < p → conv (fun n => |b n|)) ∧ (p ≤ 1 → ¬conv b) := by
  obtain ⟨c,k,h⟩ := exercise_3_2_10_b_corrected d r s
  have t (n) := rpow_pos_of_pos (rank_pos n) p
  have j := (positiveBridge fun n => (one_div_pos.mpr (t n)).le).symm.trans (corollary_3_1_p p)
  constructor
  · intro w
    apply absSeries.mpr
    apply h.summable_iff_nat.mpr
    simpa [div_eq_mul_inv] using (j.mpr w).mul_left c
  intro u v
  have l : Summable b := by
    apply eventuallySigned v
    rcases k.lt_or_gt with q|q
    · exact .inr (h.eventually_nonpos (.of_forall fun i => div_nonpos_of_nonpos_of_nonneg q.le (t i).le))
    exact .inl (h.eventually_nonneg (.of_forall fun i => (div_pos q (t i)).le))
  apply u.not_gt
  apply j.mp
  exact ((h.summable_iff_nat.mp l).div_const c).congr fun i => by have := t i; field_simp

def gaussPower (u : ℕ → ℝ) (n : ℕ) := ((1+u (n+1))/u n)^(n+1)

lemma largeRatios (p : ∀ n, 0 < a n) :
    ∃ᶠ n in atTop, 1+1/rank n ≤ (1+a (n+1))/a n := by
  by_contra w
  obtain ⟨N,k⟩ := eventually_atTop.1 (not_frequently.mp w)
  have u (n : ℕ) (l : N ≤ n) :
      a n/rank n + H (n+1) ≤ a N/rank N + H (N+1) := by
    induction n, l using Nat.le_induction with
    | base => exact le_rfl
    | succ n l ih =>
      refine le_trans ?_ ih
      have e : H (n+1+1) = H (n+1)+1/rank (n+1) := Finset.sum_range_succ _ _
      rw [e,rankStep]
      have i := (div_lt_iff₀ (p n)).mp (lt_of_not_ge (k n l))
      have := rank_pos n
      have z : (1+a (n+1))/(rank n+1) < a n/rank n := by
        rw [div_lt_div_iff₀ (by positivity) this]
        field_simp at i
        nlinarith
      rw [add_div] at z
      linarith
  obtain ⟨m,q,h⟩ := ((eventually_ge_atTop N).and
    ((example_3_1_21.2.1.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_atTop (a N/rank N+H (N+1))))).exists
  exact h.not_ge (le_trans (le_add_of_nonneg_left (div_pos (p m) (rank_pos m)).le) (u m q))

-- 169:36-45 exercise SharpExponentialBound | A harmonic descent after division by rank forces infinitely many Euler lower bounds.
theorem exercise_3_2_11 (p : ∀ n, 0 < a n) : (exp 1 : EReal) ≤ upper (gaussPower a) := by
  apply (le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y k
  have v := (EReal.tendsto_coe.mpr example_3_1_13.1).eventually (eventually_gt_nhds k)
  exact ((largeRatios p).and_eventually v).mono fun n h =>
    lt_of_lt_of_le h.2 (EReal.coe_le_coe_iff.mpr
      (pow_le_pow_left₀ (by have := rank_pos n; positivity) h.1 _))

def slowlyLinear (x : ℝ) := x*(1+log x)

-- 169:44-45 exercise AttainingExponentialBound | The positive sequence n times one plus log n attains the bound as a genuine limit.
theorem exercise_3_2_11_sharp :
    (∀ n, 0 < slowlyLinear (rank n)) ∧ upper (gaussPower (slowlyLinear ∘ rank)) = exp 1 := by
  have p (n) : 0 < slowlyLinear (rank n) :=
    mul_pos (rank_pos n) (add_pos_of_pos_of_nonneg one_pos (log_nonneg (by simp [rank])))
  refine ⟨p,?_⟩
  let g (x : ℝ) := (1+slowlyLinear (x+1))/slowlyLinear x-1
  have t : Tendsto (fun x : ℝ => x*g x) atTop (𝓝 1) := by
    have r := tendsto_mul_log_one_add_div_atTop 1
    have d : Tendsto (fun x : ℝ => log (1+1/x)) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero.const_add (1:ℝ)).log
        (show (1:ℝ)+0 ≠ 0 by norm_num)
    have u := ((r.add d).const_add 1).div_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_log_atTop)
    have w := u.const_add 1
    rw [add_zero] at w
    apply w.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    have b : 0 < x := zero_lt_one.trans h
    have c := add_pos_of_pos_of_nonneg one_pos (log_nonneg h.le)
    have e : log (x+1) = log x+log (1+1/x) := by
      rw [← Real.log_mul b.ne' (by positivity),mul_add,mul_one,mul_div_cancel₀ _ b.ne']
    unfold g slowlyLinear
    rw [e]
    field_simp; ring
  apply (EReal.tendsto_coe.mpr (show Tendsto (gaussPower (slowlyLinear ∘ rank)) atTop
    (𝓝 (exp 1)) from ?_)).limsup_eq
  apply ((Real.tendsto_one_add_rpow_exp_of_tendsto t).comp rankTop).congr
  intro n
  simp only [Function.comp_apply,g,gaussPower,rankStep,
    show ∀ u : ℝ, 1+(u-1) = u from fun u => by ring]
  rw [show rank n = ((n+1:ℕ):ℝ) by simp [rank],Real.rpow_natCast]

abbrev SummableRatioErrors := @exercise_3_2_10_a
abbrev CrossedGaussIndices := @exercise_3_2_10_b_obstruction
abbrev GaussAsymptotics := @exercise_3_2_10_b_corrected
abbrev GaussTest := @exercise_3_2_10_c
abbrev SharpExponentialBound := @exercise_3_2_11
abbrev AttainingExponentialBound := @exercise_3_2_11_sharp

end
end Zorich.MathematicalAnalysis1.Chapter03
