import Bartle.RealAnalysis.Chapter06.MeanValue

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Chapter05
variable {a b x α : ℝ} {f D : ℝ → ℝ}

theorem example_6_2_9_a (h : a < b) :
    (sin a = 0 → sin b = 0 → ∃ c ∈ Ioo a b, cos c = 0) ∧
    (cos a = 0 → cos b = 0 → ∃ c ∈ Ioo a b, sin c = 0) := by
  refine ⟨theorem_6_2_3 h continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x),fun p q => ?_⟩
  simpa using theorem_6_2_3 h continuous_cos.continuousOn (D := fun t => -sin t)
    (fun t _ => Real.hasDerivAt_cos t) p q

theorem weightedZero {u v g : ℝ → ℝ} (p : 0 < a) (l : a < b)
    (h : ∀ x > 0, HasDerivAt (fun t => u t*f t) (v x*g x) x)
    (z : ∀ x > 0, v x ≠ 0) (e : f a = 0) (r : f b = 0) :
    ∃ c ∈ Ioo a b, g c = 0 := by
  obtain ⟨c,hc,w⟩ := theorem_6_2_3 l (f := fun t => u t*f t) (D := fun t => v t*g t)
    (fun x hx => (h x (p.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h x (p.trans hx.1)) (by simp [e]) (by simp [r])
  exact ⟨c,hc,(mul_eq_zero.mp w).resolve_left (z c (p.trans hc.1))⟩

theorem p184_l19 (J : ℕ → ℝ → ℝ) (n : ℕ) (m : ℤ) (p : 0 < a) (l : a < b)
    (up : ∀ x > 0, HasDerivAt (fun t => t^m*J n t) (-(x^(-(n:ℤ)))*J (n+1) x) x)
    (down : ∀ x > 0, HasDerivAt (fun t => t^(n+1)*J (n+1) t) (x^(n+1)*J n x) x) :
    (J n a = 0 → J n b = 0 → ∃ c ∈ Ioo a b, J (n+1) c = 0) ∧
    (J (n+1) a = 0 → J (n+1) b = 0 → ∃ c ∈ Ioo a b, J n c = 0) :=
  ⟨weightedZero (u := fun t => t^m) (v := fun t => -(t^(-(n:ℤ)))) p l up
    (fun _ h => neg_ne_zero.mpr (zpow_ne_zero _ h.ne')),
    weightedZero (u := fun t => t^(n+1)) (v := fun t => t^(n+1)) p l down (fun _ h => by positivity)⟩

theorem p184_l22_counterexample (F : ℝ → ℝ) (z : F 1 ≠ 0) (d : ℝ) :
    ¬ (HasDerivAt (fun t => t^(0:ℤ)*F t) d 1 ∧ HasDerivAt (fun t => t^(-1:ℤ)*F t) d 1) := by
  simp only [zpow_zero,one_mul,zpow_neg_one]
  rintro ⟨h,k⟩
  have e := k.unique ((hasDerivAt_inv (by norm_num : (1:ℝ) ≠ 0)).mul h)
  norm_num at e; exact z (by linarith)

theorem example_6_2_9_b :
    (∃ c ∈ Ioo (100:ℝ) 105, √105-10 = 5/(2*√c)) ∧
    10.2272 < √105 ∧ 5/22 < √105-10 ∧ 0.2439 < (5:ℝ)/(2*10.25) ∧
    5/(2*10.25) < √105-10 ∧ 10.2439 < √105 ∧ √105 < 10.2500 := by
  obtain ⟨c,hc,e⟩ := theorem_6_2_4 (by norm_num : (100:ℝ) < 105) continuous_sqrt.continuousOn
    (D := fun t => 1/(2*√t)) (fun _ h => exercise_6_1_1_c (by linarith [h.1]))
  have H := sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
  have P := sqrt_nonneg (105:ℝ)
  have T : √(100:ℝ) = 10 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 100),sqrt_nonneg 100]
  rw [T] at e
  refine ⟨⟨c,hc,by rw [e]; ring⟩,?_⟩
  refine ⟨?_,?_,by norm_num,?_,?_,?_⟩ <;> nlinarith

theorem example_6_2_10_a (x : ℝ) : HasDerivAt exp (exp x) x ∧
    1+x ≤ exp x ∧ (exp x = 1+x ↔ x = 0) := by
  refine ⟨Real.hasDerivAt_exp x,?_⟩
  by_cases h : x = 0
  · simp [h]
  have t := Real.add_one_lt_exp h
  exact ⟨by linarith,iff_of_false (by linarith) h⟩

theorem hint_6_2_6 (h : a < b) : ∃ c ∈ Ioo a b, |sin a-sin b| = |cos c| * |b-a| := by
  obtain ⟨c,t,e⟩ := theorem_6_2_4 h continuous_sin.continuousOn (D := cos)
    (fun x _ => Real.hasDerivAt_sin x)
  exact ⟨c,t,by rw [abs_sub_comm,e,abs_mul]⟩

theorem exercise_6_2_6 (x y : ℝ) : |sin x-sin y| ≤ |x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]; exact this y x (le_of_not_ge h)
  rcases h.eq_or_lt with rfl|l
  · simp
  obtain ⟨c,_,e⟩ := hint_6_2_6 l
  rw [e,abs_sub_comm x]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem example_6_2_10_b (h : 0 ≤ x) : -x ≤ sin x ∧ sin x ≤ x :=
  abs_le.mp (by simpa [abs_of_nonneg h] using exercise_6_2_6 x 0)

theorem example_6_2_10_c (h : 1 < α) (q : -1 < x) :
    1+α*x ≤ (1+x)^α ∧ ((1+x)^α = 1+α*x ↔ x = 0) := by
  by_cases z : x = 0
  · simp [z]
  have t := one_add_mul_self_lt_rpow_one_add q.le z h
  exact ⟨t.le,iff_of_false t.ne' z⟩

theorem example_6_2_10_d (p : 0 < α) (q : α < 1) (h : 0 ≤ x) :
    x^α ≤ α*x+(1-α) ∧ (x^α = α*x+(1-α) ↔ x = 1) := by
  by_cases z : x = 1
  · subst x; rw [one_rpow]; constructor <;> simp
  have t := rpow_one_add_lt_one_add_mul_self (by linarith : -1 ≤ x-1) (sub_ne_zero.mpr z) p q
  rw [show 1+(x-1) = x by ring] at t
  exact ⟨by linarith,iff_of_false (by linarith) z⟩

theorem p186_l03 (p : 0 < α) (q : α < 1) (u : 0 < a) (v : 0 < b) :
    a^α*b^(1-α) ≤ α*a+(1-α)*b ∧ (a^α*b^(1-α) = α*a+(1-α)*b ↔ a = b) := by
  obtain ⟨l,e⟩ := example_6_2_10_d p q (div_pos u v).le
  have E : a^α*b^(1-α) = (a/b)^α*b := by
    rw [div_rpow u.le v.le,rpow_sub v,rpow_one]; ring
  rw [E,show α*a+(1-α)*b = (α*(a/b)+(1-α))*b by field_simp,
    mul_le_mul_iff_left₀ v,mul_left_inj' v.ne',e,div_eq_one_iff_eq v.ne']
  exact ⟨l,Iff.rfl⟩

theorem hint_6_2_5 {n : ℕ} (p : 2 ≤ n) :
    StrictAntiOn (fun x : ℝ => rootN n x - rootN n (x-1)) (Ici 1) := by
  let r := (n:ℝ)⁻¹
  have v : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have q : 0 < r := inv_pos.mpr (zero_lt_one.trans v)
  have t : r < 1 := inv_lt_one_of_one_lt₀ v
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · unfold rootN p165_l27; fun_prop (disch := positivity)
  rw [interior_Ici]
  intro x hx
  have w : 0 < x-1 := sub_pos.mpr hx
  have u : 0 < x := by linarith
  have H := (Real.hasDerivAt_rpow_const (p := r) (.inl u.ne')).sub
    ((Real.hasDerivAt_rpow_const (p := r) (.inl w.ne')).comp x ((hasDerivAt_id' x).sub_const 1))
  change deriv ((fun x : ℝ => x^r) - (fun x : ℝ => x^r) ∘ (fun x : ℝ => x-1)) x < 0
  rw [H.deriv,mul_one,sub_neg]
  exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg w (by linarith) (sub_neg.mpr t)) q

theorem exercise_6_2_5 (u : b < a) (v : 0 < b) {n : ℕ} (p : 2 ≤ n) :
    rootN n a - rootN n b < rootN n (a-b) := by
  have h := (one_lt_div v).mpr u
  have E := hint_6_2_5 p (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold rootN p165_l27 at *
  dsimp only at E
  rw [show a/b-1 = (a-b)/b by field_simp,div_rpow (v.trans u).le v.le,
    div_rpow (sub_nonneg.mpr u.le) v.le,one_rpow,sub_self,zero_rpow (by positivity),sub_zero,
    ← sub_div,div_lt_iff₀ (by positivity)] at E
  linarith

theorem exercise_6_2_7 (h : 1 < x) : (x-1)/x < log x ∧ log x < x-1 := by
  have p : 0 < x := zero_lt_one.trans h
  obtain ⟨c,⟨u,v⟩,e⟩ := theorem_6_2_4 h (f := log) (D := fun t => t⁻¹)
    (fun t ht => (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).continuousAt.continuousWithinAt)
    (fun t ht => Real.hasDerivAt_log (by linarith [ht.1]))
  rw [log_one,sub_zero,← div_eq_inv_mul] at e
  rw [e]
  exact ⟨div_lt_div_of_pos_left (by linarith) (by linarith) v,div_lt_self (by linarith) u⟩

abbrev InterlacingCircularZeros := @example_6_2_9_a
abbrev AdjacentBesselZeros := @p184_l19
abbrev BesselWeightObstruction := @p184_l22_counterexample
abbrev RootOneHundredFive := @example_6_2_9_b
abbrev ExponentialTangent := @example_6_2_10_a
abbrev SineSecantMagnitude := @hint_6_2_6
abbrev SineNonexpansive := @exercise_6_2_6
abbrev SineBoundsByMeanValue := @example_6_2_10_b
abbrev RealBernoulli := @example_6_2_10_c
abbrev FractionalTangent := @example_6_2_10_d
abbrev WeightedArithmeticGeometric := @p186_l03
abbrev RootGapMonotone := @hint_6_2_5
abbrev RootGapStrict := @exercise_6_2_5
abbrev LogarithmSecants := @exercise_6_2_7

end
end Bartle.RealAnalysis.Chapter06
