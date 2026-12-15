import Bartle.RealAnalysis.Chapter06.AnalyticExamples
import Bartle.RealAnalysis.Chapter06.Indeterminate

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Finset

abbrev leibniz (D E : Jet) : Jet := fun n x =>
  ∑ k ∈ range (n+1), (n.choose k:ℝ) * (D (n-k) x * E k x)

theorem pascalSum (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ)*(f k+f (k+1))) =
    ∑ k ∈ range (n+2), ((n+1).choose k:ℝ)*f k := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ' (n := n+1) (f := fun k => ((n+1).choose k:ℝ)*f k)]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
  rw [sum_range_succ' (n := n) (f := fun k => (n.choose k:ℝ)*f k),
    sum_range_succ (n := n) (f := fun k => (n.choose (k+1):ℝ)*f (k+1))]
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
  <;> ring

theorem exercise_6_4_3 {I : Set ℝ} {D E : Jet} {n : ℕ} (H : p196_l03 D n I)
    (K : p196_l03 E n I) :
    leibniz D E 0 = (fun x => D 0 x * E 0 x) ∧ p196_l03 (leibniz D E) n I := by
  constructor
  · funext x; simp [leibniz]
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk x hx
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with eq|l
    · subst n
      let f := fun j => D (k+1-j) x*E j x
      unfold leibniz
      rw [← pascalSum k f]
      apply HasDerivWithinAt.fun_sum
      intro j hj
      have p := mem_range.mp hj
      have u := ((H (k-j) (by omega) x hx).mul (K j p x hx)).const_mul (k.choose j:ℝ)
      simpa [f,show k+1-j = k-j+1 by omega] using u
    exact ih (fun j p => H j (by omega)) (fun j p => K j (by omega)) _ l x hx

abbrev flatExp (x : ℝ) := if x = 0 then (0:ℝ) else exp (-(1/x^2))
abbrev weighted (k : ℕ) (x : ℝ) := flatExp x / x^k

theorem expDominates (k : ℕ) : Tendsto (fun t : ℝ => t^k*exp (-t)) atTop (𝓝 0) := by
  simp_rw [exp_neg,← div_eq_mul_inv]
  induction k with
  | zero => simpa using vanishingConstant (Or.inl tendsto_exp_atTop) 1
  | succ k ih =>
    refine theorem_6_3_5_a (.inl rfl) (D := fun t => ((k:ℝ)+1)*t^k) (E := exp)
      ?_ (.inl tendsto_exp_atTop) ?_
    · exact Eventually.of_forall fun t =>
      ⟨by simpa using hasDerivAt_pow (k+1) t,Real.hasDerivAt_exp t,(exp_pos t).ne'⟩
    simpa [mul_div_assoc] using ih.const_mul ((k:ℝ)+1)

theorem hint_6_4_10 (k : ℕ) : AtZero (weighted k) 0 := by
  have S : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((p170_l55 0).continuousAt.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)),eventually_mem_nhdsWithin.mono fun x hx => sq_pos_of_ne_zero hx⟩
  have T := tendsto_inv_nhdsGT_zero.comp S
  have U := ((expDominates k).comp T).mul ((expDominates 0).comp T)
  rw [zero_mul] at U
  have V : AtZero (fun t => (weighted k t)^2) 0 := by
    apply U.congr'
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [weighted,flatExp,if_neg hx,Function.comp_apply,one_div,pow_zero,one_mul,inv_pow,
      div_pow,div_eq_mul_inv,← pow_mul,mul_comm 2 k]
    ring
  have W := V.sqrt
  simp only [sqrt_zero,sqrt_sq_eq_abs] at W
  exact squeeze_zero_norm (fun x => (Real.norm_eq_abs _).le) W

theorem weightedDerivative (k : ℕ) (x : ℝ) :
    HasDerivAt (weighted k) (2*weighted (k+3) x-k*weighted (k+1) x) x := by
  by_cases z : x = 0
  · subst x
    have E : ∀ j, weighted j 0 = 0 := fun j => by simp [weighted,flatExp]
    rw [E,E,mul_zero,mul_zero,sub_zero,hasDerivAt_iff_tendsto_slope]
    apply (hint_6_4_10 (k+1)).congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [slope_def_field,E,sub_zero,sub_zero,weighted,weighted,pow_succ,div_div]
  have h := ((hasDerivAt_const x (1:ℝ)).div (p170_l55 x) (pow_ne_zero _ z)).neg.exp
  have H : HasDerivAt flatExp _ x := h.congr_of_eventuallyEq
    (by filter_upwards [eventually_ne_nhds z] with t ht; simp [flatExp,ht])
  convert H.div (hasDerivAt_pow k x) (pow_ne_zero _ z) using 1
  all_goals first | rfl | (cases k <;> simp [weighted,flatExp,z,pow_add,pow_succ,Pi.pow_apply] <;> field_simp <;> ring)

-- Order recursion preserves the finite span of the weighted exponentials.
def flatJet : ℕ → ℕ → ℝ → ℝ
  | 0,k => weighted k
  | n+1,k => fun x => 2*flatJet n (k+3) x-k*flatJet n (k+1) x

theorem flatStep (n k : ℕ) (x : ℝ) :
    HasDerivAt (flatJet n k) (flatJet (n+1) k x) x ∧ flatJet n k 0 = 0 := by
  induction n generalizing k with
  | zero => exact ⟨weightedDerivative k x,by simp [flatJet,weighted,flatExp]⟩
  | succ n ih =>
    exact ⟨((ih (k+3)).1.const_mul 2).sub ((ih (k+1)).1.const_mul (k:ℝ)),
      by simp [flatJet, (ih _).2]⟩

def inverseCubeCoeff : ℕ → ℝ
  | 0 => 2
  | k+1 => inverseCubeCoeff k * (-(k:ℝ)-3)

abbrev inverseCubeJet : Jet := fun k x => inverseCubeCoeff k * x ^ (-(k:ℤ)-3)

theorem p203_l58 (n : ℕ) :
    iteratedDeriv n flatExp = flatJet n 0 ∧
    ∀ x : ℝ, x ≠ 0 → iteratedDeriv (n+1) flatExp x =
      leibniz (fun j => flatJet j 0) inverseCubeJet n x := by
  have A (n : ℕ) : iteratedDeriv n flatExp = flatJet n 0 := by
    induction n with
    | zero => funext t; simp [flatJet,weighted]
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]; funext x; exact (flatStep n 0 x).1.deriv
  refine ⟨A n,?_⟩
  rw [A]
  let I := ({0}:Set ℝ)ᶜ
  have H (m : ℕ) : p196_l03 (fun j => flatJet j 0) m I :=
    fun j _ x _ => (flatStep j 0 x).1.hasDerivWithinAt
  have K (m : ℕ) : p196_l03 inverseCubeJet m I := by
    intro j _ x hx
    have d := ((hasDerivAt_zpow (-(j:ℤ)-3) x (.inl hx)).const_mul (inverseCubeCoeff j))
    rw [show -(j:ℤ)-3-1 = -((j+1:ℕ):ℤ)-3 by omega] at d
    simpa [inverseCubeJet,inverseCubeCoeff,mul_assoc] using d.hasDerivWithinAt (s := I)
  induction n with
  | zero =>
    intro x hx
    simp [leibniz,flatJet,weighted,inverseCubeJet,inverseCubeCoeff,zpow_neg,div_eq_mul_inv,hx,inv_pow]
    <;> ring_nf <;> norm_cast <;> field_simp [hx] <;> ring
  | succ n ih =>
    intro x hx
    have P := (exercise_6_4_3 (H (n+1)) (K (n+1))).2 n (Nat.lt_succ_self n) x hx
    have U : I ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ I from hx)
    exact (flatStep (n+1) 0 x).1.unique ((P.hasDerivAt U).congr_of_eventuallyEq
      (show ∀ᶠ y in 𝓝 x, flatJet (n+1) 0 y = leibniz (fun j => flatJet j 0) inverseCubeJet n y
        from (eventually_ne_nhds hx).mono ih))

theorem exercise_6_4_10 :
    (∀ n, iteratedDeriv n flatExp 0 = 0) ∧
    (∀ x : ℝ, x ≠ 0 → ¬ Tendsto (fun n => p196_l30 (fun j => iteratedDeriv j flatExp) n 0 x)
      atTop (𝓝 0)) := by
  have B (n : ℕ) : iteratedDeriv n flatExp 0 = 0 := by
    rw [(p203_l58 n).1]; exact (flatStep n 0 0).2
  refine ⟨B,fun x hx h => ?_⟩
  simp only [p196_l30,p196_l21,B,zero_div,zero_mul,sum_const_zero,sub_zero,iteratedDeriv_zero] at h
  have e : flatExp x = 0 := tendsto_nhds_unique tendsto_const_nhds h
  simp [flatExp,hx] at e

abbrev HigherProduct := @exercise_6_4_3
abbrev FlatDominance := @hint_6_4_10
abbrev FlatRecursion := @p203_l58
abbrev FlatExponential := @exercise_6_4_10

end
end Bartle.RealAnalysis.Chapter06
