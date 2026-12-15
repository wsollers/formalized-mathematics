import Zorich.MathematicalAnalysis1.Chapter04.Approximation

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Polynomial Set Filter Real
variable {a b : ℝ} {f : ℝ → ℝ} {P Q : ℝ[X]} {n : ℕ} {x : ℕ → ℝ}

-- 190:27-27 exercise OddDegreeRoot | Reflection reverses the leading sign, hence the tails straddle zero.
theorem exercise_4_2_11_a (h : Odd P.natDegree) : ∃ x : ℝ, P.IsRoot x := by
  have d : 0 < P.degree := natDegree_pos_iff_degree_pos.mp h.pos
  have e : 0 < (P.comp (-X)).degree := by simpa using d
  have r : (P.comp (-X)).leadingCoeff = -P.leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq,h.neg_one_pow,neg_one_mul]
  have k : ∀ᶠ t in atTop, P.eval (-t) * P.eval t < 0 := by
    rcases le_total 0 P.leadingCoeff with i|i
    · filter_upwards [(P.tendsto_atTop_of_leadingCoeff_nonneg d i).eventually_gt_atTop 0,
        ((P.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos e (by linarith)).eventually_lt_atBot 0]
        with t u v using mul_neg_of_neg_of_pos (by simpa [eval_comp] using v) u
    filter_upwards [(P.tendsto_atBot_of_leadingCoeff_nonpos d i).eventually_lt_atBot 0,
        ((P.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg e (by linarith)).eventually_gt_atTop 0]
        with t u v using mul_neg_of_pos_of_neg (by simpa [eval_comp] using v) u
  obtain ⟨t,i,j⟩ := (k.and (eventually_ge_atTop 0)).exists
  obtain ⟨x,_,v⟩ := theorem_4_2_2 (show -t ≤ t by linarith) P.continuous.continuousOn i
  exact ⟨x,v⟩

-- 190:28-29 exercise SignDiscontinuities | The distinct real roots form a finite exceptional set of size at most n.
theorem exercise_4_2_11_b (h : P.natDegree = n) :
    ∃ s : Finset ℝ, s.card ≤ n ∧ ∀ y, ¬ ContinuousAt (fun z => sign (P.eval z)) y → y ∈ s := by
  classical
  refine ⟨P.roots.toFinset,(Multiset.toFinset_card_le _).trans (P.card_roots'.trans_eq h),?_⟩
  intro y i
  by_cases k : P = 0
  · exact (i (by simp [k,continuousAt_const])).elim
  rw [Multiset.mem_toFinset,mem_roots k]
  by_contra t
  exact i ((example_4_1_8 (show P.eval y ≠ 0 from t)).2.comp (f := fun z => P.eval z) P.continuous.continuousAt)

def grid (a b : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  (∀ i ≤ n+1, x i ∈ Icc a b) ∧ ∀ i j, i < j → j ≤ n+1 → x i < x j

lemma vanishAlternating {c : ℝ} (hc : c ≠ 0) (g : grid a b n x) (d : P.degree ≤ n)
    (h : ∀ i ≤ n+1, 0 ≤ c*(-1)^i*P.eval (x i)) : P = 0 := by
  classical
  let v (i) := -x i
  let s := Finset.range (n+2)
  let D (i) := ∏ j ∈ s.erase i, (v i - v j)
  have r {i j} (u : i < j) (w : j ≤ n+1) : v j < v i := neg_lt_neg (g.2 i j u w)
  have inj : InjOn v s := by
    intro i hi j hj k
    simp [s] at hi hj
    rcases lt_trichotomy i j with u|u|u
    · exact ((r u (by omega)).ne k.symm).elim
    · exact u
    exact ((r u (by omega)).ne k).elim
  have t (i) (hi : i ∈ s) : 0 < (-1)^i * D i := by
    have b : i ≤ n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have l : 0 < ∏ j ∈ Finset.range i, ((-1)*(v i-v j)) :=
      Finset.prod_pos fun j hj => mul_pos_of_neg_of_neg neg_one_lt_zero
        (sub_neg.mpr (r (Finset.mem_range.mp hj) b))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range] at l
    have u : 0 < ∏ j ∈ Finset.Ioc i (n+1), (v i-v j) :=
      Finset.prod_pos fun j hj => sub_pos.mpr (r (Finset.mem_Ioc.mp hj).1 (Finset.mem_Ioc.mp hj).2)
    have m : s.erase i = Finset.range i ∪ Finset.Ioc i (n+1) := by ext; simp [s]; omega
    have o : Disjoint (Finset.range i) (Finset.Ioc i (n+1)) := by
      simp [Finset.disjoint_left]; omega
    unfold D
    rw [m,Finset.prod_union o,← mul_assoc]
    exact mul_pos l u
  have z : (P.comp (-X)).degree < s.card := by
    rw [degree_comp_neg_X]
    exact d.trans_lt (by exact_mod_cast (show n < s.card by simp [s]))
  have e : (P.comp (-X)).coeff (s.card-1) = 0 :=
    coeff_eq_zero_of_degree_lt (by rw [degree_comp_neg_X]; exact d.trans_lt (by exact_mod_cast (show n < s.card-1 by simp [s])))
  rw [Lagrange.coeff_eq_sum inj z] at e
  simp only [eval_comp,eval_neg,eval_X,v,neg_neg] at e
  have eq : ∑ i ∈ s, c*(P.eval (x i)/D i) = 0 := by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right c e
  have pos (i) (hi : i ∈ s) : 0 ≤ c*(P.eval (x i)/D i) := by
    have j := h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have k := div_nonneg j (t i hi).le
    rw [mul_comm c, mul_assoc,mul_div_mul_left _ _ (by simp : (-1:ℝ)^i ≠ 0)] at k
    rwa [mul_div_assoc] at k
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero s
    (v := x) (fun i hi j hj k => inj hi hj (congrArg Neg.neg k)) (d.trans_lt (by exact_mod_cast (show n < s.card by simp [s])))
  intro i hi
  have l := (Finset.sum_eq_zero_iff_of_nonneg pos).mp eq i hi
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp l).resolve_left hc)).resolve_right
    (right_ne_zero_of_mul (t i hi).ne')

lemma signedComparison {c : ℝ} (hc : |c| = 1) (g : grid a b n x)
    (p : P.degree ≤ n) (q : Q.degree ≤ n)
    (k : ∀ i ≤ n+1, |f (x i)-Q.eval (x i)| ≤ c*(-1)^i*(f (x i)-P.eval (x i))) : Q = P := by
  apply sub_eq_zero.mp
  refine vanishAlternating (show c ≠ 0 by rintro rfl; norm_num at hc) g
    (degree_sub_le _ _ |>.trans (max_le q p)) ?_
  intro i hi
  rw [eval_sub]
  have t := le_abs_self (c*(-1)^i*(f (x i)-Q.eval (x i)))
  rw [abs_mul,abs_mul,hc,abs_neg_one_pow,one_mul,one_mul] at t
  linarith [k i hi]

lemma signMagnitude (t : ℝ) : sign t * t = |t| := by
  rcases lt_trichotomy t 0 with i|i|i
  · rw [sign_of_neg i,abs_of_neg i,neg_one_mul]
  · simp [i]
  rw [sign_of_pos i,abs_of_pos i,one_mul]

-- 190:30-39 exercise ValleePoussin | A common adjusted sign bounds the infimum for either degree convention, even with zero signs.
theorem exercise_4_2_11_c (h : boundedTarget a b f) (g : grid a b n x)
    (p : P.degree ≤ n) {D : Set ℝ[X]} (ne : D.Nonempty) (u : D ⊆ polyClass n)
    (s : ∃ c, ∀ i ≤ n+1, sign ((f (x i)-P.eval (x i))*(-1)^i) = c) :
    (Finset.range (n+2)).inf' (by simp) (fun i => |f (x i)-P.eval (x i)|) ≤ BestValue a b f D := by
  obtain ⟨c,k⟩ := s
  apply le_csInf (ne.image _)
  rintro _ ⟨Q,j,rfl⟩
  by_contra! z
  have t (i) (hi : i ≤ n+1) : |f (x i)-Q.eval (x i)| < |f (x i)-P.eval (x i)| :=
    (pointError h Q (g.1 i hi)).trans_lt (z.trans_le
      (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  have l : |c| = 1 := by
    have v := (abs_nonneg _).trans_lt (t 0 (by omega))
    rw [← k 0 (by omega),pow_zero,mul_one]
    rcases sign_apply_eq_of_ne_zero _ (abs_pos.mp v) with w|w <;> simp [w]
  have eq : Q = P := by
    apply signedComparison l g p (u j) (f := f)
    intro i hi
    have v := signMagnitude ((f (x i)-P.eval (x i))*(-1)^i)
    rw [k i hi,abs_mul,abs_neg_one_pow,mul_one] at v
    linarith [t i hi]
  exact (t 0 (by omega)).ne (by rw [eq])

-- 191:4-9 definition Alternant | The ordered extreme errors alternate, up to one common orientation.
def p191_l05 (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) (P : ℝ[X]) :=
  ∃ (x : ℕ → ℝ) (c : ℝ), grid a b n x ∧ |c| = 1 ∧
    ∀ i ≤ n+1, f (x i)-P.eval (x i) = (-1)^i*PolynomialError a b f P*c

-- 191:5-9 exercise AlternantUniqueness | Alternation forces every competing polynomial of no greater error to coincide.
theorem exercise_4_2_13_a (h : ContinuousOn f (Icc a b)) {D : Set ℝ[X]}
    (u : D ⊆ polyClass n) (j : P ∈ D) (k : p191_l05 a b f n P) :
    BestApproximation a b f D P ∧ ∀ Q, BestApproximation a b f D Q → Q = P := by
  obtain ⟨x,c,g,r,e⟩ := k
  have i := g.1 0 (by omega)
  have bnd := boundedContinuous h
  have z (Q : ℝ[X]) (v : Q ∈ D) (t : PolynomialError a b f Q ≤ PolynomialError a b f P) : Q = P := by
    apply signedComparison r g (u j) (u v) (f := f)
    intro m l
    refine ((pointError bnd Q (g.1 m l)).trans t).trans_eq ?_
    rw [e m l]
    have w : c*c = 1 := by rw [← sq,← sq_abs,r,one_pow]
    have y : (-1:ℝ)^m*(-1)^m = 1 := by rw [← mul_pow]; simp
    calc
      _ = (c*c)*((-1:ℝ)^m*(-1)^m)*PolynomialError a b f P := by rw [w,y,one_mul,one_mul]
      _ = _ := by ring
  have p := i.1.trans i.2
  refine ⟨(bestIff p bnd).mpr ⟨j,fun Q v => le_of_not_gt fun l =>
    l.ne (by rw [z Q v l.le])⟩,fun Q v => z Q v.1 ?_⟩
  exact ((bestIff p bnd).mp v).2 P j

abbrev OddDegreeRoot := @exercise_4_2_11_a
abbrev SignDiscontinuities := @exercise_4_2_11_b
abbrev ValleePoussin := @exercise_4_2_11_c
abbrev Alternant := @p191_l05
abbrev AlternantUniqueness := @exercise_4_2_13_a

end
end Zorich.MathematicalAnalysis1.Chapter04
