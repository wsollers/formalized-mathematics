import Bridger.RealAnalysisConstructive.Chapter07.TaylorSums

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
variable {x : ℝ}

theorem exercise_7_4_4_a (x : ℝ) :
    let s := fun n => (-1:ℝ)^n*logWeight n x
    (Conv s ↔ x ∈ Ioc (-1) 1) ∧ (x ∈ Ioc (-1) 1 → SumTo s (log (1+x))) := by
  intro s
  have E : s = fun n => -logWeight n (-x) := by ext n; simp [s,logWeight,neg_pow x,pow_succ]; ring
  rw [E]
  constructor
  · rw [← exercise_7_3_7_d]
    constructor <;> rintro ⟨z,h⟩ <;> refine ⟨-z,?_⟩ <;> change Tendsto (fun N => ∑ j ∈ Finset.range N, _) atTop _ <;> simpa [SumTo,pref] using (h.neg : Tendsto (fun N => -pref _ N) atTop (𝓝 (-z)))
  intro i; change Tendsto (fun N => ∑ j ∈ Finset.range N, -logWeight j (-x)) atTop _
  simpa [SumTo,pref,sums] using example_7_3_32_logs.2 _ i

theorem exercise_7_4_4_b (x : ℝ) :
    let s := fun n : ℕ => x^(2*n+1)/(2*n+1:ℝ)
    (Conv s ↔ |x| < 1) ∧ (|x| < 1 → SumTo s (log ((1+x)/(1-x))/2)) := by
  intro s
  have A (i : |x| < 1) : SumTo s (log ((1+x)/(1-x))/2) := by
    convert ofSum ((example_7_3_32_odd i).div_const 2) using 1
    ext; unfold s; ring
  refine ⟨⟨fun k => lt_of_not_ge fun p => p133_l119.2 ?_,fun i => ⟨_,A i⟩⟩,A⟩
  have H : Conv (fun n => 2*|s n|) := by
    obtain ⟨z,w⟩ := k
    rcases le_total 0 x with q|q
    · exact ⟨_,by simpa [s,abs_div,abs_pow,abs_of_nonneg q,show ∀ n : ℕ, |2*(n:ℝ)+1| = 2*n+1 by intro; exact abs_of_nonneg (by positivity)] using w.scale 2⟩
    have E (n) : |s n| = -s n := abs_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by
        rw [pow_succ,pow_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) _) q) (by positivity))
    exact ⟨_,by simpa [E] using w.scale (-2)⟩
  apply theorem_3_3_17_1 _ H
  apply Eventually.of_forall; intro n
  simp [harm,s,abs_div,abs_pow]
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+1)] <;> field_simp <;> nlinarith [one_le_pow₀ p (n := 2*n+1),Nat.cast_nonneg (α := ℝ) n]

def tripleCoeff (n : ℕ) : ℝ := if (n+1)%3 = 0 then -2 else 1
def tripleLog (x : ℝ) (n : ℕ) := tripleCoeff n*logWeight n x

lemma triplePrefix (x : ℝ) (n : ℕ) :
    pref (tripleLog x) (3*n) = sums logWeight (3*n) x-sums logWeight n (x^3) := by
  induction n with
  | zero => simp [sums,pref]
  | succ n ih =>
    unfold sums at *
    rw [Nat.mul_succ,step,step,step,ih,step,step,step,step]
    unfold tripleLog tripleCoeff logWeight harm
    simp only [if_neg (by omega : (3*n+1)%3 ≠ 0),if_neg (by omega : (3*n+1+1)%3 ≠ 0),
      if_pos (by omega : (3*n+1+1+1)%3 = 0),← pow_mul,show 3*(n+1) = 3*n+1+1+1 by omega]
    push_cast; field_simp; ring

lemma tripleConv (i : |x| ≤ 1) : Conv (tripleLog x) := by
  have H (y : ℝ) (p : y ∈ Icc (0:ℝ) 1) : Conv (tripleLog y) := by
    have E (n) : pref tripleCoeff (3*n) = 0 := by
      induction n with
      | zero => simp [pref]
      | succ n ih =>
        rw [Nat.mul_succ,step,step,step,ih]
        simp [tripleCoeff,show (3*n+1)%3 ≠ 0 by omega,show (3*n+1+1)%3 ≠ 0 by omega,
          show (3*n+1+1+1)%3 = 0 by omega] <;> norm_num
    have B : boundedPrefixes tripleCoeff 2 := by
      intro k
      obtain ⟨n,w⟩ : ∃ n, k+1 = 3*n ∨ k+1 = 3*n+1 ∨ k+1 = 3*n+2 := ⟨(k+1)/3,by omega⟩
      rcases w with w|w|w <;> rw [w] <;> simp [step,E,tripleCoeff,
        show (3*n+1)%3 ≠ 0 by omega,show (3*n+1+1)%3 ≠ 0 by omega] <;> norm_num
    have d : Antitone (fun n => logWeight n y) := fun n m l =>
      mul_le_mul (pow_le_pow_of_le_one p.1 p.2 (by omega)) (harmAnti l)
        (by unfold harm; positivity) (pow_nonneg p.1 _)
    have t : Lim (fun n => logWeight n y) 0 := squeeze_zero
      (fun _ => mul_nonneg (pow_nonneg p.1 _) (by unfold harm; positivity))
      (fun _ => mul_le_of_le_one_left (by unfold harm; positivity) (pow_le_one₀ p.1 p.2)) p133_l119.1
    obtain ⟨z,k⟩ := theorem_3_3_38 (fun n => mul_nonneg (pow_nonneg p.1 _) (by unfold harm; positivity)) d t B
    exact ⟨z,by rw [show tripleLog y = fun n => logWeight n y*tripleCoeff n by funext n; simp [tripleLog,mul_comm]]; exact k⟩
  rcases lt_or_eq_of_le (abs_le.mp i).2 with q|q
  · by_cases p : 0 ≤ x
    · exact H x ⟨p,q.le⟩
    have c := example_7_3_32_logs.1 x ⟨(abs_le.mp i).1,q⟩
    have d := example_7_3_32_logs.1 (x^3)
      ⟨by nlinarith [pow_le_one₀ (abs_nonneg _) i (n := 3),abs_pow x 3,neg_le_abs (x^3)],
        by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (le_of_not_ge p)]⟩
    have L := (c.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 3*n by omega) tendsto_id)).sub d
    have t : Lim (tripleLog x) 0 := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) _ (show Lim (fun n => 2*harm n) 0 by simpa using p133_l119.1.const_mul 2)
      intro n; rw [Real.norm_eq_abs,tripleLog,abs_mul,logWeight,abs_mul,abs_pow,
        abs_of_nonneg (by unfold harm; positivity : 0 ≤ harm n)]
      exact mul_le_mul (by unfold tripleCoeff; split <;> norm_num)
        (mul_le_of_le_one_left (by unfold harm; positivity) (pow_le_one₀ (abs_nonneg _) i))
        (by unfold harm; positivity) (by norm_num)
    let m := fun n : ℕ => 3*(n/3)
    have J : Tendsto (fun n : ℕ => n/3) atTop atTop :=
      tendsto_atTop.2 fun b => eventually_atTop.2 ⟨3*b,fun n k => by omega⟩
    have M : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => show n/3 ≤ m n by unfold m; omega) J
    have U := L.comp J
    simp only [Function.comp_apply,← triplePrefix] at U
    refine ⟨negLog x-negLog (x^3),?_⟩
    have F := (U.add ((t.comp M).abs)).add ((t.comp ((tendsto_add_atTop_nat 1).comp M)).abs)
    have G := (U.sub ((t.comp M).abs)).sub ((t.comp ((tendsto_add_atTop_nat 1).comp M)).abs)
    simp only [abs_zero,add_zero,sub_zero] at F G
    have V (n : ℕ) : |pref (tripleLog x) n-pref (tripleLog x) (m n)| ≤
        |tripleLog x (m n)|+|tripleLog x (m n+1)| := by
      have W : n = m n ∨ n = m n+1 ∨ n = m n+2 := by unfold m; omega
      rcases W with h|h|h
      · nth_rw 1 [h]; simp; positivity
      · nth_rw 1 [h]; rw [step,add_sub_cancel_left]; exact le_add_of_nonneg_right (abs_nonneg _)
      nth_rw 1 [h]; rw [step,step,add_assoc,add_sub_cancel_left]; exact abs_add_le _ _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le G F
      (fun n => by change pref _ (m n)-_-_ ≤ _; simp only [Function.comp_apply]; linarith [(abs_le.mp (V n)).1])
      (fun n => by change _ ≤ pref _ (m n)+_+_; simp only [Function.comp_apply]; linarith [(abs_le.mp (V n)).2])
  exact H x ⟨by linarith,q.le⟩

theorem exercise_7_4_4_c (x : ℝ) :
    (Conv (tripleLog x) ↔ |x| ≤ 1) ∧
    (|x| ≤ 1 → SumTo (tripleLog x) (log (1+x+x^2))) := by
  have V (y : ℝ) (p : |y| ≤ 1) (q : y < 1) : SumTo (tripleLog y) (log (1+y+y^2)) := by
    obtain ⟨z,k⟩ := tripleConv p
    have t := tendsto_atTop_mono (fun n : ℕ => show n ≤ 3*n by omega) tendsto_id
    have h := example_7_3_32_logs.1 y ⟨(abs_le.mp p).1,q⟩
    have l := example_7_3_32_logs.1 (y^3) ⟨by nlinarith [neg_le_abs (y^3),abs_pow y 3,pow_le_one₀ (abs_nonneg _) p (n := 3)],by
        nlinarith [mul_pos (sub_pos.mpr q) (show 0 < 1+y+y^2 by nlinarith [sq_nonneg (y+1/2)])]⟩
    have W := tendsto_nhds_unique (k.comp t) (((h.comp t).sub l).congr fun n => (triplePrefix _ n).symm)
    rw [negLog,negLog,show 1-y^3 = (1-y)*(1+y+y^2) by ring,
      log_mul (by linarith) (by nlinarith [sq_nonneg (y+1/2)])] at W
    rwa [show log (1+y+y^2) = z by linarith]
  refine ⟨⟨fun k => le_of_not_gt fun i => beyondOne (p := 1) i ?_,tripleConv⟩,fun i => ?_⟩
  · have t := (proposition_3_3_13 k).1
    have z := abs_pos.mp (zero_lt_one.trans i)
    have r : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ i
    have w := t.mul ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 r))
    rw [zero_mul] at w
    have U : Lim tripleCoeff 0 := w.congr fun n => by
      unfold tripleLog logWeight harm; simp [inv_pow]; field_simp
    exact (growTerm (Eventually.of_forall fun n => by unfold tripleCoeff; split <;> norm_num) U).elim
  rcases (abs_le.mp i).2.lt_or_eq with q|rfl
  · exact V x i q
  obtain ⟨z,h⟩ := tripleConv i
  obtain ⟨F,k,l⟩ := p267_l27 h
  have H : Tendsto (fun y : ℝ => log (1+y+y^2)) (𝓝[<] 1) (𝓝 (z*1)) := by
    apply (l.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with y j
    apply tendsto_nhds_unique ((k y j).mul_const y)
    have A := V y (by rw [abs_of_nonneg j.1]; exact j.2.le) j.2
    apply A.congr; intro n; unfold pref; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n _; simp [tripleLog,terms,term,logWeight,pow_succ]; ring
  have C : ContinuousAt (fun y : ℝ => log (1+y+y^2)) 1 := by fun_prop (disch := norm_num)
  have e := tendsto_nhds_unique H (C.continuousWithinAt (s := Iio 1))
  change z*1 = log (1+1+(1:ℝ)^2) at e
  rwa [← e,mul_one]

theorem exercise_7_4_4_d (x : ℝ) :
    let s := fun n => (3:ℝ)^(n+1)-2^(n+1)
    (Conv (terms s x) ↔ |x| < 1/3) ∧
    (|x| < 1/3 → SumTo (terms s x) (1/(1-5*x+6*x^2))) := by
  intro s
  have A (i : |x| < 1/3) : SumTo (terms s x) (1/(1-5*x+6*x^2)) := by
    have a : |3*x| < 1 := by rw [abs_mul]; norm_num; linarith
    have b : |2*x| < 1 := by rw [abs_mul]; norm_num; linarith
    convert proposition_3_3_3 (corollary_3_3_9 3 a) (corollary_3_3_9 2 b) 1 (-1) using 1
    · ext n; simp [terms,term,s,mul_pow,pow_succ]; ring
    rw [show 1-5*x+6*x^2 = (1-3*x)*(1-2*x) by ring]
    have d : 1-3*x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp a).2.ne'
    have e : 1-2*x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp b).2.ne'
    change 1/((1-3*x)*(1-2*x)) = 1*(3/(1-3*x))+(-1)*(2/(1-2*x))
    rw [div_eq_iff (mul_ne_zero d e)]
    calc
      _ = 3*(1-2*x)-2*(1-3*x) := by ring
      _ = _ := by field_simp [d,e] <;> ring
  refine ⟨⟨fun k => lt_of_not_ge fun i => ?_,fun i => ⟨_,A i⟩⟩,A⟩
  apply growTerm _ (proposition_3_3_13 k).1
  apply Eventually.of_forall; intro n
  have P : (2:ℝ)^(n+1) ≤ 2*3^n := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
  rw [terms,term,abs_mul,abs_pow]
  calc
    _ ≤ (3*|x|)^n := one_le_pow₀ (by linarith)
    _ ≤ _ := by rw [mul_pow]; gcongr; apply le_trans _ (le_abs_self _); unfold s; rw [pow_succ]; linarith

def facCoeffs (a : ℝ) (n : ℕ) := exp a/(n.factorial:ℝ)
lemma expRep (a : ℝ) : Rep (facCoeffs a) (fun y => exp (a+y)) (Ioo (-1) 1) := by
  intro y _; unfold definition_7_3_5
  convert (exercise_7_4_5_hint y).1.scale (exp a) using 1
  · ext; unfold terms term facCoeffs; ring
  exact exp_add _ _

lemma quotientRep (a r : ℝ) (p : |r| = 1) (x : ℝ) :
    let s := cauchyProduct (facCoeffs a) (fun k => r^k)
    (Conv (terms s x) ↔ |x| < 1) ∧
    (|x| < 1 → SumTo (terms s x) (exp (a+x)/(1-r*x))) := by
  intro s
  have G : Rep (fun k => r^k) (fun y => 1/(1-r*y)) (Ioo (-1) 1) := by
    intro y i
    change SumTo (fun n : ℕ => r^n*y^n) _
    simpa [terms,term,mul_pow] using corollary_3_3_9 1
      (show |r*y| < 1 by rw [abs_mul,p,one_mul]; exact abs_lt.mpr i)
  have A (i : |x| < 1) : SumTo (terms s x) (exp (a+x)/(1-r*x)) := by
    simpa [definition_7_3_5,s,div_eq_mul_inv] using (theorem_7_3_30_1 (expRep a) G).2.2 x (by simpa using abs_lt.mp i)
  have Z : ¬Lim s 0 := by
    intro h
    have V : Lim (fun n => s n*r^n) 0 := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [Real.norm_eq_abs,abs_mul,abs_pow,p] using h.abs
    have W := (tendsto_add_atTop_iff_nat 1).mpr ((exercise_7_4_5_hint r).1.scale (exp a))
    have U : Lim (fun n => s n*r^n) (exp a*exp r) := by
      apply W.congr; intro n
      unfold pref s cauchyProduct; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j i
      have J := Nat.le_of_lt_succ (Finset.mem_range.mp i)
      have L : r^(n-j)*r^n = r^j := by
        rw [← pow_add,show n-j+n = 2*(n-j)+j by omega,pow_add,pow_mul,← sq_abs r,p]; simp
      unfold facCoeffs; rw [mul_assoc,L]; ring
    exact (mul_pos (exp_pos a) (exp_pos r)).ne' (tendsto_nhds_unique U V)
  exact ⟨⟨fun k => lt_of_not_ge fun q => unitFailure Z q k,fun i => ⟨_,A i⟩⟩,A⟩

theorem exercise_7_4_4_e (x : ℝ) :
    let s := cauchyProduct (facCoeffs 0) (fun _ => 1)
    (Conv (terms s x) ↔ |x| < 1) ∧ (|x| < 1 → SumTo (terms s x) (exp x/(1-x))) := by
  simpa using quotientRep 0 1 abs_one x
theorem exercise_7_4_4_g (x : ℝ) :
    let s := cauchyProduct (facCoeffs 1) (fun k => (-1)^k)
    (Conv (terms s (x-1)) ↔ x ∈ Ioo 0 2) ∧ (x ∈ Ioo 0 2 → SumTo (terms s (x-1)) (exp x/x)) := by
  have E : |x-1| < 1 ↔ x ∈ Ioo 0 2 := by rw [abs_lt,mem_Ioo]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simpa [E,show 1+(x-1) = x by ring] using quotientRep 1 (-1) (by norm_num) (x-1)

abbrev LogOnePlusTaylor := @exercise_7_4_4_a
abbrev OddTaylorLog := @exercise_7_4_4_b
abbrev CyclotomicLog := @exercise_7_4_4_c
abbrev PartialFractionTaylor := @exercise_7_4_4_d
abbrev ExponentialPoleTaylor := @exercise_7_4_4_e
abbrev TranslatedQuotientTaylor := @exercise_7_4_4_g

end
end Bridger.RealAnalysisConstructive.Chapter07
