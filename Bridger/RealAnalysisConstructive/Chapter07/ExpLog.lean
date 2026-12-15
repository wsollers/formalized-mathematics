import Bridger.RealAnalysisConstructive.Chapter07.Interchange
import Bridger.RealAnalysisConstructive.Chapter07.SeriesExamples
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03 Chapter04 Chapter05 Chapter06
variable {u v : FS} {f g : ℝ → ℝ} {a b x : ℝ} {S : Set ℝ}

lemma identify (h : US u S) (t : ∀ x ∈ S, SumTo (fun n => u n x) (f x)) :
    U (sums u) f S := by
  obtain ⟨g,k⟩ := h
  intro e p
  obtain ⟨N,l⟩ := k e p
  exact ⟨N,fun n j x i => by rw [← tendsto_nhds_unique (point k x i) (t x i)]; exact l n j x i⟩

def negLog (x : ℝ) := -log (1-x)

theorem exercise_7_2_3_a (p : -1 < a) (q : b < 1) :
    U (sums logWeight) negLog (Icc a b) := by
  by_cases o : a ≤ b
  · have l : max |a| |b| < 1 := max_lt (abs_lt.mpr ⟨p,o.trans_lt q⟩) (abs_lt.mpr ⟨p.trans_le o,q⟩)
    apply identify
    · refine ⟨_,major (summable_geometric_of_lt_one (le_max_of_le_left (abs_nonneg _)) l) ?_⟩
      intro n x i
      rw [logWeight,abs_mul,abs_pow,abs_of_pos (by unfold harm; positivity : 0 < harm n)]
      exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by simp))).trans
        ((pow_le_pow_of_le_one (abs_nonneg _) ((unitBound i).trans l.le) (Nat.le_succ n)).trans
          (pow_le_pow_left₀ (abs_nonneg _) (unitBound i) n))
    intro x i
    simpa [logWeight,harm,div_eq_mul_inv,negLog] using
      ofSum (Real.hasSum_pow_div_log_of_abs_lt_one ((unitBound i).trans_lt l))
  exact fun _ _ => ⟨0,fun _ _ _ i => (o (i.1.trans i.2)).elim⟩

theorem exercise_7_2_3_b_hint : US logWeight (Icc (-1) 0) := by
  obtain ⟨f,k⟩ := exercise_7_1_14
  refine ⟨fun x => -f (-x),fun e p => ?_⟩
  obtain ⟨N,l⟩ := k e p
  refine ⟨N,fun n j x i => ?_⟩
  have E : sums logWeight n x = -sums (fun n x => logWeight n x*(-1)^n) n (-x) := by
    unfold sums pref; rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    dsimp only
    rw [logWeight,logWeight,neg_pow,show (-1:ℝ)^(k+1) = -(-1:ℝ)^k by rw [pow_succ]; ring]
    have t : (-1:ℝ)^k*(-1)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination -x^(k+1)*harm k*t
  rw [E,neg_sub_neg,abs_sub_comm]
  exact l n j _ ⟨by linarith [i.2],by linarith [i.1]⟩

abbrev exercise_7_2_3_c := exercise_3_3_10_a

theorem exercise_7_2_3_d : PW (sums logWeight) negLog (Ico (-1) 1) ∧
    ¬U (sums logWeight) negLog (Ico (-1) 1) := by
  constructor
  · intro x i
    rcases i.1.eq_or_lt with rfl|p
    · have E : (fun n => logWeight n (-1)) = fun n => -definition_3_3_35 n := by
        ext n; simp [logWeight,pow_succ,definition_3_3_35,signed] <;> ring
      change SumTo (fun n => logWeight n (-1)) _
      rw [E]; change Tendsto (fun n => ∑ i ∈ Finset.range n, -definition_3_3_35 i) atTop _
      simpa [SumTo,pref,negLog,show (1:ℝ)- -1 = 2 by norm_num] using (exercise_7_2_3_c.neg : Tendsto (fun n => -pref definition_3_3_35 n) atTop (𝓝 (-log 2)))
    exact point (exercise_7_2_3_a p i.2) x (by simp)
  intro h
  have c (n) : UC (sums logWeight n) (Icc (-1) 1) := compactUC (by unfold sums pref logWeight; fun_prop)
  obtain ⟨F,k,l,_⟩ := theorem_4_2_11 (theorem_7_1_13 h (fun n => restrictUC (c n) Ico_subset_Icc_self))
    (example_4_2_10_right (by norm_num))
  have t := (ucCont k 1 (right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))).tendsto
  have r : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
    t.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT (by norm_num : (-1:ℝ)<1))
      Ico_subset_Icc_self))
  have w : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_id (x := 𝓝 (1:ℝ))).const_sub (1:ℝ)) (s := Iio 1)),(eventually_mem_nhdsWithin (a := (1:ℝ)) (s := Iio 1)).mono fun _ i => mem_Ioi.mpr (sub_pos.mpr i)⟩
  exact not_tendsto_atTop_of_tendsto_nhds r
    ((show Tendsto negLog (𝓝[<] (1:ℝ)) atTop from tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp w)).congr' ((show ∀ᶠ y in 𝓝[<] (1:ℝ), y ∈ Ico (-1:ℝ) 1 from Ico_mem_nhdsLT (by norm_num)).mono fun _ i => (l i).symm))

theorem exercise_7_2_3_b (p : -1 ≤ a) (q : b < 1) :
    U (sums logWeight) negLog (Icc a b) := by
  have h : U (sums logWeight) negLog (Icc (-1) 0) :=
    identify exercise_7_2_3_b_hint (fun x i => exercise_7_2_3_d.1 _ ⟨i.1,by linarith [i.2]⟩)
  intro e t
  obtain ⟨N,k⟩ := h e t
  obtain ⟨M,r⟩ := exercise_7_2_3_a (by norm_num : (-1:ℝ)<0) q e t
  refine ⟨max N M,fun n j x i => ?_⟩
  rcases le_total x 0 with z|z
  · exact k n (by omega) x ⟨p.trans i.1,z⟩
  exact r n (by omega) x ⟨z,i.2⟩

theorem exercise_7_2_4 (p : -1 < a) (q : b ≤ 1) :
    (b < 1 → U (fun n x => ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k*x^k)
      (fun x => 1/(1+x)) (Icc a b)) ∧
    U (fun n x => -sums logWeight n (-x)) (fun x => log (1+x)) (Icc a b) ∧
    ¬U (fun n x => -sums logWeight n (-x)) (fun x => log (1+x)) (Ioc (-1) 1) := by
  refine ⟨fun t e l => ?_,fun e l => ?_,fun h => exercise_7_2_3_d.2 ?_⟩
  · obtain ⟨N,k⟩ := example_7_1_7 (a := -b) (b := -a) (by linarith) (by linarith) e l
    exact ⟨N,fun n i x j => by
      simp_rw [← mul_pow,neg_one_mul]; simpa only [geo,pole,sub_neg_eq_add] using k n i (-x) ⟨by linarith [j.2],by linarith [j.1]⟩⟩
  · obtain ⟨N,k⟩ := exercise_7_2_3_b (a := -b) (b := -a) (by linarith) (by linarith) e l
    exact ⟨N,fun n i x j => by
      rw [show -sums logWeight n (-x) - log (1+x) = -(sums logWeight n (-x) + log (1+x)) by ring,abs_neg]; simpa only [negLog,sub_neg_eq_add] using k n i (-x) ⟨by linarith [j.2],by linarith [j.1]⟩⟩
  intro e l
  obtain ⟨N,k⟩ := h e l
  exact ⟨N,fun n i x j => by
    simpa only [negLog,neg_neg,sub_eq_add_neg,← neg_add,abs_neg] using k n i (-x) ⟨by linarith [j.2],by linarith [j.1]⟩⟩

lemma prefixUD (d : ∀ n, UD (u n) (v n) S) (m : ℕ) : UD (sums u m) (sums v m) S := by
  induction m with
  | zero => change UD (fun _ => 0) (fun _ => 0) S; exact fun e p => ⟨1,one_pos,by simp [dq,definition_6_1_1,p.le]⟩
  | succ m ih => change UD (fun x => pref (fun i => u i x) (m+1)) (fun x => pref (fun i => v i x) (m+1)) S; simpa [sums,Chapter03.step] using theorem_6_2_3_sum ih (d m)

def exercise_7_2_5 (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1), x^k/(k.factorial:ℝ)
abbrev Epoly := exercise_7_2_5
def Es (x : ℝ) := ∑' k : ℕ, x^k/(k.factorial:ℝ)

theorem exercise_7_2_5_a (w : S ⊆ Icc a b) : U Epoly Es S := by
  apply (shifted (fun n x => ∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ)) Es S 1).mpr
  apply major (Real.summable_pow_div_factorial (max |a| |b|))
  intro n x i
  rw [abs_div,abs_pow,abs_of_pos (by positivity : 0 < (n.factorial:ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (unitBound (w i)) n) (by positivity)

theorem exercise_7_2_5_b (n : ℕ) (a b : ℝ) : UD (Epoly (n+1)) (Epoly n) (Icc a b) := by
  apply smoothD ordConnected_Icc _ (compactUC (by unfold Epoly exercise_7_2_5; fun_prop))
  intro x _
  unfold Epoly exercise_7_2_5
  have d (i : ℕ) : HasDerivAt (fun x : ℝ => x^(i+1)/((i+1).factorial:ℝ))
      (x^i/(i.factorial:ℝ)) x := by
    apply (((hasDerivAt_id' x).pow (i+1)).div_const ((i+1).factorial:ℝ)).congr_deriv
    rw [Nat.factorial_succ]; push_cast; simp; field_simp
  simpa [Finset.sum_range_succ'] using
    (HasDerivAt.sum (u := Finset.range (n+1)) (fun i _ => d i)).add_const 1

theorem exercise_7_2_5_c (w : S ⊆ Icc a b) : UD Es Es S :=
  restrictD (corollary_7_2_6 ordConnected_Icc Subset.rfl (fun n => exercise_7_2_5_b n a b)
    ((shifted _ _ _ 1).mpr (exercise_7_2_5_a Subset.rfl)) (exercise_7_2_5_a Subset.rfl)) w

theorem exercise_7_2_5_d_hint (x : ℝ) : HasDerivAt (fun y => Es y/exp y) 0 x := by
  have k := (withinD (exercise_7_2_5_c (Subset.rfl : Icc (x-1) (x+1) ⊆ _))
    (show x ∈ Icc (x-1) (x+1) by constructor <;> linarith)).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
  change HasDerivAt (Es / Real.exp) _ _
  simpa using k.div (Real.hasDerivAt_exp x) (exp_pos _).ne'

theorem exercise_7_2_5_d (x : ℝ) : Es x = exp x := by
  have z : Es 0 = 1 := by rw [Es,tsum_eq_single 0 (fun n h => by simp [zero_pow h])]; norm_num
  have k := smoothD ordConnected_univ (fun y _ => exercise_7_2_5_d_hint y) (constantUC 0 _)
  have h := corollary_6_3_3 ordConnected_univ k (fun _ _ => rfl) (x := x) trivial (y := 0) trivial
  exact (div_eq_one_iff_eq (exp_pos x).ne').mp (by simpa [z] using h)

def exercise_7_2_8 (x : ℝ) := ∑' n, ps x n
def zetaD (n : ℕ) (x : ℝ) := -log (n+1:ℝ)*ps x n

theorem exercise_7_2_8_a (x : ℝ) : Conv (ps x) ↔ 1 < x := (proposition_3_3_18 x).1

lemma psSummable (p : 1 < a) : Summable (ps a) :=
  (positiveSum (fun n => by unfold ps; positivity)).mp ((exercise_7_2_8_a _).mpr p)

theorem exercise_7_2_8_b (p : 1 < a) (b : ℝ) :
    U (sums (fun n x => ps x n)) exercise_7_2_8 (Icc a b) := by
  apply major (psSummable p)
  intro n x i
  unfold ps; rw [abs_of_pos (by positivity : 0 < 1/(n+1:ℝ)^x)]
  exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le (by simp) i.1)

theorem exercise_7_2_8_c (p : 1 < a) (b : ℝ) :
    UD exercise_7_2_8 (fun x => ∑' n, zetaD n x) (Icc a b) := by
  let d := (a-1)/2
  have q : 0 < d := by unfold d; linarith
  refine corollary_7_2_6 ordConnected_Icc Subset.rfl ?_ (exercise_7_2_8_b p b) (v := sums zetaD) ?_
  · intro m
    apply prefixUD; intro n
    apply smoothD ordConnected_Icc _ (compactUC (by unfold zetaD ps; fun_prop (disch := first | positivity | intro; positivity | intros; positivity)))
    intro x _
    apply ((hasDerivAt_const x (1:ℝ)).div
      (hasStrictDerivAt_const_rpow (by positivity : 0 < (n+1:ℝ)) x).hasDerivAt
      (by positivity)).congr_deriv
    unfold zetaD ps; field_simp; ring
  apply major ((psSummable (show 1 < a-d by unfold d; linarith)).mul_left (1/d))
  intro n x i
  let y := (n:ℝ)+1
  have r : 0 < y := by unfold y; positivity
  change |-log y*(1/y^x)| ≤ 1/d*(1/y^(a-d))
  rw [abs_mul,abs_neg,abs_of_nonneg (log_nonneg (by unfold y; simp)),
    abs_of_pos (by positivity : 0 < 1/y^x)]
  calc
    _ ≤ y^d/d*(1/y^a) := mul_le_mul (log_le_rpow_div r.le q)
      (one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le (by unfold y; simp) i.1))
      (by positivity) (by positivity)
    _ = _ := by rw [rpow_sub r]; field_simp

theorem p255_l22 (p : 1 < x) :
    HasDerivAt exercise_7_2_8 (∑' n, zetaD n x) x :=
  (withinD (exercise_7_2_8_c (by linarith : 1 < (1+x)/2) (x+1))
    (show x ∈ Icc ((1+x)/2) (x+1) by constructor <;> linarith)).hasDerivAt
    (Icc_mem_nhds (by linarith) (by linarith))

abbrev p255_l23 := riemannZeta

abbrev IntegratedGeometric := @exercise_7_2_3_a
abbrev LeftAlternation := @exercise_7_2_3_b_hint
abbrev AlternatingTwo := @exercise_7_2_3_c
abbrev LogHalfOpen := @exercise_7_2_3_d
abbrev ClosedLogIntervals := @exercise_7_2_3_b
abbrev ReflectedGeometric := @exercise_7_2_4
abbrev FactorialPolynomials := @exercise_7_2_5
abbrev ExponentialCompact := @exercise_7_2_5_a
abbrev ExponentialLowering := @exercise_7_2_5_b
abbrev ExponentialFixedPoint := @exercise_7_2_5_c
abbrev ConstantQuotientHint := @exercise_7_2_5_d_hint
abbrev IdentifyExponential := @exercise_7_2_5_d
abbrev RealZetaSeries := @exercise_7_2_8
abbrev ZetaDomain := @exercise_7_2_8_a
abbrev ZetaCompact := @exercise_7_2_8_b
abbrev ZetaDerivative := @exercise_7_2_8_c
abbrev ZetaInterior := @p255_l22
abbrev ComplexZetaComparison := @p255_l23

end
end Bridger.RealAnalysisConstructive.Chapter07
