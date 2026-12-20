import Trench.IntroductionToRealAnalysis.Chapter04.Comparisons
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Polynomial Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology Polynomial
variable {P Q : ℝ[X]} {u v : ℕ → ℝ} {x r : ℝ}

def weight (P Q : ℝ[X]) (n : ℕ) := P.eval (n:ℝ) / Q.eval (n:ℝ)

lemma normalizedEval (p : P ≠ 0) :
    Lim (fun n => P.eval (n:ℝ)/(n:ℝ)^P.natDegree) P.leadingCoeff := by
  have h := leadingCoeff_ne_zero.mpr p
  have t := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_ne_zero h (pow_ne_zero _ hx.ne'))).mp P.isEquivalent_atTop_lead
  have w := (t.mul_const P.leadingCoeff).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [one_mul] at w
  refine w.congr' (Eventually.of_forall fun n => ?_)
  change P.eval (n:ℝ)/(P.leadingCoeff*(n:ℝ)^P.natDegree)*P.leadingCoeff = _
  rw [mul_comm P.leadingCoeff,div_mul_eq_div_div,div_mul_cancel₀ _ h]

lemma eventualEval (p : P ≠ 0) : ∀ᶠ n : ℕ in atTop, P.eval (n:ℝ) ≠ 0 := by
  filter_upwards [(normalizedEval p).eventually
    (isOpen_ne.mem_nhds (leadingCoeff_ne_zero.mpr p))] with n hn
  exact fun z => hn (by simp [z])

lemma evalStep (p : P ≠ 0) : Lim (fun n => P.eval (↑(n+1:ℕ))/P.eval (n:ℝ)) 1 := by
  have h := normalizedEval p
  have t := ((h.comp (tendsto_add_atTop_nat 1)).div h (leadingCoeff_ne_zero.mpr p)).mul
    ((invN.const_add 1).pow P.natDegree)
  rw [div_self (leadingCoeff_ne_zero.mpr p),add_zero,one_pow,mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0,eventualEval p] with n hn en
  simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,Nat.cast_add,Nat.cast_one]
  rw [show 1+1/(n:ℝ) = (n+1)/n by field_simp,div_pow]
  field_simp

lemma weightRadius (p : P ≠ 0) (q : Q ≠ 0) : Radius (Power (weight P Q)) 1 := by
  have h : ∀ᶠ n in atTop, weight P Q n ≠ 0 :=
    ((eventualEval p).and (eventualEval q)).mono fun _ a => div_ne_zero a.1 a.2
  have t : Lim (ratio (weight P Q)) 1 := by
    have k := ((evalStep p).div (evalStep q) one_ne_zero).abs
    norm_num at k
    refine k.congr' (Eventually.of_forall fun n => ?_)
    rw [ratio,← abs_div,weight,weight,div_div_div_comm]
    push_cast; rfl
  simpa using (theorem_4_5_3 h).2.2 1 one_pos t

lemma insideMult (t : seriesConv (Power u r)) (g : Radius (Power v) 1)
    (e : |x| < |r|) : absolute (Power (u*v) x) := by
  have p : r ≠ 0 := abs_pos.mp ((abs_nonneg x).trans_lt e)
  have b := proposition_2_1_7 ⟨_,proposition_2_5_9 t⟩
  have a := g.2.1 (x/r) (by rw [abs_div,div_lt_iff₀ (abs_pos.mpr p),one_mul]; exact e)
  convert boundedProduct b a using 1
  ext n
  simp only [Power,p106_l65,Pi.mul_apply,div_pow]
  field_simp

lemma weightTransport (p : P ≠ 0) (q : Q ≠ 0)
    (t : seriesConv (Power (u*weight P Q) r)) (e : |x| < |r|) : absolute (Power u x) := by
  have h := insideMult t (weightRadius q p) e
  apply absoluteBridge.mpr
  refine (absoluteBridge.mp h).congr_atTop ?_
  filter_upwards [eventualEval p,eventualEval q] with n a b
  simp only [Power,p106_l65,Pi.mul_apply,weight]
  field_simp

-- @286:31-33 NonzeroRationalWeightsPreserveAllRadii
theorem exercise_4_5_4_corrected (p : P ≠ 0) (q : Q ≠ 0) (u : ℕ → ℝ) :
    (∀ R, Radius (Power u) R ↔ Radius (Power (u*weight P Q)) R) ∧
    (entire (Power u) ↔ entire (Power (u*weight P Q))) := by
  have f {x r : ℝ} (t : seriesConv (Power u r)) (e : |x| < |r|) :=
    insideMult t (weightRadius p q) e
  have g {x r : ℝ} (t : seriesConv (Power (u*weight P Q) r)) (e : |x| < |r|) :=
    weightTransport p q t e
  have between {a b : ℝ} (h : |a| < b) : ∃ r : ℝ, |a| < |r| ∧ |r| < b := by
    obtain ⟨r,i,j⟩ := exists_between h
    exact ⟨r,by rw [abs_of_pos ((abs_nonneg _).trans_lt i)]; exact ⟨i,j⟩⟩
  have outer {a b : ℝ} (h : 0 ≤ a) (k : a < |b|) : ∃ r : ℝ, a < |r| ∧ |r| < |b| := by
    obtain ⟨r,i,j⟩ := exists_between k
    exact ⟨r,by rw [abs_of_pos (h.trans_lt i)]; exact ⟨i,j⟩⟩
  constructor
  · intro R
    constructor <;> intro h <;> refine ⟨h.1,fun x e => ?_,fun x e t => ?_⟩
    · obtain ⟨r,k,j⟩ := between e; exact f (theorem_4_3_19 (h.2.1 r j)) k
    · obtain ⟨r,k,j⟩ := outer h.1 e; exact h.2.2 r k (theorem_4_3_19 (g t j))
    · obtain ⟨r,k,j⟩ := between e; exact g (theorem_4_3_19 (h.2.1 r j)) k
    · obtain ⟨r,k,j⟩ := outer h.1 e; exact h.2.2 r k (theorem_4_3_19 (f t j))
  constructor <;> intro h x
  · exact f (theorem_4_3_19 (h (|x|+1))) (by rw [abs_of_pos (by positivity : 0 < |x|+1)]; linarith)
  · exact g (theorem_4_3_19 (h (|x|+1))) (by rw [abs_of_pos (by positivity : 0 < |x|+1)]; linarith)

lemma weightSquares (q : Q ≠ 0) (d : P.natDegree+2 ≤ Q.natDegree) :
    absolute (weight P Q) := by
  by_cases p : P = 0
  · subst P; exact absoluteBridge.mpr (by unfold weight; simp)
  obtain ⟨C,h⟩ := proposition_2_1_7 ⟨_,(normalizedEval p).div (normalizedEval q)
    (leadingCoeff_ne_zero.mpr q)⟩
  apply squareMajor C
  filter_upwards [eventually_ge_atTop 1,eventualEval q] with n hn e
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have j : 0 < (n:ℝ) := one_pos.trans_le k
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h n)
  simp only [Pi.div_apply]
  rw [weight,div_div_div_comm,div_eq_mul_inv _ ((n:ℝ)^P.natDegree/(n:ℝ)^Q.natDegree),
    inv_div,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_pos (by positivity),le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ k (by omega)

lemma unitWeight (h : |r| = 1) : absolute (Power u r) ↔ absolute u := by
  simp [absolute,Power,p106_l65,abs_mul,abs_pow,h]

lemma weightObstruction (p : P ≠ 0) (q : Q ≠ 0) (h : |r| = 1)
    (k : seriesConv (Power (weight P Q) r)) : P.natDegree < Q.natDegree := by
  by_contra! d
  have v := (proposition_2_5_9 k).abs
  simp only [Power,p106_l65,abs_mul,abs_pow,h,one_pow,mul_one,abs_zero] at v
  have t := ((normalizedEval p).div (normalizedEval q) (leadingCoeff_ne_zero.mpr q)).abs
  have e : Lim (fun n => |P.eval (n:ℝ)/(n:ℝ)^P.natDegree /
      (Q.eval (n:ℝ)/(n:ℝ)^Q.natDegree)|) 0 := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have z : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [div_div_div_comm,div_eq_mul_inv _ ((n:ℝ)^P.natDegree/(n:ℝ)^Q.natDegree),
      inv_div,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)^Q.natDegree/(n:ℝ)^P.natDegree)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ z d))
  exact (abs_pos.mpr (div_ne_zero (leadingCoeff_ne_zero.mpr p)
    (leadingCoeff_ne_zero.mpr q))).ne' (tendsto_nhds_unique t e)

lemma simpleWeight (p : P ≠ 0) (q : Q ≠ 0) (d : Q.natDegree = P.natDegree+1) :
    absolute (fun n => weight P Q n-(P.leadingCoeff/Q.leadingCoeff)*(1/n)) := by
  let c := P.leadingCoeff/Q.leadingCoeff
  have k : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr p) (leadingCoeff_ne_zero.mpr q)
  let D := X*P-C c*Q
  have t : absolute (weight D (X*Q)) := by
    by_cases z : D = 0
    · simp only [z]; exact absoluteBridge.mpr (by unfold weight; simp)
    have v := mul_ne_zero (X_ne_zero (R := ℝ)) p
    have w := mul_ne_zero (C_ne_zero.mpr k) q
    have e : (X*P).natDegree = Q.natDegree := by rw [natDegree_mul X_ne_zero p,natDegree_X,d,add_comm]
    have j : D.natDegree < (X*P).natDegree := by
      apply natDegree_lt_natDegree z
      refine degree_sub_lt ?_ v ?_
      · rw [degree_eq_natDegree v,degree_eq_natDegree w,e,natDegree_C_mul k]
      · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_X,leadingCoeff_C,one_mul]
        exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr q)).symm
    apply weightSquares (mul_ne_zero X_ne_zero q)
    rw [natDegree_mul X_ne_zero q,natDegree_X]; omega
  refine absoluteBridge.mpr ((absoluteBridge.mp t).congr_atTop ?_)
  filter_upwards [eventualEval q,eventually_gt_atTop 0] with n en hn
  simp only [weight,D,eval_sub,eval_mul,eval_X,eval_C,c]
  field_simp <;> ring

lemma signedHarmonic (h : |r| = 1) :
    seriesConv (fun n : ℕ => 1/(n:ℝ)*r^n) ↔ r = -1 := by
  rcases (abs_eq one_pos.le).mp h with z|z
  · subst r; simp only [one_pow,mul_one,iff_of_false harmonicFails (by norm_num : (1:ℝ) ≠ -1)]
  subst r
  simpa [one_div,div_eq_mul_inv,mul_comm] using
    (show seriesConv (fun n => (-1:ℝ)^n/n) from exercise_4_3_21_b.2.2.1)

lemma simpleUnit (p : P ≠ 0) (q : Q ≠ 0) (d : Q.natDegree = P.natDegree+1)
    (h : |r| = 1) : seriesConv (Power (weight P Q) r) ↔ r = -1 := by
  let c := P.leadingCoeff/Q.leadingCoeff
  have k : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr p) (leadingCoeff_ne_zero.mpr q)
  obtain ⟨s,t⟩ := theorem_4_3_19 ((unitWeight h).mpr (simpleWeight p q d))
  rw [← signedHarmonic h]
  constructor
  · rintro ⟨b,l⟩
    refine ⟨c⁻¹*(b+(-1)*s),?_⟩
    convert scaleOrdered c⁻¹ (addOrdered l (scaleOrdered (-1) t)) using 1
    ext n; simp only [Power,p106_l65,← show c = P.leadingCoeff/Q.leadingCoeff from rfl]
    field_simp <;> ring
  rintro ⟨b,l⟩
  refine ⟨s+c*b,?_⟩
  convert addOrdered t (scaleOrdered c l) using 1
  ext n; simp only [Power,p106_l65,c]; ring

-- @242:50-53 RationalGeometricClassification
theorem exercise_4_3_28_corrected (p : P ≠ 0) (q : Q ≠ 0) :
    Radius (Power (weight P Q)) 1 ∧ ∀ r : ℝ, |r| = 1 →
      (absolute (Power (weight P Q) r) ↔ P.natDegree+2 ≤ Q.natDegree) ∧
      (seriesConv (Power (weight P Q) r) ↔
        P.natDegree+2 ≤ Q.natDegree ∨ Q.natDegree = P.natDegree+1 ∧ r = -1) := by
  refine ⟨weightRadius p q,fun r h => ?_⟩
  have e (s : seriesConv (Power (weight P Q) r)) :
      P.natDegree+2 ≤ Q.natDegree ∨ Q.natDegree = P.natDegree+1 ∧ r = -1 := by
    have z := weightObstruction p q h s
    by_cases d : Q.natDegree = P.natDegree+1
    · exact .inr ⟨d,(simpleUnit p q d h).mp s⟩
    exact .inl (by omega)
  have f (d : P.natDegree+2 ≤ Q.natDegree) := (unitWeight h).mpr (weightSquares q d)
  refine ⟨⟨fun a => ?_,f⟩,⟨e,fun v => v.elim (fun d => theorem_4_3_19 (f d))
    (fun k => (simpleUnit p q k.1 h).mpr k.2)⟩⟩
  rcases e (theorem_4_3_19 a) with d|⟨d,_⟩
  · exact d
  have u := theorem_4_3_19 ((unitWeight (r := 1) (by norm_num)).mpr ((unitWeight h).mp a))
  exact (by norm_num : (1:ℝ) ≠ -1) ((simpleUnit p q d (by norm_num : |(1:ℝ)| = 1)).mp u)
    |>.elim

abbrev NonzeroRationalWeightsPreserveAllRadii := @exercise_4_5_4_corrected -- 286:31-33
abbrev RationalGeometricClassification := @exercise_4_3_28_corrected -- 242:50-53

end Trench.IntroductionToRealAnalysis.Chapter04
