import Bridger.RealAnalysisConstructive.Chapter07.Radii
import Bridger.RealAnalysisConstructive.Chapter03.Rearrangements

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Chapter03
variable {s t : SeqR} {f g : ℝ → ℝ} {R T x y z : ℝ}

theorem p263_l23 (s t : SeqR) (x : ℝ) :
    terms (cauchyProduct s t) x = cauchyProduct (terms s x) (terms t x) := by
  ext n
  unfold terms term cauchyProduct; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
  intro j i
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp i)
  rw [show s j*x^j*(t (n-j)*x^(n-j)) = s j*t (n-j)*(x^j*x^(n-j)) by ring,
    ← pow_add,Nat.add_sub_of_le h]

theorem p263_l41 (s t : SeqR) (n : ℕ) :
    pref (fun k => |cauchyProduct s t k|) n ≤ pref (fun k => |s k|) n*pref (fun k => |t k|) n := by
  unfold pref
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k+1), |s j| * |t (k-j)| := by
      apply Finset.sum_le_sum; intro k _; simpa [cauchyProduct,abs_mul] using
        Finset.abs_sum_le_sum_abs (fun j => s j*t (k-j)) (Finset.range (k+1))
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, if j ≤ k then |s j| * |t (k-j)| else 0 := by
      apply Finset.sum_congr rfl; intro k i; rw [← Finset.sum_filter]
      have hn := Finset.mem_range.mp i
      congr 1; ext j; simp; omega
    _ ≤ _ := by
      rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro j h
      rw [← Finset.sum_filter,show (Finset.range n).filter (fun k => j ≤ k) = Finset.Ico j n by
        ext; simp [and_comm],← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have a := Finset.sum_Ico_eq_sum_range (fun k => |t (k-j)|) j n
      simp only [Nat.add_sub_cancel_left] at a
      rw [a]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        (fun _ _ _ => abs_nonneg _)

lemma absoluteInside (h : Inside s R) (i : |x| < R) : Absolute (terms s x) := by
  obtain ⟨a,p,q⟩ := exists_between i
  exact (diskAt (h a (by rwa [abs_of_pos ((abs_nonneg _).trans_lt p)]))
    (p.trans_le (le_abs_self a))).2

theorem theorem_7_3_30_1 (h : Rep s f (Ioo (-R) R)) (k : Rep t g (Ioo (-T) T)) :
    let D := Ioo (-(min R T)) (min R T)
    Rep (s+t) (f+g) D ∧ Rep (s-t) (f-g) D ∧ Rep (cauchyProduct s t) (f*g) D := by
  intro D
  have A (x) (i : x ∈ D) := lt_min_iff.mp (abs_lt.mpr i)
  constructor
  · intro x i
    change Tendsto (fun n => ∑ j ∈ Finset.range n, (s j+t j)*x^j) atTop (𝓝 (f x+g x))
    simpa [definition_7_3_5,SumTo,Lim,pref,terms,term,add_mul,Finset.sum_add_distrib] using
      (h x (abs_lt.mp (A x i).1)).add (k x (abs_lt.mp (A x i).2))
  constructor
  · intro x i
    change Tendsto (fun n => ∑ j ∈ Finset.range n, (s j-t j)*x^j) atTop (𝓝 (f x-g x))
    simpa [definition_7_3_5,SumTo,Lim,pref,terms,term,sub_mul,Finset.sum_sub_distrib] using
      (h x (abs_lt.mp (A x i).1)).sub (k x (abs_lt.mp (A x i).2))
  intro x i
  obtain ⟨p,q⟩ := A x i
  rw [definition_7_3_5,p263_l23]
  exact (p153_l30 (absoluteInside (interior h) p) (absoluteInside (interior k) q)
    (h x (abs_lt.mp p)) (k x (abs_lt.mp q))).2

def inverseCoeffs (t : SeqR) (n : ℕ) : ℝ :=
  if n = 0 then (t 0)⁻¹ else
    -(t 0)⁻¹ * ∑ j ∈ (Finset.range n).attach,
      inverseCoeffs t j.val * t (n-j.val)
termination_by n
decreasing_by exact Finset.mem_range.mp j.property

lemma recurseInv (t : SeqR) {n : ℕ} (p : n ≠ 0) :
    inverseCoeffs t n = -(t 0)⁻¹ * ∑ j ∈ Finset.range n, inverseCoeffs t j * t (n-j) := by
  rw [inverseCoeffs,if_neg p,Finset.sum_attach _ (fun j => inverseCoeffs t j * t (n-j))]

@[simp] private lemma invZero (t : SeqR) : inverseCoeffs t 0 = (t 0)⁻¹ := by rw [inverseCoeffs]; simp

theorem p264_l03 (p : t 0 ≠ 0) (n : ℕ) :
    cauchyProduct (inverseCoeffs t) t n = if n = 0 then 1 else 0 := by
  by_cases z : n = 0
  · subst n; simp [cauchyProduct,p]
  rw [if_neg z,cauchyProduct,Finset.sum_range_succ,Nat.sub_self,recurseInv t z]
  field_simp; ring

-- The displayed repeated outer index gives no bound in terms of earlier coefficients.
theorem p264_l26_circular {M c : ℝ} (h : 0 < |c|) (m : |c| ≤ M) (v : ℝ)
    (n : ℕ) (p : 0 < n) : |v| ≤ M/|c| * ∑ _j ∈ Finset.range n, |v| := by
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ n by exact_mod_cast p))
    (le_mul_of_one_le_left (by positivity) ((one_le_div h).mpr m))

theorem p264_l35 :
    let t : SeqR := fun n => if n = 0 then 1/4 else if n = 1 then 1 else 0
    0 < t 0 ∧ Conv (terms t 1) ∧ (∀ k, |terms t 1 k| ≤ 1) ∧
      ¬ |inverseCoeffs t 1| ≤ 1/t 0*(max 1 (Real.sqrt 2))^2 := by
  intro t
  have s : Summable (terms t 1) := summable_of_ne_finset_zero (s := Finset.range 2)
    fun n i => by simp at i; simp [terms,term,t,show n ≠ 0 by omega,show n ≠ 1 by omega]
  refine ⟨by norm_num [t],⟨_,ofSum s.hasSum⟩,fun k => ?_,?_⟩
  · simp only [terms,term,t,one_pow,mul_one]; split_ifs <;> norm_num
  have w : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  rw [max_eq_right w,Real.sq_sqrt (by norm_num),recurseInv t one_ne_zero]
  norm_num [t]

theorem p264_l26_counterexample : ¬ |inverseCoeffs (fun _ => -1) 0| ≤ 1/(-1) := by
  norm_num

theorem p264_l26_corrected {M a : ℝ} (p : 0 < a) (b : 0 ≤ M)
    (k : ∀ j, |terms t a j| ≤ M) (n : ℕ) :
    pref (fun j => |terms (inverseCoeffs t) a j|) (n+1) ≤ |(t 0)⁻¹| * (1+|(t 0)⁻¹| * M)^n := by
  let v := inverseCoeffs t
  induction n with
  | zero => simp [pref,terms,term]
  | succ n ih =>
    let P := pref (fun j => |terms v a j|) (n+1)
    have w : |terms v a (n+1)| ≤ |(t 0)⁻¹| * (P*M) := by
      change |inverseCoeffs t (n+1)*a^(n+1)| ≤ _
      rw [recurseInv t (Nat.succ_ne_zero _),mul_assoc,abs_mul,abs_neg,Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold P pref; rw [Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans; apply Finset.sum_le_sum
      intro j i
      have u := Finset.mem_range.mp i
      rw [show inverseCoeffs t j*t (n+1-j)*a^(n+1) = terms v a j*terms t a (n+1-j) by
        unfold terms term v; rw [show a^(n+1) = a^j*a^(n+1-j) by rw [← pow_add, Nat.add_sub_of_le (by omega : j ≤ n+1)]]; ring,abs_mul]
      exact mul_le_mul_of_nonneg_left (k _) (abs_nonneg _)
    rw [step,pow_succ,← mul_assoc]
    exact (add_le_add (le_refl P) w).trans (by
      rw [show P+|(t 0)⁻¹| * (P*M) = P*(1+|(t 0)⁻¹| * M) by ring]
      exact mul_le_mul_of_nonneg_right ih (by positivity))

theorem theorem_7_3_30_2 (p : 0 < T) (h : Rep t g (Ioo (-T) T)) (q : t 0 ≠ 0) :
    ∃ r > 0, r < T ∧ Rep (inverseCoeffs t) (fun x => (g x)⁻¹) (Ioo (-r) r) ∧
      ∀ x ∈ Ioo (-r) r, g x ≠ 0 := by
  obtain ⟨a,j,l⟩ := exists_between p
  obtain ⟨M,k⟩ := (proposition_3_3_13 (interior h a (by rwa [abs_of_pos j]))).2
  have b := (abs_nonneg _).trans (k 0).le
  let B := 1+|(t 0)⁻¹| * M
  have c : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have e := zero_lt_one.trans_le c
  let r := a/B
  have u : r < T := (div_le_self j.le c).trans_lt l
  have w : Inside (inverseCoeffs t) r := by
    rw [show r = |r| by exact (abs_of_pos (div_pos j e)).symm]
    apply corollary_7_3_9 (B := |(t 0)⁻¹|)
    intro n
    have d := p264_l26_corrected j b (fun n => (k n).le) n
    rw [step] at d
    have H : |terms (inverseCoeffs t) a n| ≤ |(t 0)⁻¹| * B^n := le_trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) d
    rw [show terms (inverseCoeffs t) r n = terms (inverseCoeffs t) a n/B^n by
      simp [terms,term,r,div_pow,mul_div_assoc],abs_div,abs_of_pos (pow_pos e n)]
    exact (div_le_iff₀ (by positivity)).mpr H
  obtain ⟨f,A⟩ := makeRep w
  have G := (theorem_7_3_30_1 A h).2.2
  rw [min_eq_left u.le] at G
  have H (x) (i : x ∈ Ioo (-r) r) : f x*g x = 1 := by
    have Z : SumTo (terms (cauchyProduct (inverseCoeffs t) t) x) 1 := by
      simpa [terms,term,p264_l03 q] using ofSum (hasSum_single
        (f := terms (cauchyProduct (inverseCoeffs t) t) x) 0 (fun j z => by simp [terms,term,p264_l03 q,z]))
    exact tendsto_nhds_unique (G x i) Z
  exact ⟨r,div_pos j e,u,fun x i => by change definition_7_3_5 _ _ (g x)⁻¹; rw [← eq_inv_of_mul_eq_one_left (H x i)]; exact A x i,
    fun x i => right_ne_zero_of_mul_eq_one (H x i)⟩

abbrev exercise_7_3_11 := @p153_l30

abbrev ColumnConvolution := @p263_l23
abbrev RectangleEstimate := @p263_l41
abbrev PowerArithmetic := @theorem_7_3_30_1
abbrev ReciprocalCoefficients := @inverseCoeffs
abbrev ReciprocalIdentity := @p264_l03
abbrev CircularCoefficientBound := @p264_l26_circular
abbrev SmallPositiveConstantTerm := @p264_l35
abbrev NegativeConstantTerm := @p264_l26_counterexample
abbrev ReciprocalMajorant := @p264_l26_corrected
abbrev LocalPowerReciprocal := @theorem_7_3_30_2
abbrev AbsoluteCauchyProduct := @exercise_7_3_11

end
end Bridger.RealAnalysisConstructive.Chapter07
