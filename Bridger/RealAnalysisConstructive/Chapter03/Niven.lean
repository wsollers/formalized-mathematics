import Bridger.RealAnalysisConstructive.Chapter03.Comparison
import Mathlib.Data.Nat.Squarefree

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real

def squarefreeBelow (n : ℕ) := (range n).filter Squarefree
def primesBelow (n : ℕ) := (range n).filter Nat.Prime
def reciprocals (s : Finset ℕ) : ℝ := ∑ i ∈ s, 1/(i:ℝ)

theorem p145_l08 {a b u v : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (p : 0 < u) (q : 0 < v) (h : u^2*a = v^2*b) : a = b ∧ u = v := by
  have t : a = b := by
    refine Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero fun k => ?_
    have e := congrArg (fun m : ℕ => m.factorization k) h
    simp only [Nat.factorization_mul (pow_ne_zero _ p.ne') ha.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ q.ne') hb.ne_zero,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
    have l := ha.natFactorization_le_one k
    have r := hb.natFactorization_le_one k
    omega
  subst b
  have s := mul_right_cancel₀ ha.ne_zero h
  exact ⟨rfl,by nlinarith⟩

theorem exercise_3_3_6_a (n : ℕ) :
    reciprocals (range n) ≤ reciprocals (squarefreeBelow n) * ∑ i ∈ range n, 1/(i:ℝ)^2 := by
  let D := squarefreeBelow n ×ˢ Ico 1 n
  let f (z : ℕ × ℕ) := z.2^2*z.1
  have k : Set.InjOn f (D : Set (ℕ × ℕ)) := by
    intro z hz w hw e
    have a := mem_product.mp hz
    have b := mem_product.mp hw
    have l := p145_l08 (mem_filter.mp a.1).2 (mem_filter.mp b.1).2
      (mem_Ico.mp a.2).1 (mem_Ico.mp b.2).1 e
    exact Prod.ext l.1 l.2
  have sub : Ico 1 n ⊆ D.image f := by
    intro i hi
    obtain ⟨p,q⟩ := mem_Ico.mp hi
    obtain ⟨a,b,u,v,r,s⟩ := Nat.sq_mul_squarefree_of_pos p
    have t : a ≤ i := Nat.le_of_dvd p ⟨b^2,by rw [mul_comm,r]⟩
    have w : b ≤ i := Nat.le_of_dvd p ⟨b*a,by rw [← mul_assoc,← sq,r]⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (t.trans_lt q),s⟩,
        mem_Ico.mpr ⟨v,w.trans_lt q⟩⟩,r⟩
  have e : reciprocals (range n) = ∑ i ∈ Ico 1 n, 1/(i:ℝ) := by
    symm
    apply sum_subset (fun i h => mem_range.mpr (mem_Ico.mp h).2)
    intro i h l
    have : i = 0 := by simp at h l; omega
    simp [this]
  rw [e]
  calc
    _ ≤ ∑ i ∈ D.image f, 1/(i:ℝ) := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = reciprocals (squarefreeBelow n) * ∑ i ∈ Ico 1 n, 1/(i:ℝ)^2 := by
      rw [sum_image k]
      unfold D f reciprocals
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]; apply sum_congr rfl
      intro j _; push_cast; rw [mul_comm ((j:ℝ)^2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (mem_Ico.mp h).2)
        (by intros; positivity)) (sum_nonneg (by intros; positivity))

theorem p145_l24 : Tendsto (fun n => reciprocals (squarefreeBelow n)) atTop atTop := by
  obtain ⟨B,h⟩ := exercise_3_1_12 p120_l58.cauchySeq
  have u : 0 < B := (abs_nonneg _).trans_lt (h 0)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [proposition_3_3_16.eventually (eventually_ge_atTop (c*B))] with i l
  have e : reciprocals (range (i+1)) = pref harm i := by
    simp [reciprocals,sum_range_succ',pref,harm]
  have t := exercise_3_3_6_a (i+1)
  rw [e] at t
  have b : 0 ≤ reciprocals (squarefreeBelow (i+1)) := sum_nonneg (by intros; positivity)
  exact le_of_mul_le_mul_right (l.trans (t.trans (mul_le_mul_of_nonneg_left
    (abs_lt.mp (h i)).2.le b))) u

theorem exercise_3_3_6_b_counterexample : ¬1+(0:ℝ) < exp 0 := by simp
theorem exercise_3_3_6_b_corrected {x : ℝ} (h : x ≠ 0) : 1+x < exp x :=
  by simpa [add_comm] using Real.add_one_lt_exp h

theorem p145_l46 (n : ℕ) :
    reciprocals (squarefreeBelow n) ≤ ∏ i ∈ primesBelow n, (1+1/(i:ℝ)) := by
  have h (a : ℕ) (l : a ∈ squarefreeBelow n) := Nat.prod_primeFactors_of_squarefree (mem_filter.mp l).2
  have k : Set.InjOn Nat.primeFactors (squarefreeBelow n : Set ℕ) := by
    intro a l b r t; rw [← h a l,← h b r,t]
  have u : (squarefreeBelow n).image Nat.primeFactors ⊆ (primesBelow n).powerset := by
    intro t l
    obtain ⟨a,p,rfl⟩ := mem_image.mp l
    apply mem_powerset.mpr
    intro i v
    obtain ⟨q,d,r⟩ := Nat.mem_primeFactors.mp v
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero r) d).trans_lt
      (mem_range.mp (mem_filter.mp p).1)),q⟩
  rw [prod_one_add]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg u
    (fun _ _ _ => prod_nonneg (by intros; positivity)))
  rw [sum_image k]
  apply le_of_eq
  apply sum_congr rfl
  intro i l
  simp only [one_div,prod_inv_distrib]
  congr 1
  simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) (h i l).symm

theorem exercise_3_3_6_c_counterexample :
    reciprocals (primesBelow 1) ≤ 0 ∧ ¬exp (reciprocals (primesBelow 1)) < exp 0 ∧
      ¬(∏ i ∈ primesBelow 1, (1+1/(i:ℝ))) < ∏ i ∈ primesBelow 1, exp (1/(i:ℝ)) := by
  norm_num [reciprocals,primesBelow,Finset.filter_singleton,Nat.not_prime_zero]

theorem exercise_3_3_6_c_corrected {B : ℝ} {n : ℕ} (l : reciprocals (primesBelow n) < B)
    (p : (primesBelow n).Nonempty) :
    reciprocals (squarefreeBelow n) ≤ ∏ i ∈ primesBelow n, (1+1/(i:ℝ)) ∧
    (∏ i ∈ primesBelow n, (1+1/(i:ℝ))) < ∏ i ∈ primesBelow n, exp (1/(i:ℝ)) ∧
    (∏ i ∈ primesBelow n, exp (1/(i:ℝ))) = exp (reciprocals (primesBelow n)) ∧
    exp (reciprocals (primesBelow n)) < exp B := by
  refine ⟨p145_l46 n,prod_lt_prod_of_nonempty (by intros; positivity) ?_ p,
    (Real.exp_sum _ _).symm,Real.exp_lt_exp.mpr l⟩
  intro i h
  have r := (mem_filter.mp h).2.pos
  exact exercise_3_3_6_b_corrected (by positivity)

theorem p145_l29 : Tendsto (fun n => reciprocals (primesBelow n)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [p145_l24.eventually (eventually_ge_atTop (exp B)),eventually_gt_atTop 2] with n k h
  by_contra! l
  obtain ⟨u,v,w,t⟩ := exercise_3_3_6_c_corrected l ⟨2,mem_filter.mpr ⟨mem_range.mpr h,Nat.prime_two⟩⟩
  exact k.not_gt (u.trans_lt (v.trans (w.trans_lt t)))

theorem exercise_3_3_6_d : ∀ N : ℕ, ∃ p > N, Nat.Prime p := by
  intro N
  obtain ⟨n,k⟩ := (p145_l29.eventually (eventually_gt_atTop (reciprocals (range (N+1))))).exists
  by_contra! h
  apply k.not_ge
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro i l
  exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun t => h i t (mem_filter.mp l).2))

abbrev NivenBound := @exercise_3_3_6_a
abbrev UniqueSquarefreePart := @p145_l08
abbrev SquarefreeEscape := @p145_l24
abbrev TangentEquality := @exercise_3_3_6_b_counterexample
abbrev StrictTangent := @exercise_3_3_6_b_corrected
abbrev EmptyPrimeRange := @exercise_3_3_6_c_counterexample
abbrev PrimeProductChain := @exercise_3_3_6_c_corrected
abbrev PrimeReciprocalEscape := @p145_l29
abbrev SquarefreeSubsets := @p145_l46
abbrev NivenInfinitePrimes := @exercise_3_3_6_d

end
end Bridger.RealAnalysisConstructive.Chapter03
