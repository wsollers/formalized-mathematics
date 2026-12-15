import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Set Polynomial
variable {a b : ℝ}

private lemma gaps (f g : ℝ → ℝ) (c : ContinuousOn f (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    {n : ℕ} (z : Fin (n+1) → ℝ) (s : StrictMono z)
    (h : ∀ i, z i ∈ Icc a b ∧ f (z i) = 0) :
    ∃ u : Fin n → ℝ, StrictMono u ∧ ∀ i, u i ∈ Ioo a b ∧ g (u i) = 0 := by
  have p (i : Fin n) : ∃ t ∈ Ioo (z i.castSucc) (z i.succ), g t = 0 := by
    refine exists_hasDerivAt_eq_zero (s (Fin.castSucc_lt_succ (i := i)))
      (c.mono (Icc_subset_Icc (h _).1.1 (h _).1.2)) ((h _).2.trans (h _).2.symm) ?_
    exact fun t ht => d t ⟨(h _).1.1.trans_lt ht.1,ht.2.trans_le (h _).1.2⟩
  choose u hu v using p
  exact ⟨u,fun i j hij => (hu i).2.trans_le
    ((s.monotone (show i.succ ≤ j.castSucc from hij)).trans (hu j).1.le),
    fun i => ⟨⟨(h _).1.1.trans_lt (hu i).1,(hu i).2.trans_le (h _).1.2⟩,v i⟩⟩

-- 566:35-38 Successive continuous derivatives on the segment; Rolle needs differentiability only inside.
theorem midterm_2_5_a (n : ℕ) (F : ℕ → ℝ → ℝ)
    (c : ∀ i < n, ContinuousOn (F i) (Icc a b))
    (d : ∀ i < n, ∀ t ∈ Ioo a b, HasDerivAt (F i) (F (i+1) t) t)
    (z : Fin (n+1) → ℝ) (s : StrictMono z)
    (h : ∀ i, z i ∈ Icc a b ∧ F 0 (z i) = 0) : ∃ t ∈ Icc a b, F n t = 0 := by
  induction n generalizing F with
  | zero => exact ⟨_,h 0⟩
  | succ n ih =>
    obtain ⟨u,k,l⟩ := gaps (F 0) (F 1) (c 0 (by omega)) (d 0 (by omega)) z s h
    exact ih (fun i => F (i+1)) (fun i hi => c _ (by omega)) (fun i hi => d _ (by omega))
      u k (fun i => ⟨Ioo_subset_Icc_self (l i).1,(l i).2⟩)
abbrev RepeatedSegmentRolle := @midterm_2_5_a

def seed (n : ℕ) : ℝ[X] := (X^2-1)^n
def rod (n j : ℕ) := derivative^[j] (seed n)

-- 566:42-45 For n=1 the differentiated polynomial is 2x and does not vanish at either endpoint.
theorem midterm_2_5_b_hint_obstruction :
    (rod 1 1).eval 1 = 2 ∧ (rod 1 1).eval (-1) = -2 := by
  norm_num [rod,seed,derivative_pow]
abbrev RodriguesEndpointFailure := @midterm_2_5_b_hint_obstruction

-- 566:42-45 Correct the hint by applying the endpoint statement to the undifferentiated seed.
theorem midterm_2_5_b_hint_corrected (n j : ℕ) (h : j < n) :
    (rod n j).eval (-1) = 0 ∧ (rod n j).eval 1 = 0 := by
  have e : seed n = ((X-C (-1)) : ℝ[X])^n * (X-C 1)^n := by
    rw [← mul_pow]; unfold seed; congr 1; simp; ring
  have p : seed n ≠ 0 := by
    rw [e]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have k (t : ℝ) (q : (X-C t)^n ∣ seed n) : (rod n j).eval t = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity
      (h.trans_le ((le_rootMultiplicity_iff p).mpr q))
  exact ⟨k _ (by rw [e]; exact dvd_mul_right _ _),k _ (by rw [e]; exact dvd_mul_left _ _)⟩
abbrev RodriguesSeedJets := @midterm_2_5_b_hint_corrected

private lemma rodZeros (n j : ℕ) (h : j ≤ n) :
    ∃ z : Fin j → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo (-1) 1 ∧ (rod n j).eval (z i) = 0 := by
  induction j with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨z,s,k⟩ := ih (by omega)
    obtain ⟨l,r⟩ := midterm_2_5_b_hint_corrected n j h
    let u : Fin (j+1) → ℝ := Fin.cons (-1) z
    have b (i) : u i ∈ Ico (-1) 1 ∧ (rod n j).eval (u i) = 0 := by
      cases i using Fin.cases with
      | zero => exact ⟨⟨le_rfl,by norm_num [u]⟩,by simpa [u] using l⟩
      | succ i => simpa [u] using And.intro (Ioo_subset_Ico_self (k i).1) (k i).2
    have t : StrictMono u := by
      intro i i' lt
      cases i using Fin.cases <;> cases i' using Fin.cases
      · exact (lt_irrefl _ lt).elim
      · next i => simpa [u] using (k i).1.1
      · exact (not_lt_of_ge (Fin.zero_le _) lt).elim
      · next i i' => simpa [u] using s (Fin.succ_lt_succ_iff.mp lt)
    let w : Fin (j+2) → ℝ := Fin.snoc u 1
    have sw : StrictMono w := by
      intro i i' lt
      cases i using Fin.lastCases
      · exact (not_lt_of_ge (Fin.le_last _) lt).elim
      next i =>
        cases i' using Fin.lastCases
        · simpa [w] using (b i).1.2
        · next i' => simpa [w] using t (Fin.castSucc_lt_castSucc_iff.mp lt)
    refine gaps (a := -1) (b := 1) (fun x => (rod n j).eval x) (fun x => (rod n (j+1)).eval x) (fun x _ => ((rod n j).hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => by simpa [rod,Function.iterate_succ_apply'] using (rod n j).hasDerivAt x) w sw ?_
    intro i
    cases i using Fin.lastCases
    · simp [w,r]
    · next i => simpa [w] using And.intro (Ico_subset_Icc_self (b i).1) (b i).2

-- 566:39-45 There are n distinct interior roots; the degree bound rules out any others.
theorem midterm_2_5_b (n : ℕ) :
    (fun t => (rod n n).eval t) = iteratedDeriv n (fun t : ℝ => (t^2-1)^n) ∧
    (∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo (-1) 1 ∧ (rod n n).eval (z i) = 0) ∧
    rod n n ≠ 0 ∧ (rod n n).natDegree ≤ n := by
  have eq (j : ℕ) : (fun t => (rod n j).eval t) =
      iteratedDeriv j (fun t : ℝ => (t^2-1)^n) := by
    induction j with
    | zero => simp [rod,seed]
    | succ j ih =>
      rw [iteratedDeriv_succ,← ih]
      funext t
      rw [Polynomial.deriv,rod,Function.iterate_succ_apply']; rfl
  have deg : (seed n).natDegree = n+n := by
    unfold seed
    rw [natDegree_pow,← map_one (C : ℝ →+* ℝ[X]),natDegree_X_pow_sub_C,mul_two]
  have top : (seed n).coeff (n+n) = 1 := by
    rw [← deg,coeff_natDegree]
    exact (monic_X_pow_sub_C (1:ℝ) (by decide : (2:ℕ) ≠ 0)).pow n
  refine ⟨eq n,rodZeros n n le_rfl,?_,(natDegree_iterate_derivative _ _).trans (by omega)⟩
  intro e
  have k := congrArg (fun P : ℝ[X] => P.coeff n) e
  simp [rod,coeff_iterate_derivative,top,nsmul_eq_mul,
    Nat.descFactorial_pos.mpr (by omega : n ≤ n+n) |>.ne'] at k
abbrev RodriguesInteriorRoots := @midterm_2_5_b

end
end Zorich.MathematicalAnalysis1.Midterms
