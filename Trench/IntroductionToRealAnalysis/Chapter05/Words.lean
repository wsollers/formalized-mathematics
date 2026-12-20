import Trench.IntroductionToRealAnalysis.Chapter05.Hessian
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.List.OfFn

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (IteratedPartial)
variable {n k : ℕ}

def tally (w : Fin k → Fin n) (i : Fin n) := (Finset.univ.filter fun j => w j = i).card

theorem tallyTotal (w : Fin k → Fin n) : (∑ i, tally w i) = k := by
  simpa [tally] using
    Finset.sum_fiberwise Finset.univ w (fun _ => (1:ℕ))

theorem tallyList (w : Fin k → Fin n) (i : Fin n) :
    (List.ofFn w).count i = tally w i := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,ih]
    simp only [tally,Finset.card_filter,Fin.sum_univ_succ]
    by_cases e : w 0 = i <;> simp [e,add_comm]

theorem tallyProduct (w : Fin k → Fin n) (v : E n) :
    (∏ j, v (w j)) = ∏ i, v i ^ tally w i := by
  simpa [tally] using (Finset.prod_fiberwise' Finset.univ w (fun i => v i)).symm

theorem exercise_5_3_12_b_corrected (r : Fin n → ℕ) (e : ∑ i, r i = k) :
    (Finset.univ.filter fun w : Fin k → Fin n => tally w = r).card =
      Nat.multinomial Finset.univ r := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.ofSupportFinite r (Set.toFinite _)
  have u : d.sum (fun _ m => m) = k := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    exact e
  have c := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d k
  rw [if_pos u,Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Finset.sum_pow',Fintype.piFinset_univ,MvPolynomial.coeff_sum] at c
  rw [Finset.card_filter]
  refine Eq.trans ?_ c
  apply Finset.sum_congr rfl
  intro w _
  have b : (∑ j, Finsupp.single (w j) (1:ℕ)) = d ↔ tally w = r := by
    rw [Finsupp.ext_iff,funext_iff]
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,tally,Finset.card_filter]
    rfl
  rw [show (∏ j, MvPolynomial.X (w j) : MvPolynomial (Fin n) ℕ) =
      MvPolynomial.monomial (∑ j, Finsupp.single (w j) 1) 1 from
        (MvPolynomial.monomial_sum_one _ _).symm,MvPolynomial.coeff_monomial]
  simp only [b]

theorem exercise_5_3_12_c (r : Fin n → ℕ) (e : ∑ i, r i = k) :
    (Finset.univ.filter fun w : Fin k → Fin n => ∀ i, (List.ofFn w).count i = r i).card =
      Nat.multinomial Finset.univ r := by
  simp_rw [tallyList,← funext_iff]
  exact exercise_5_3_12_b_corrected r e

abbrev p332_l39 := @exercise_5_3_12_c

theorem p358_l56 (f : E n → ℝ) (x v : E n) (k : ℕ) :
    definition_5_4_7 k f x v =
      ∑ w : Fin k → Fin n, IteratedPartial f (List.ofFn w) x * ∏ j, v (w j) := by
  induction k generalizing f with
  | zero => simp [definition_5_4_7,IteratedPartial,Lebl.BasicAnalysis2.Chapter08.p060_l27]
  | succ k ih =>
    rw [definition_5_4_7,← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih,Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    change _ = IteratedPartial f (List.ofFn (Fin.cons i w)) x * ∏ j, v ((Fin.cons i w : Fin (k+1) → Fin n) j)
    simp [List.ofFn_succ,Fin.prod_univ_succ,IteratedPartial,Lebl.BasicAnalysis2.Chapter08.p060_l27,
      slice,mul_assoc,mul_comm,mul_left_comm]
    unfold slice; ac_rfl

theorem wordExists (r : Fin n → ℕ) (h : r ∈ Finset.univ.piAntidiag k) :
    ∃ w : Fin k → Fin n, tally w = r := by
  have p := exercise_5_3_12_b_corrected r (Finset.mem_piAntidiag.mp h).1
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (p.symm ▸ Nat.multinomial_pos _ _)
  exact ⟨w,(Finset.mem_filter.mp hw).2⟩

theorem p359_l03 {f : E n → ℝ} {x : E n} (h : ∀ᶠ y in 𝓝 x, through (k-1) f y) :
    ∃ A : (Fin n → ℕ) → ℝ,
      (∀ w : Fin k → Fin n, IteratedPartial f (List.ofFn w) x = A (tally w)) ∧
      ∀ v, definition_5_4_7 k f x v = ∑ r ∈ Finset.univ.piAntidiag k,
        (Nat.multinomial Finset.univ r:ℝ)*A r*∏ i, v i ^ r i := by
  classical
  obtain ⟨U,hu,o,hx⟩ := mem_nhds_iff.mp h
  let A := fun r : Fin n → ℕ => if hr : r ∈ Finset.univ.piAntidiag k then
    IteratedPartial f (List.ofFn (wordExists r hr).choose) x else 0
  have m (w : Fin k → Fin n) : tally w ∈ Finset.univ.piAntidiag k :=
    Finset.mem_piAntidiag.mpr ⟨tallyTotal w,fun i _ => Finset.mem_univ i⟩
  have a (w : Fin k → Fin n) : IteratedPartial f (List.ofFn w) x = A (tally w) := by
    rw [show A (tally w) = _ from dif_pos (m w)]
    apply reorderThrough o _ _ hx
    · rw [List.perm_iff_count]
      intro i; rw [tallyList,tallyList,(wordExists _ (m w)).choose_spec]
    · simpa only [List.length_ofFn] using (show ∀ y ∈ U, through (k-1) f y from fun _ hy => hu hy)
  refine ⟨A,a,fun v => ?_⟩
  rw [p358_l56,← Finset.sum_fiberwise_of_maps_to (fun w _ => m w)]
  apply Finset.sum_congr rfl
  intro r hr
  calc
    _ = ∑ _w ∈ Finset.univ.filter (fun w : Fin k → Fin n => tally w = r),
        A r * ∏ i, v i ^ r i := by
      apply Finset.sum_congr rfl; intro w hw
      rw [a,tallyProduct,(Finset.mem_filter.mp hw).2]
    _ = _ := by
      rw [Finset.sum_const,exercise_5_3_12_b_corrected r (Finset.mem_piAntidiag.mp hr).1,
        nsmul_eq_mul,mul_assoc]

theorem p359_l28 {f : E 2 → ℝ} {x : E 2} (h : ∀ᶠ y in 𝓝 x, through (k-1) f y) :
    ∃ A : (Fin 2 → ℕ) → ℝ,
      (∀ w : Fin k → Fin 2, IteratedPartial f (List.ofFn w) x = A (tally w)) ∧
      ∀ v, definition_5_4_7 k f x v = ∑ j ∈ Finset.range (k+1),
        (k.choose j:ℝ)*A ![j,k-j]*v 0^j*v 1^(k-j) := by
  obtain ⟨A,a,b⟩ := p359_l03 (k := k) h
  refine ⟨A,a,fun v => ?_⟩
  rw [b]; symm
  apply Finset.sum_bij (fun j _ => ![j,k-j])
  · intro j hj; simp [Finset.mem_piAntidiag,Fin.sum_univ_two,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  · intro i _ j _ e
    simpa using congrFun e 0
  · intro r hr
    have e := (Finset.mem_piAntidiag.mp hr).1
    rw [Fin.sum_univ_two] at e
    refine ⟨r 0,Finset.mem_range.mpr (by omega),?_⟩
    funext i; fin_cases i <;> simp <;> omega
  · intro j hj
    have e := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [Nat.multinomial_univ_two,Nat.add_sub_of_le e,Nat.choose_eq_factorial_div_factorial e]
    simp [Fin.prod_univ_two,mul_assoc]

theorem p362_l65 {f : E n → ℝ} {x : E n} (hk : 0 < k)
    (h : ∀ᶠ y in 𝓝 x, through (k-1) f y)
    (e : ∃ w : Fin k → Fin n, IteratedPartial f (List.ofFn w) x ≠ 0) :
    p362_l55 k (definition_5_4_7 k f x) := by
  obtain ⟨A,a,b⟩ := p359_l03 (k := k) h
  obtain ⟨w,hw⟩ := e
  rw [a] at hw
  refine ⟨hk,fun r => (Nat.multinomial Finset.univ r:ℝ)*A r,⟨tally w,?_,?_⟩,b⟩
  · exact Finset.mem_piAntidiag.mpr ⟨tallyTotal w,fun i _ => Finset.mem_univ i⟩
  · exact mul_ne_zero (by exact_mod_cast (Nat.multinomial_pos _ _).ne') hw

abbrev CountWordsOfTheRequiredLength := @exercise_5_3_12_b_corrected -- 346:62-67
abbrev CountFormalPartialDerivativeOrders := @exercise_5_3_12_c -- 346:68-73
abbrev MultiplicityClassSize := @p332_l39 -- 332:39-44
abbrev DifferentialAsWordSum := @p358_l56 -- 358:51-64
abbrev GroupedHigherDifferential := @p359_l03 -- 359:3-27
abbrev BinaryGroupedDifferential := @p359_l28 -- 359:28-39
abbrev NonzeroEntryGivesHomogeneousPolynomial := @p362_l65 -- 362:65-363:4

end Trench.IntroductionToRealAnalysis.Chapter05
