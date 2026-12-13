import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §7.12, PDF 488–491 (printed 466–469). The open interval is represented by
`IsOpen I` and `OrdConnected I`. The last derivative exists, but need not be continuous. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {I : Set ℝ} {f g : ℝ → ℝ} {n k : ℕ} {c x : ℝ}

theorem p488_l29 (hf : ContinuousOn f I) (hc : c ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[I] c, |f x - f c| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hf c hc) ε hε)

abbrev ConstantApproximationNearCenter := @p488_l29

theorem p488_l37 (M : ℝ) :
    ∃ x : ℝ, M < |id x - id (0 : ℝ)| := by
  refine ⟨M + 1, ?_⟩
  simp only [id_eq, sub_zero]
  exact lt_of_lt_of_le (by linarith : M < M + 1) (le_abs_self _)

abbrev ConstantApproximationCanFailFarAway := @p488_l37

abbrev p490_l27 (f : ℝ → ℝ) (n : ℕ) (c : ℝ) := taylorWithinEval f n univ c

abbrev TaylorPolynomial := p490_l27

def p490_l29 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) := f x - TaylorPolynomial f n c x

abbrev TaylorRemainder := p490_l29

theorem p489_l11 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    f x = TaylorPolynomial f n c x + TaylorRemainder f n c x := by
  unfold TaylorRemainder p490_l29
  ring

abbrev TaylorPolynomialPlusRemainder := p489_l11

theorem p489_l19 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    TaylorPolynomial f n c x =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f c / (k.factorial : ℝ) * (x - c) ^ k := by
  rw [TaylorPolynomial, p490_l27, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, div_eq_mul_inv]
  ring

abbrev TaylorPolynomialPartialSum := p489_l19

namespace TaylorAux

/-- Existence through order `n + 1` on the given open domain. -/
abbrev Jet (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) : Prop :=
  ∀ k ≤ n, ∀ y ∈ I, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f y) y

theorem ofSmooth (h : ContDiff ℝ (n + 1 : ℕ) f) : Jet f n I := by
  intro k hk y _
  rw [iteratedDeriv_succ]
  exact ((contDiff_nat_iff_iteratedDeriv.mp h).2 k (Nat.lt_succ_of_le hk) y).hasDerivAt

theorem lowerOrder (ho : IsOpen I) (hf : Jet f n I) :
    ContDiffOn ℝ n f I ∧ DifferentiableOn ℝ (iteratedDerivWithin n f I) I := by
  have hD (k : ℕ) (hk : k ≤ n) : DifferentiableOn ℝ (iteratedDerivWithin k f I) I := by
    have h : DifferentiableOn ℝ (iteratedDeriv k f) I :=
      fun y hy => (hf k hk y hy).differentiableAt.differentiableWithinAt
    exact h.congr (fun _ hy => iteratedDerivWithin_of_isOpen ho hy)
  exact ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn_deriv ho.uniqueDiffOn).mpr
    ⟨fun k hk => (hD k hk).continuousOn, fun k hk => hD k hk.le⟩, hD n le_rfl⟩

theorem onOpen (ho : IsOpen I) (hc : c ∈ I) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    TaylorPolynomial f n c x = taylorWithinEval f n I c x := by
  rw [TaylorPolynomial, p490_l27, taylor_within_apply, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_of_isOpen ho hc, iteratedDerivWithin_univ]

theorem subtract (ho : IsOpen I) (hf : Jet f n I) (hg : Jet g n I) :
    Jet (fun y => f y - g y) n I ∧
    ∀ k ≤ n + 1, EqOn (iteratedDeriv k (fun y => f y - g y))
      (fun y => iteratedDeriv k f y - iteratedDeriv k g y) I := by
  have step (k : ℕ) (hk : k ≤ n)
      (he : EqOn (iteratedDeriv k (fun y => f y - g y))
        (fun y => iteratedDeriv k f y - iteratedDeriv k g y) I) (y : ℝ) (hy : y ∈ I) :
      HasDerivAt (iteratedDeriv k (fun y => f y - g y))
        (iteratedDeriv (k + 1) f y - iteratedDeriv (k + 1) g y) y := by
    refine ((hf k hk y hy).sub (hg k hk y hy)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hy] with t ht using he ht
  have he (k : ℕ) (hk : k ≤ n + 1) :
      EqOn (iteratedDeriv k (fun y => f y - g y))
        (fun y => iteratedDeriv k f y - iteratedDeriv k g y) I := by
    induction k with
    | zero => simp [EqOn]
    | succ k ih =>
      intro y hy
      rw [iteratedDeriv_succ]
      exact (step k (Nat.le_of_succ_le_succ hk) (ih (by omega)) y hy).deriv
  refine ⟨?_, he⟩
  intro k hk y hy
  rw [he (k + 1) (Nat.succ_le_succ hk) hy]
  exact step k hk (he k (by omega)) y hy

theorem polynomialDerivative (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    deriv (TaylorPolynomial f (n + 1) c) = TaylorPolynomial (deriv f) n c := by
  funext x
  simpa only [derivWithin_univ] using
    (hasDerivAt_taylorWithinEval_succ (x₀ := c) (x := x) (s := univ) f n).deriv

end TaylorAux

open TaylorAux

theorem p489_l12 (ho : IsOpen I) (hI : OrdConnected I) (hf : Jet f n I) (hc : c ∈ I) :
    Tendsto (fun x => TaylorRemainder f n c x / (x - c) ^ n) (𝓝[I] c) (𝓝 0) := by
  unfold TaylorRemainder p490_l29
  simp_rw [onOpen ho hc]
  exact Real.taylor_tendsto hI.convex hc (lowerOrder ho hf).1

abbrev TaylorLocalNormalizedError := @p489_l12

open Polynomial in
theorem p490_l07_degree (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ x, P.eval x = TaylorPolynomial f n c x := by
  refine ⟨∑ k ∈ Finset.range (n + 1),
    C (iteratedDeriv k f c / (k.factorial : ℝ)) * (X - C c) ^ k, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro x
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, p489_l19]

abbrev TaylorDegreeAtMostOrder := p490_l07_degree

theorem p491_l04 (f : ℝ → ℝ) (c : ℝ) (hk : k ≤ n) :
    iteratedDeriv k (TaylorPolynomial f n c) c = iteratedDeriv k f c := by
  induction k generalizing n f with
  | zero => simp only [iteratedDeriv_zero, TaylorPolynomial, p490_l27, taylorWithinEval_self]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ', polynomialDerivative, iteratedDeriv_succ' (f := f)]
      exact ih (n := n) (f := deriv f) (Nat.le_of_succ_le_succ hk)

abbrev TaylorMatchesDerivativesAtCenter := @p491_l04

theorem p490_l07 (f : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    iteratedDeriv (n + 1) (TaylorPolynomial f n c) = fun _ => 0 := by
  induction n generalizing f with
  | zero =>
    have he : TaylorPolynomial f 0 c = fun _ => f c :=
      funext fun y => taylor_within_zero_eval f univ c y
    rw [he, iteratedDeriv_one, deriv_const']
  | succ n ih =>
    rw [iteratedDeriv_succ', polynomialDerivative]
    exact ih _

abbrev TaylorNextDerivativeVanishes := p490_l07

/-- The auxiliary function in (25)–(26). The coefficient is only used off the diagonal. -/
theorem p490_l04 (ho : IsOpen I) (hf : Jet f n I) (hc : c ∈ I) (hne : c ≠ x) :
    ∃ M : ℝ, let g := fun t => TaylorRemainder f n c t - M * (t - c) ^ (n + 1);
      g x = 0 ∧ Jet g n I ∧
      (∀ t ∈ I, iteratedDeriv (n + 1) g t =
        iteratedDeriv (n + 1) f t - ((n + 1).factorial : ℝ) * M) ∧
      ∀ k ≤ n, iteratedDeriv k g c = 0 := by
  let M := TaylorRemainder f n c x / (x - c) ^ (n + 1)
  have hp : Jet (TaylorPolynomial f n c) n I := by
    apply ofSmooth
    change ContDiff ℝ (n + 1 : ℕ) (fun t => TaylorPolynomial f n c t)
    simp_rw [p489_l19]
    fun_prop
  obtain ⟨hr, hr'⟩ := subtract ho hf hp
  have hm : Jet (fun t => M * (t - c) ^ (n + 1)) n I := ofSmooth (by fun_prop)
  obtain ⟨hg, hg'⟩ := subtract ho hr hm
  refine ⟨M, ?_, hg, ?_, ?_⟩
  · change TaylorRemainder f n c x - M * (x - c) ^ (n + 1) = 0
    unfold M
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne.symm)), sub_self]
  · intro t ht
    unfold TaylorRemainder p490_l29
    rw [hg' (n + 1) le_rfl ht]
    dsimp only
    rw [hr' (n + 1) le_rfl ht, p490_l07,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const _ (· ^ (n + 1)) c]
    dsimp only
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero]
    ring
  · intro k hk
    unfold TaylorRemainder p490_l29
    rw [hg' k (by omega) hc]
    dsimp only
    rw [hr' k (by omega) hc]
    dsimp only
    rw [p491_l04 f c hk,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const _ (· ^ (n + 1)) c]
    dsimp only
    rw [sub_self c, iteratedDeriv_fun_pow_zero, if_neg (by omega : k ≠ n + 1)]
    ring

abbrev LagrangeAuxiliaryFunction := @p490_l04

theorem p490_l16 (hI : OrdConnected I) (hc : c ∈ I) (hx : x ∈ I) (hne : c ≠ x)
    (hg : Jet g n I) (hzero : ∀ k ≤ n, iteratedDeriv k g c = 0) (hxg : g x = 0) :
    ∃ z ∈ uIoo c x, iteratedDeriv (n + 1) g z = 0 := by
  have step (k : ℕ) (hk : k ≤ n) {y : ℝ} (hy : y ∈ uIcc c x)
      (hcy : c ≠ y) (hgy : iteratedDeriv k g y = 0) :
      ∃ z ∈ uIoo c x, iteratedDeriv (k + 1) g z = 0 := by
    have hs : uIcc c y ⊆ I := (uIcc_subset_uIcc_left hy).trans (hI.uIcc_subset hc hx)
    have cont : ContinuousOn (iteratedDeriv k g) (uIcc c y) :=
      fun t ht => (hg k hk t (hs ht)).continuousAt.continuousWithinAt
    have ends : iteratedDeriv k g (min c y) = iteratedDeriv k g (max c y) := by
      rcases lt_or_gt_of_ne hcy with h | h
      · rw [min_eq_left h.le, max_eq_right h.le, hzero k hk, hgy]
      · rw [min_eq_right h.le, max_eq_left h.le, hzero k hk, hgy]
    have hlt : min c y < max c y := by grind
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_zero (f' := iteratedDeriv (k + 1) g)
      hlt cont ends (fun t ht => hg k hk t (hs (Ioo_subset_Icc_self ht)))
    exact ⟨z, uIoo_subset_Ioo (a₂ := min c x) (b₂ := max c x)
      (show c ∈ uIcc c x from left_mem_uIcc) hy hz, he⟩
  have aux (k : ℕ) (hk : k ≤ n) : ∃ z ∈ uIoo c x, iteratedDeriv (k + 1) g z = 0 := by
    induction k with
    | zero => exact step 0 hk right_mem_uIcc hne (by simpa using hxg)
    | succ k ih =>
      obtain ⟨y, hy, he⟩ := ih (by omega)
      exact step (k + 1) hk (uIoo_subset_uIcc_self hy)
        (by rintro rfl; exact left_notMem_uIoo hy) he
  exact aux n le_rfl

abbrev RepeatedRolleAtVanishingJet := @p490_l16

/-- The diagonal case uses `z = c`; in all other cases the witness is strictly interior. -/
theorem theorem_7_43 (ho : IsOpen I) (hI : OrdConnected I) (hf : Jet f n I)
    (hc : c ∈ I) (hx : x ∈ I) :
    ∃ z, (z ∈ uIoo c x ∨ (c = x ∧ z = c)) ∧
      TaylorRemainder f n c x =
        iteratedDeriv (n + 1) f z / ((n + 1).factorial : ℝ) * (x - c) ^ (n + 1) := by
  by_cases hne : c = x
  · subst x
    exact ⟨c, Or.inr ⟨rfl, rfl⟩, by
      simp [TaylorRemainder, p490_l29, TaylorPolynomial, p490_l27]⟩
  obtain ⟨M, hMx, hg, htop, hzero⟩ := p490_l04 ho hf hc hne
  obtain ⟨z, hz, he⟩ := p490_l16 hI hc hx hne hg hzero hMx
  rw [htop z (hI.uIcc_subset hc hx (uIoo_subset_uIcc_self hz))] at he
  refine ⟨z, Or.inl hz, ?_⟩
  rw [sub_eq_zero.mp he, mul_div_cancel_left₀ _ (by positivity :
    ((n + 1).factorial : ℝ) ≠ 0)]
  exact sub_eq_zero.mp hMx

abbrev LagrangeTaylorRemainder := @theorem_7_43

namespace TaylorAux

theorem location {z : ℝ} (h : z ∈ uIoo c x ∨ (c = x ∧ z = c)) : z ∈ uIcc c x := by
  rcases h with h | ⟨_, rfl⟩
  · exact uIoo_subset_uIcc_self h
  · exact left_mem_uIcc

end TaylorAux

theorem p491_l07 (ho : IsOpen I) (hI : OrdConnected I)
    (hf : ∀ t ∈ I, DifferentiableAt ℝ f t) (hc : c ∈ I) (hx : x ∈ I) :
    ∃ z, (z ∈ uIoo c x ∨ (c = x ∧ z = c)) ∧ f x - f c = deriv f z * (x - c) := by
  have hj : Jet f 0 I := by
    intro k hk t ht
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using (hf t ht).hasDerivAt
  simpa [TaylorRemainder, p490_l29, TaylorPolynomial, p490_l27] using
    theorem_7_43 ho hI hj hc hx

abbrev TaylorOrderZeroMeanValue := @p491_l07

theorem p488_l31 (ho : IsOpen I) (hI : OrdConnected I)
    (hf : ∀ t ∈ I, DifferentiableAt ℝ f t) (hc : c ∈ I) (hx : x ∈ I) (hne : c ≠ x) :
    ∃ z ∈ uIoo c x, f x = f c + deriv f z * (x - c) ∧
      TaylorRemainder f 0 c x = deriv f z * (x - c) := by
  obtain ⟨z, hz, he⟩ := p491_l07 ho hI hf hc hx
  exact ⟨z, hz.resolve_right (fun h => hne h.1), by linarith, by
    simpa only [TaylorRemainder, p490_l29, TaylorPolynomial, p490_l27,
      taylor_within_zero_eval] using he⟩

abbrev ConstantApproximationMeanValueError := @p488_l31

theorem p491_l10 (ho : IsOpen I) (hI : OrdConnected I) (hf : Jet f n I)
    (hc : c ∈ I) (hx : x ∈ I) {B : ℝ}
    (hb : ∀ z ∈ uIcc c x, |iteratedDeriv (n + 1) f z| ≤ B) :
    |TaylorRemainder f n c x| ≤ B * |x - c| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨z, hz, he⟩ := theorem_7_43 ho hI hf hc hx
  rw [he, abs_mul, abs_div, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1).factorial : ℝ) from Nat.cast_nonneg _), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb z (location hz))
    (by positivity)) (by positivity)

abbrev TaylorBoundFromLastDerivative := @p491_l10

end Bruckner.ElementaryRealAnalysis.Chapter07
