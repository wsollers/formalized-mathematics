import Hunter.AnIntroductionToRealAnalysis.Chapter04.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology
open scoped Nat

variable {n : ℕ} {f : ℝ → ℝ} {a b c x t : ℝ}

theorem p057_l24 (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv 2 f = deriv (deriv f) ∧
    iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) := by
  exact ⟨by rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one],
    iteratedDeriv_succ⟩

abbrev SuccessiveOrdinaryDerivatives := p057_l24

def p057_l26 (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) :=
  ∀ k : ℕ, k < n → ∀ t ∈ s, DifferentiableAt ℝ (iteratedDeriv k f) t

abbrev HasOrders := p057_l26

def p057_l27 (f : ℝ → ℝ) (a b : ℝ) := ∀ n, HasOrders f n (Ioo a b)

abbrev InfinitelyDifferentiable := p057_l27

abbrev p057_l41 (f : ℝ → ℝ) (k : ℕ) (c : ℝ) := iteratedDeriv k f c / k !

abbrev TaylorCoefficient := p057_l41

def definition_4_34 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :=
  ∑ k ∈ Finset.range (n + 1), TaylorCoefficient f k c * (x - c) ^ k

abbrev jet := definition_4_34
abbrev TaylorPolynomialValue := definition_4_34

theorem p057_l35 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    jet f n c x = taylorWithinEval f n univ c x := by
  rw [taylor_within_apply]
  unfold jet definition_4_34 TaylorCoefficient p057_l41
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDerivWithin_univ]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

abbrev TaylorEvaluationBridge := p057_l35

lemma jet_zero (f : ℝ → ℝ) (c x : ℝ) : jet f 0 c x = f c := by
  simp [jet, definition_4_34, TaylorCoefficient, p057_l41]

lemma jet_succ (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    jet f (n + 1) c x = jet f n c x + TaylorCoefficient f (n + 1) c * (x - c) ^ (n + 1) := by
  unfold jet definition_4_34
  rw [Finset.sum_range_succ]

lemma jet_self (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : jet f n x x = f x := by
  rw [p057_l35, taylorWithinEval_self]

def residualN (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) := f x - jet f n c x

theorem p058_l09 (f : ℝ → ℝ) (n : ℕ) (c x : ℝ) :
    f x = jet f n c x + residualN f n c x := by unfold residualN; ring

abbrev TaylorErrorDecomposition := p058_l09

lemma nextDerivative (hd : DifferentiableAt ℝ (iteratedDeriv n f) t) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

lemma centerDerivative (x : ℝ) (hd : ∀ k ≤ n, DifferentiableAt ℝ (iteratedDeriv k f) t) :
    HasDerivAt (fun z => jet f n z x)
      (iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n) t := by
  induction n with
  | zero =>
    simpa [jet_zero] using nextDerivative (hd 0 le_rfl)
  | succ n ih =>
    have h₁ := ih (fun k hk => hd k (Nat.le_succ_of_le hk))
    have h₂ := (nextDerivative (hd (n + 1) le_rfl)).div_const ((n + 1)! : ℝ)
    have h₃ := ((hasDerivAt_id' t).const_sub x).pow (n + 1)
    have he : (fun z => jet f (n + 1) z x) =
        (fun z => jet f n z x) +
        ((fun z => iteratedDeriv (n + 1) f z / (↑((n + 1)!) : ℝ)) *
          ((fun z => x - z) ^ (n + 1))) := funext (fun z => jet_succ f n z x)
    rw [he]
    apply (h₁.add (h₂.mul h₃)).congr_deriv
    simp only [Pi.pow_apply, Nat.succ_sub_one, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (↑(n !) : ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring

theorem p058_l27 (hd : HasOrders f (n + 1) (Ioo a b)) (hx : x ∈ Ioo a b) :
    residualN f n x x = 0 ∧
    ∀ t ∈ Ioo a b, HasDerivAt (fun z => residualN f n z x)
      (-(iteratedDeriv (n + 1) f t / n ! * (x - t) ^ n)) t := by
  exact ⟨by simp [residualN, jet_self], fun t ht =>
    (centerDerivative (f := f) (n := n) x
      (fun k hk => hd k (Nat.lt_succ_of_le hk) t ht)).const_sub (f x)⟩

abbrev MovingCenterErrorDerivative := @p058_l27

def adjusted (f : ℝ → ℝ) (n : ℕ) (c x z : ℝ) :=
  residualN f n z x - (residualN f n c x / (x - c) ^ (n + 1)) * (x - z) ^ (n + 1)

theorem p058_l34 (hd : HasOrders f (n + 1) (Ioo a b)) (hc : c ∈ Ioo a b)
    (hx : x ∈ Ioo a b) (hne : c ≠ x) :
    adjusted f n c x c = 0 ∧ adjusted f n c x x = 0 ∧
    ∀ t ∈ Ioo a b, HasDerivAt (adjusted f n c x)
      ((residualN f n c x / (x - c) ^ (n + 1) * (n + 1 : ℝ) -
        iteratedDeriv (n + 1) f t / n !) * (x - t) ^ n) t := by
  have hg := p058_l27 hd hx
  refine ⟨by simp [adjusted, sub_ne_zero.mpr hne.symm], by simp [adjusted, hg.1], ?_⟩
  intro t ht
  have hp := (((hasDerivAt_id' t).const_sub x).pow (n + 1)).const_mul
    (residualN f n c x / (x - c) ^ (n + 1))
  apply ((hg.2 t ht).sub hp).congr_deriv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

abbrev TwoZerosForRolle := @p058_l34

lemma unorderedRolle {s : Set ℝ} (hs : uIcc c x ⊆ s) (hne : c ≠ x)
    {h h' : ℝ → ℝ} (he : h c = h x) (hd : ∀ t ∈ s, HasDerivAt h (h' t) t) :
    ∃ t ∈ uIoo c x, h' t = 0 := by
  have hcont : ContinuousOn h (uIcc c x) :=
    fun t ht => (hd t (hs ht)).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with h | h
  · rw [uIcc_of_lt h] at hs hcont
    rw [uIoo_of_lt h]
    exact exists_hasDerivAt_eq_zero h hcont he fun t ht => hd t (hs (Ioo_subset_Icc_self ht))
  · rw [uIcc_of_gt h] at hs hcont
    rw [uIoo_of_gt h]
    exact exists_hasDerivAt_eq_zero h hcont he.symm fun t ht => hd t (hs (Ioo_subset_Icc_self ht))

theorem p058_l40 (hd : HasOrders f (n + 1) (Ioo a b)) (hc : c ∈ Ioo a b)
    (hx : x ∈ Ioo a b) (hne : c ≠ x) :
    ∃ t ∈ uIoo c x, residualN f n c x =
      TaylorCoefficient f (n + 1) t * (x - c) ^ (n + 1) := by
  obtain ⟨hl, hr, hh⟩ := p058_l34 hd hc hx hne
  obtain ⟨t, ht, he⟩ := unorderedRolle (ordConnected_Ioo.uIcc_subset hc hx) hne
    (hl.trans hr.symm) hh
  have htx : x - t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    subst t
    simp at ht
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero n htx))
  refine ⟨t, ht, ?_⟩
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have he' := (eq_div_iff hn).mpr h
  unfold TaylorCoefficient p057_l41
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div_swap]
  exact (div_eq_iff (pow_ne_zero (n + 1) (sub_ne_zero.mpr hne.symm))).mp he'

abbrev LagrangeRemainderStrictlyBetween := @p058_l40

theorem theorem_4_41 (hd : HasOrders f (n + 1) (Ioo a b)) (hc : c ∈ Ioo a b)
    (hx : x ∈ Ioo a b) :
    ∃ ξ ∈ uIcc c x, (c ≠ x → ξ ∈ uIoo c x) ∧
      f x = jet f n c x + iteratedDeriv (n + 1) f ξ / (n + 1)! * (x - c) ^ (n + 1) := by
  by_cases h : c = x
  · subst x
    exact ⟨c, left_mem_uIcc, by simp, by simp [jet_self]⟩
  obtain ⟨ξ, hξ, he⟩ := p058_l40 hd hc hx h
  exact ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, fun _ => hξ, (p058_l09 f n c x).trans
    (congrArg (jet f n c x + ·) he)⟩

abbrev TaylorWithLagrangeRemainder := @theorem_4_41

theorem p058_l13 (hd : DifferentiableOn ℝ f (Ioo a b)) (hc : c ∈ Ioo a b)
    (hx : x ∈ Ioo a b) (hne : c ≠ x) :
    ∃ ξ ∈ uIoo c x, deriv f ξ = (f x - f c) / (x - c) := by
  have h : HasOrders f (0 + 1) (Ioo a b) := by
    intro k hk t ht
    have : k = 0 := by omega
    simpa [this] using (hd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨ξ, hξ, he⟩ := p058_l40 h hc hx hne
  refine ⟨ξ, hξ, (eq_div_iff (sub_ne_zero.mpr hne.symm)).mpr ?_⟩
  simpa [residualN, jet_zero, TaylorCoefficient, p057_l41] using he.symm

abbrev ZerothOrderMeanValue := @p058_l13

theorem p059_l03 (hd : HasOrders f (n + 1) (Ioo a b)) (hc : c ∈ Ioo a b)
    (hx : x ∈ Ioo a b) (hne : c ≠ x) :
    ∃ ξ ∈ uIoo c x, residualN f (n + 1) c x =
      (TaylorCoefficient f (n + 1) ξ - TaylorCoefficient f (n + 1) c) * (x - c) ^ (n + 1) := by
  obtain ⟨ξ, hξ, he⟩ := p058_l40 hd hc hx hne
  refine ⟨ξ, hξ, ?_⟩
  unfold residualN at he ⊢
  rw [jet_succ, sub_mul, ← he]
  ring

abbrev RemainderVersusNextCoefficient := @p059_l03

end Hunter.AnIntroductionToRealAnalysis.Chapter04
