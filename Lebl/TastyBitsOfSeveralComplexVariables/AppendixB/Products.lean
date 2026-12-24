import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Complex
open scoped Topology

-- Sequence entry 0 represents the book's first entry. Ordinary convergence
-- uses initial segments, not the filter over all finite subsets.
def p214_l41 (a : ℕ → ℂ) :=
  ∃ w : ℂ, Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + a k)) atTop (𝓝 w)
abbrev ProductConverges := p214_l41

def p214_l44 (a : ℕ → ℂ) :=
  ∃ r : ℝ, Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + ‖a k‖)) atTop (𝓝 r)
abbrev AbsoluteProduct := p214_l44

theorem p214_l46 (a : ℕ → ℂ) : AbsoluteProduct a ↔ Summable (fun k => ‖a k‖) := by
  constructor
  · rintro ⟨r,t⟩
    have le (n : ℕ) : 1 + ∑ k ∈ Finset.range n, ‖a k‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a k‖) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.prod_range_succ]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
        have m : 0 ≤ (∑ k ∈ Finset.range n, ‖a k‖) * ‖a n‖ := by positivity
        linarith
    obtain ⟨M,b⟩ := t.bddAbove_range
    exact summable_of_sum_range_le (fun _ => norm_nonneg _) fun n =>
      (le_add_of_nonneg_left zero_le_one).trans ((le n).trans (b (mem_range_self n)))
  intro t
  exact ⟨_,(Real.multipliable_one_add_of_summable t).hasProd.tendsto_prod_nat⟩
abbrev AbsoluteProductCriterion := p214_l46

theorem p214_l46_converges {a : ℕ → ℂ} (h : AbsoluteProduct a) : ProductConverges a :=
  ⟨_,(multipliable_one_add_of_summable ((p214_l46 _).mp h)).hasProd.tendsto_prod_nat⟩
abbrev AbsoluteImpliesProductConvergence := @p214_l46_converges

def p215_l02 (m : ℕ) (z : ℂ) :=
  (1-z) * exp (∑ j ∈ Finset.range m, z^(j+1) / ((j+1:ℕ):ℂ))
abbrev PrimaryFactor := p215_l02

theorem p215_l03 (z : ℂ) : PrimaryFactor 0 z = 1-z := by simp [PrimaryFactor,p215_l02]
abbrev PrimaryFactorZero := p215_l03

theorem p215_l11 (m : ℕ) {a : ℂ} (h : a ≠ 0) :
    Differentiable ℂ (fun z => PrimaryFactor m (z/a)) ∧
    analyticOrderAt (fun z => PrimaryFactor m (z/a)) a = 1 := by
  let g (z : ℂ) := exp (∑ j ∈ Finset.range m, (z/a)^(j+1) / ((j+1:ℕ):ℂ))
  have d : Differentiable ℂ g := by unfold g; fun_prop
  have l : Differentiable ℂ (fun z => PrimaryFactor m (z/a)) :=
    (differentiable_const _ |>.sub (differentiable_id.div_const a)).mul d
  refine ⟨l,(l.analyticAt a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [PrimaryFactor,p215_l02,div_self h]) ?_⟩
  have t := ((((hasDerivAt_id' a).div_const a).const_sub 1).mul (d a).hasDerivAt).deriv
  change deriv (fun z => (1-z/a)*g z) a ≠ 0
  erw [t]
  simp [div_self h,h,g,exp_ne_zero]
abbrev SimplePrimaryZero := @p215_l11

private lemma increasingExponents (a : ℕ → ℂ) (t : Tendsto (fun k => ‖a k‖) atTop atTop) :
    ∀ r : ℝ, 0 < r → Summable (fun k => ‖(r:ℂ) / a k‖^(1 + k)) := by
  intro r h
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [t.eventually (eventually_gt_atTop (2*r))] with k hk
  have b : ‖(r:ℂ)/a k‖ ≤ 1/2 := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_iff₀ (by linarith : 0 < ‖a k‖)]
    linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) b _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp))

theorem p215_l30 (a : ℕ → ℂ) (t : Tendsto (fun k => ‖a k‖) atTop atTop) :
    ∃ p : ℕ → ℕ, ∀ r : ℝ, 0 < r → Summable (fun k => ‖(r:ℂ) / a k‖^(1 + p k)) :=
  ⟨id,increasingExponents a t⟩
abbrev ChooseConvergenceExponents := p215_l30

namespace Factorization
open Metric

-- Each occurrence contributes one to the analytic order. Stabilization
-- of these counts rules out an infinite repetition of a single zero.
def occurrences (a : ℕ → ℂ) (z : ℂ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if a k = z then 1 else 0

def listsZeros (a : ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ k, a k ≠ 0 ∧ f (a k) = 0) ∧
  ∀ z : ℂ, z ≠ 0 → ∃ d : ℕ, analyticOrderAt f z = d ∧
    ∀ᶠ N in atTop, occurrences a z N = d

variable {f : ℂ → ℂ} {a : ℕ → ℂ} {m : ℕ}

private lemma stops (listed : listsZeros a f) (z : ℂ) :
    ∀ᶠ k in atTop, a k ≠ z := by
  by_cases zero : z = 0
  · subst z; exact Eventually.of_forall fun k => (listed.1 k).1
  obtain ⟨d,_,endCount⟩ := listed.2 z zero
  filter_upwards [endCount,(tendsto_add_atTop_nat 1).eventually endCount] with k atK after
  intro eq
  change occurrences a z (k+1) = d at after
  rw [occurrences,Finset.sum_range_succ,if_pos eq] at after
  unfold occurrences at atK
  omega

private lemma escapes (entire : Differentiable ℂ f) (order : analyticOrderAt f 0 = m)
    (listed : listsZeros a f) : Tendsto (fun k => ‖a k‖) atTop atTop := by
  have hol : AnalyticOnNhd ℂ f univ := fun z _ => entire.analyticAt z
  have notZero : ¬ EqOn f 0 univ := by
    intro all
    have infinite : analyticOrderAt f 0 = ⊤ :=
      analyticOrderAt_eq_top.mpr (Eventually.of_forall fun z => all (mem_univ z))
    simp [order] at infinite
  have sparse := (hol.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left notZero
  refine tendsto_atTop.2 fun r => ?_
  let K := closedBall (0 : ℂ) r
  have finite := (isCompact_closedBall (0 : ℂ) r).finite_sdiff_of_mem_codiscreteWithin
    (show {z | f z ≠ 0} ∈ codiscreteWithin K from
      codiscreteWithin_mono (subset_univ K) sparse)
  filter_upwards [eventually_all_finite (p := fun z k => a k ≠ z) finite |>.mpr (fun z _ => stops listed z)] with k avoid
  by_contra! small
  exact avoid (a k) ⟨mem_closedBall_zero_iff.mpr small.le,fun nz => nz (listed.1 k).2⟩ rfl

-- Cancelling the first n Taylor terms of log(1-z) leaves only a
-- geometric tail on the half-disc.
private lemma estimate (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖PrimaryFactor n z - 1‖ ≤ 2 * (1/2 : ℝ)^n := by
  have cancel : logTaylor (n+1) (-z) =
      -(∑ j ∈ Finset.range n, z^(j+1) / ((j+1:ℕ):ℂ)) := by
    induction n with
    | zero => simp [logTaylor]
    | succ n ih =>
      rw [logTaylor_succ,Pi.add_apply,ih,Finset.sum_range_succ]
      rw [pow_succ (-1 : ℂ) (n+1),mul_right_comm,← mul_pow]
      simp [neg_div,add_comm]
  have small : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  let R := log (1 + -z) - logTaylor (n+1) (-z)
  have bound : ‖R‖ ≤ (1/2 : ℝ)^n := by
    refine (norm_log_sub_logTaylor_le n small).trans ?_
    rw [norm_neg]
    calc
      _ ≤ ‖z‖ ^ (n+1) * (1 - ‖z‖)⁻¹ :=
        div_le_self (mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))) (by simp)
      _ ≤ (1/2 : ℝ)^(n+1) * (1-(1/2 : ℝ))⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
          (inv_anti₀ (by norm_num) (by linarith)) (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have eq : PrimaryFactor n z = exp R := by
    unfold PrimaryFactor p215_l02 R
    rw [cancel,sub_neg_eq_add,exp_add,exp_log (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one small)),
      ← sub_eq_add_neg]
  rw [eq]
  exact (norm_exp_sub_one_le (bound.trans (pow_le_one₀ (by norm_num) (by norm_num)))).trans
    (mul_le_mul_of_nonneg_left bound (by norm_num))

def factor (a : ℕ → ℂ) (i : ℕ) (z : ℂ) := PrimaryFactor i (z / a i)

def tail (a : ℕ → ℂ) (N : ℕ) (z : ℂ) := ∏' i, factor a (i+N) z

private lemma geometric : Summable (fun k : ℕ => 2 * (1/2 : ℝ)^k) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2

private lemma majorant (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    (N : ℕ) {K : Set ℂ} (compact : IsCompact K) :
    ∀ᶠ i in atTop, ∀ z ∈ K, ‖factor a (i+N) z - 1‖ ≤ 2 * (1/2 : ℝ)^i := by
  obtain ⟨B,b⟩ := compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  filter_upwards [(escape.comp (tendsto_add_atTop_nat N)).eventually
    (eventually_gt_atTop (2 * |B|))] with i hi
  change 2 * |B| < ‖a (i+N)‖ at hi
  intro z hz
  have small : ‖z / a (i+N)‖ ≤ 1/2 := by
    have bound : ‖z‖ ≤ B := b z hz
    rw [norm_div,div_le_iff₀ (by linarith [abs_nonneg B] : 0 < ‖a (i+N)‖)]
    linarith [le_abs_self B]
  exact (estimate (i+N) small).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num))

private lemma summable (escape : Tendsto (fun k => ‖a k‖) atTop atTop) (N : ℕ) (z : ℂ) :
    Summable (fun i => ‖factor a (i+N) z - 1‖) := by
  apply Summable.of_norm_bounded_eventually_nat geometric
  filter_upwards [majorant escape N (isCompact_singleton (x := z))] with i bound
  rw [norm_norm]
  exact bound z rfl

private lemma uniform (nz : ∀ i, a i ≠ 0) (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    (N : ℕ) {K : Set ℂ} (compact : IsCompact K) :
    HasProdUniformlyOn (fun i => factor a (i+N)) (tail a N) K := by
  have proof := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun i z => factor a (i+N) z - 1) compact geometric (majorant escape N compact)
    (fun i => (((p215_l11 (i+N) (nz (i+N))).1.continuous).sub continuous_const).continuousOn)
  simpa using! proof

private lemma entireTail (nz : ∀ i, a i ≠ 0) (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    (N : ℕ) : Differentiable ℂ (tail a N) := by
  have convergence : HasProdLocallyUniformlyOn (fun i => factor a (i+N)) (tail a N) univ :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ k => uniform nz escape N k
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at convergence
  apply differentiableOn_univ.mp
  apply convergence.differentiableOn _ isOpen_univ
  filter_upwards with s
  exact (Differentiable.fun_finsetProd (f := fun i => factor a (i+N))
    (fun i _ => (p215_l11 _ (nz (i+N))).1)).differentiableOn

private lemma nonzeroFactor {i : ℕ} {z : ℂ} (nz : a i ≠ 0) (ne : a i ≠ z) :
    factor a i z ≠ 0 := by
  apply mul_ne_zero _ (exp_ne_zero _)
  apply sub_ne_zero.mpr
  intro eq
  exact ne ((div_eq_one_iff_eq nz).mp eq.symm).symm

private lemma nonzeroTail (nz : ∀ i, a i ≠ 0) (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    (N : ℕ) (z : ℂ) (avoid : ∀ i ≥ N, a i ≠ z) : tail a N z ≠ 0 := by
  have good (i : ℕ) : 1 + (factor a (i+N) z - 1) ≠ 0 := by
    simpa using nonzeroFactor (nz (i+N)) (avoid _ (by omega))
  simpa [tail] using! tprod_one_add_ne_zero_of_summable good (summable escape N z)

private lemma finiteOrder (nz : ∀ i, a i ≠ 0) (z : ℂ) (N : ℕ) :
    analyticOrderAt (∏ i ∈ Finset.range N, factor a i) z = occurrences a z N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,occurrences,Finset.sum_empty,Nat.cast_zero]
    exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
  | succ N ih =>
    have finite : Differentiable ℂ (∏ i ∈ Finset.range N, factor a i) :=
      Differentiable.finsetProd fun i _ => (p215_l11 _ (nz i)).1
    have last : Differentiable ℂ (factor a N) := (p215_l11 _ (nz N)).1
    rw [Finset.prod_range_succ,analyticOrderAt_mul (finite.analyticAt z) (last.analyticAt z),
      ih,occurrences,occurrences,Finset.sum_range_succ,Nat.cast_add]
    by_cases eq : a N = z
    · subst z
      rw [if_pos rfl,Nat.cast_one]
      exact congrArg (_ + ·) (p215_l11 N (nz N)).2
    · rw [if_neg eq,Nat.cast_zero,
        (last.analyticAt z).analyticOrderAt_eq_zero.mpr (nonzeroFactor (nz N) eq)]

-- Beyond the last occurrence of z all factors are nonzero there.
-- Absolute convergence keeps the infinite tail nonzero as well.
private lemma sameZeros (nz : ∀ i, a i ≠ 0) (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    (z : ℂ) (d : ℕ) (count : ∀ᶠ N in atTop, occurrences a z N = d)
    (stop : ∀ᶠ i in atTop, a i ≠ z) : analyticOrderAt (tail a 0) z = d := by
  obtain ⟨M,avoid⟩ := eventually_atTop.1 stop
  obtain ⟨N,hn,eq⟩ := ((eventually_ge_atTop M).and count).exists
  have split : tail a 0 = (∏ i ∈ Finset.range N, factor a i) * tail a N := by
    funext w
    have mult : Multipliable (fun i => factor a (i+N) w) :=
      ((uniform nz escape N (isCompact_singleton (x := w))).hasProd (mem_singleton w)).multipliable
    simpa [tail,Finset.prod_apply] using
      (Multipliable.prod_mul_tprod_nat_mul' (f := fun i => factor a i w) (k := N) mult).symm
  have finite : Differentiable ℂ (∏ i ∈ Finset.range N, factor a i) :=
    Differentiable.finsetProd fun i _ => (p215_l11 _ (nz i)).1
  have last := (entireTail nz escape N).analyticAt z
  rw [split,analyticOrderAt_mul (finite.analyticAt z) last,finiteOrder nz z N,eq,
    last.analyticOrderAt_eq_zero.mpr (nonzeroTail nz escape N z (fun i hi => avoid i (hn.trans hi))),
    add_zero]

-- At a common zero remove the same power upstairs and downstairs.
-- The punctured limit defines one global quotient without choosing
-- compatible neighborhoods.
private lemma quotient {P : ℂ → ℂ} (df : Differentiable ℂ f) (dp : Differentiable ℂ P)
    (same : ∀ z : ℂ, ∃ d : ℕ, analyticOrderAt f z = d ∧ analyticOrderAt P z = d) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = P z * exp (g z) := by
  let Q (z : ℂ) := limUnder (𝓝[≠] z) (fun w => f w / P w)
  have localData (z : ℂ) : DifferentiableAt ℂ Q z ∧ Q z ≠ 0 ∧ f z = P z * Q z := by
    obtain ⟨d,fd,pd⟩ := same z
    obtain ⟨u,hu,un,fu⟩ := (df.analyticAt z).analyticOrderAt_eq_natCast.mp fd
    obtain ⟨v,hv,vn,pv⟩ := (dp.analyticAt z).analyticOrderAt_eq_natCast.mp pd
    have near : Q =ᶠ[𝓝 z] fun w => u w / v w := by
      filter_upwards [hu.eventually_analyticAt,hv.eventually_analyticAt,
        hv.continuousAt.eventually_ne vn,eventually_eventually_nhds.mpr fu,
        eventually_eventually_nhds.mpr pv] with w du dv value numerator denominator
      have avoid : ∀ᶠ t in 𝓝[≠] w, t ≠ z := by
        by_cases eq : w = z
        · subst w; exact self_mem_nhdsWithin
        · exact (eventually_ne_nhds eq).filter_mono nhdsWithin_le_nhds
      apply Tendsto.limUnder_eq
      refine ((du.continuousAt.div dv.continuousAt value).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [avoid,numerator.filter_mono nhdsWithin_le_nhds,
        denominator.filter_mono nhdsWithin_le_nhds]
        with t ne he hk
      rw [Pi.div_apply,he,hk,smul_eq_mul,smul_eq_mul,
        mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr ne))]
    refine ⟨(hu.differentiableAt.div hv.differentiableAt vn).congr_of_eventuallyEq near,?_,?_⟩
    · rw [near.eq_of_nhds]
      exact div_ne_zero un vn
    · rw [near.eq_of_nhds,fu.self_of_nhds,pv.self_of_nhds,smul_eq_mul,smul_eq_mul]
      field_simp
  have sc : IsSimplyConnected (univ : Set ℂ) := by
    haveI := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨g,dg,eq⟩ := theorem_B_16 isOpen_univ sc
    (show Differentiable ℂ Q from fun z => (localData z).1).differentiableOn
    (fun z _ => (localData z).2.1)
  refine ⟨g,differentiableOn_univ.mp dg,fun z => ?_⟩
  exact (localData z).2.2.trans (congrArg (P z * ·) (eq (mem_univ z)).symm)

private lemma divisor (entire : Differentiable ℂ f) (order : analyticOrderAt f 0 = m)
    (listed : listsZeros a f) (escape : Tendsto (fun k => ‖a k‖) atTop atTop) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = z^m * exp (g z) * tail a 0 z := by
  have nz (i) := (listed.1 i).1
  let P := (id : ℂ → ℂ)^m * tail a 0
  have diff : Differentiable ℂ P := (differentiable_id.pow m).mul (entireTail nz escape 0)
  have matching (z) : ∃ d : ℕ, analyticOrderAt f z = d ∧ analyticOrderAt P z = d := by
    unfold P
    rw [analyticOrderAt_mul (analyticAt_id.pow m) ((entireTail nz escape 0).analyticAt z),
      analyticOrderAt_pow analyticAt_id]
    by_cases zero : z = 0
    · subst z
      have value := nonzeroTail nz escape 0 0 (fun i _ => nz i)
      have unit := ((entireTail nz escape 0).analyticAt 0).analyticOrderAt_eq_zero.mpr value
      exact ⟨m,order,by simp [unit]⟩
    obtain ⟨d,fd,count⟩ := listed.2 z zero
    refine ⟨d,fd,?_⟩
    rw [analyticAt_id.analyticOrderAt_eq_zero.mpr (show id z ≠ 0 from zero),
        sameZeros nz escape z d count (stops listed z),smul_zero,zero_add]
  obtain ⟨g,hg,eq⟩ := quotient entire diff matching
  refine ⟨g,hg,fun z => ?_⟩
  rw [eq]
  exact mul_right_comm (z^m) (tail a 0 z) (exp (g z))

private lemma absoluteUniform (nz : ∀ i, a i ≠ 0) (escape : Tendsto (fun k => ‖a k‖) atTop atTop)
    {K : Set ℂ} (compact : IsCompact K) :
    HasProdUniformlyOn (fun i z => 1 + ‖factor a i z - 1‖)
      (fun z => ∏' i, (1 + ‖factor a i z - 1‖)) K := by
  apply Summable.hasProdUniformlyOn_nat_one_add (f := fun i z => ‖factor a i z - 1‖) compact geometric
  · filter_upwards [majorant escape 0 compact] with i bound
    exact fun z hz => by rw [norm_norm]; exact bound z hz
  · intro i
    exact (((p215_l11 i (nz i)).1.continuous.sub continuous_const).norm).continuousOn

end Factorization

open Factorization in
theorem theorem_B_37 {a : ℕ → ℂ} {m : ℕ} {f : ℂ → ℂ}
    (entire : Differentiable ℂ f) (order : analyticOrderAt f 0 = m)
    (listed : listsZeros a f) :
    ∃ (g : ℂ → ℂ) (p : ℕ → ℕ), Differentiable ℂ g ∧
      (∀ r : ℝ, 0 < r → Summable (fun k => ‖(r:ℂ) / a k‖^(1 + p k))) ∧
      (∀ z, f z = z^m * exp (g z) * ∏' k, PrimaryFactor (p k) (z / a k)) ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun N z => ∏ k ∈ Finset.range N, PrimaryFactor (p k) (z / a k))
          (fun z => ∏' k, PrimaryFactor (p k) (z / a k)) atTop K ∧
        TendstoUniformlyOn (fun N z => ∏ k ∈ Finset.range N, (1 + ‖PrimaryFactor (p k) (z / a k) - 1‖))
          (fun z => ∏' k, (1 + ‖PrimaryFactor (p k) (z / a k) - 1‖)) atTop K := by
  have escape := escapes entire order listed
  have nz (i) := (listed.1 i).1
  obtain ⟨g,hg,eq⟩ := divisor entire order listed escape
  refine ⟨g,id,hg,increasingExponents a escape,eq,fun K compact => ?_⟩
  exact ⟨(uniform nz escape 0 compact).tendstoUniformlyOn_finsetRange,
    (absoluteUniform nz escape compact).tendstoUniformlyOn_finsetRange⟩
abbrev WeierstrassFactorization := @theorem_B_37

namespace Prescribed
open Metric

variable {U S : Set ℂ} {a : ℂ}

-- A point with an exterior point within unit distance is treated
-- by inversion about its nearest exterior point. Far from the
-- boundary the ordinary linear argument is enough.
private structure Argument (U : Set ℂ) (a : ℂ) where
  value : ℂ → ℂ
  hol : AnalyticOnNhd ℂ value U
  unit : ℂ → ℂ
  reg : AnalyticOnNhd ℂ unit U
  nz : ∀ z ∈ U, unit z ≠ 0
  identity : ∀ z ∈ U, 1 - value z = (z-a) * unit z
  control : ∀ z ∈ U, ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ b ∉ U, r ≤ dist z b) →
    1/2 < ‖value z‖ → ‖a‖ ≤ 2*‖z‖+3 ∧ ∀ b ∉ U, r/2 ≤ dist a b

private lemma argument (op : IsOpen U) (mem : a ∈ U) : Nonempty (Argument U a) := by
  by_cases near : ∃ c ∉ U, dist a c ≤ 1
  · obtain ⟨c,out,distC⟩ := near
    obtain ⟨b,hb,eq⟩ := op.isClosed_compl.exists_infDist_eq_dist ⟨c,out⟩ a
    have minDist (d) (hd : d ∉ U) : dist a b ≤ dist a d :=
      by rw [← eq]; exact infDist_le_dist_of_mem hd
    have short := (minDist c out).trans distC
    have nonzero (x) (hx : x ∈ U) : x-b ≠ 0 :=
      sub_ne_zero.mpr (fun h => hb (h ▸ hx))
    refine ⟨⟨fun z => (a-b)/(z-b),fun z hz =>
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) (nonzero z hz),
      fun z => (z-b)⁻¹,fun z hz => (analyticAt_id.sub analyticAt_const).inv (nonzero z hz),
      fun z hz => inv_ne_zero (nonzero z hz),?_,?_⟩⟩
    · intro z hz
      have := nonzero z hz
      field_simp
      ring
    intro z hz r pos small away large
    rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr (nonzero z hz)),
      ← dist_eq_norm,← dist_eq_norm] at large
    refine ⟨?_,fun d hd => le_trans ?_ (minDist d hd)⟩
    · have along := dist_triangle a z 0
      rw [dist_zero_right,dist_zero_right] at along
      linarith [dist_triangle_right a z b,norm_nonneg z]
    · linarith [away b hb]
  push Not at near
  by_cases zero : a = 0
  · subst a
    refine ⟨⟨fun z => 1-z,fun z _ => analyticAt_const.sub analyticAt_id,
      fun _ => 1,fun _ _ => analyticAt_const,fun _ _ => one_ne_zero,
      fun z _ => by ring,?_⟩⟩
    intro z _ r _ small _ _
    exact ⟨by rw [norm_zero]; positivity,fun b hb => by linarith [near b hb]⟩
  refine ⟨⟨fun z => z/a,fun z _ => analyticAt_id.div analyticAt_const zero,
    fun _ => -(a⁻¹),fun _ _ => analyticAt_const,fun _ _ => neg_ne_zero.mpr (inv_ne_zero zero),
    fun z _ => by field_simp; ring,?_⟩⟩
  intro z _ r _ small _ large
  rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr zero)] at large
  exact ⟨by linarith,fun b hb => by linarith [near b hb]⟩

private lemma smallOnCompact (op : IsOpen U)
    (isolated : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ S)
    (arg : ∀ a : S, Argument U a) {K : Set ℂ} (sub : K ⊆ U) (compact : IsCompact K) :
    ∀ᶠ a in cofinite, ∀ z ∈ K, ‖(arg a).value z‖ ≤ 1/2 := by
  obtain ⟨R,bound⟩ := compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨δ,pos,thick⟩ := compact.exists_cthickening_subset_open op sub
  let r := min δ 1
  have rp : 0 < r := lt_min pos one_pos
  have away (z) (hz : z ∈ K) (b) (hb : b ∉ U) : r ≤ dist z b := by
    by_contra! near
    exact hb (thick (closedBall_subset_cthickening hz δ
      (mem_closedBall.mpr (by rw [dist_comm]; exact near.le.trans (min_le_left _ _)))))
  let C := closedBall (0 : ℂ) (2*R+3) ∩ {x | ∀ b ∉ U, r/2 ≤ dist x b}
  have closed : IsClosed {x : ℂ | ∀ b ∉ U, r/2 ≤ dist x b} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have k : IsCompact C := (isCompact_closedBall _ _).inter_right closed
  have inside : C ⊆ U := by
    intro x hx
    by_contra bad
    have := hx.2 x bad
    rw [dist_self] at this
    linarith
  have sparse : Sᶜ ∈ codiscreteWithin C := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro x hx
    exact mem_of_superset (isolated x (inside hx)) subset_union_left
  have finite := k.finite_sdiff_of_mem_codiscreteWithin sparse
  have avoid : ∀ᶠ a : S in cofinite, (a : ℂ) ∉ C := by
    apply (finite.preimage (show Set.InjOn (Subtype.val : S → ℂ) _ from
      Subtype.val_injective.injOn)).eventually_cofinite_notMem.mono
    exact fun a h t => h ⟨t,fun outside => outside a.property⟩
  filter_upwards [avoid] with a free
  intro z hz
  by_contra! large
  obtain ⟨size,gap⟩ := (arg a).control z (sub hz) r rp (min_le_right _ _) (away z hz) large
  have : ‖z‖ ≤ R := bound z hz
  exact free ⟨mem_closedBall_zero_iff.mpr (by linarith),gap⟩

-- For a prescribed multiplicity, continuity of the power at 1
-- lets us pick the genus high enough to meet any error budget.
private lemma genus (d i : ℕ) : ∃ n : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1/2 →
    ‖PrimaryFactor n w ^ d - 1‖ ≤ (1/2 : ℝ)^i := by
  have close : ∀ᶠ z : ℂ in 𝓝 1, ‖z^d - 1‖ ≤ (1/2 : ℝ)^i :=
    (show Continuous (fun z : ℂ => ‖z^d - 1‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simp))
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp close
  have lim : Tendsto (fun n : ℕ => 2 * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  exact ⟨n,fun w hw => small (mem_ball_iff_norm.mpr ((Factorization.estimate n hw).trans_lt hn))⟩

private lemma product (op : IsOpen U) {h : S → ℂ → ℂ}
    (reg : ∀ a, AnalyticOnNhd ℂ (h a) U) {budget : S → ℝ} (sum : Summable budget)
    (bounds : ∀ K ⊆ U, IsCompact K → ∀ᶠ a in cofinite,
      ∀ z ∈ K, ‖h a z - 1‖ ≤ budget a) :
    AnalyticOnNhd ℂ (fun z => ∏' a, h a z) U ∧
    ∀ z ∈ U, Multipliable (fun a => h a z) ∧
      ((∀ a, h a z ≠ 0) → ∏' a, h a z ≠ 0) := by
  have uniform (K) (sub : K ⊆ U) (c : IsCompact K) :
      HasProdUniformlyOn h (fun z => ∏' a, h a z) K := by
    have test := Summable.hasProdUniformlyOn_one_add
      (f := fun i z => h i z - 1) c sum (bounds K sub c)
      (fun i => ((reg i).continuousOn.mono sub).sub continuousOn_const)
    simpa using! test
  constructor
  · have conv := hasProdLocallyUniformlyOn_of_forall_compact op uniform
    rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at conv
    apply DifferentiableOn.analyticOnNhd _ op
    apply conv.differentiableOn _ op
    filter_upwards with s
    exact DifferentiableOn.fun_finsetProd (f := h) fun i _ => (reg i).differentiableOn
  intro z hz
  refine ⟨((uniform {z} (singleton_subset_iff.mpr hz) isCompact_singleton).hasProd
    (mem_singleton z)).multipliable,fun nz => ?_⟩
  have small : Summable (fun a => ‖h a z - 1‖) := by
    apply sum.of_norm_bounded_eventually
    filter_upwards [bounds {z} (singleton_subset_iff.mpr hz) isCompact_singleton] with a bound
    rw [norm_norm]
    exact bound z rfl
  have good (a) : 1 + (h a z - 1) ≠ 0 := by simpa using nz a
  simpa using! tprod_one_add_ne_zero_of_summable good small

private lemma primary (op : IsOpen U) (mem : a ∈ U) (arg : Argument U a) (n d : ℕ) :
    let F (z : ℂ) := PrimaryFactor n (arg.value z) ^ d
    AnalyticOnNhd ℂ F U ∧ analyticOrderAt F a = d ∧ ∀ z ∈ U, z ≠ a → F z ≠ 0 := by
  let E (w : ℂ) := exp (∑ j ∈ Finset.range n, w^(j+1) / ((j+1:ℕ):ℂ))
  have dE : Differentiable ℂ E := by unfold E; fun_prop
  let G (z : ℂ) := PrimaryFactor n (arg.value z)
  have reg : AnalyticOnNhd ℂ G U := fun z hz =>
    (analyticAt_const.sub (arg.hol z hz)).mul ((dE.analyticAt _).comp (arg.hol z hz))
  have order : analyticOrderAt G a = (1:ℕ) := by
    apply (reg a mem).analyticOrderAt_eq_natCast.mpr
    refine ⟨fun z => arg.unit z * E (arg.value z),
      (arg.reg a mem).mul ((dE.analyticAt _).comp (arg.hol a mem)),
      mul_ne_zero (arg.nz _ mem) (exp_ne_zero _),?_⟩
    filter_upwards [op.mem_nhds mem] with z hz
    change (1 - arg.value z) * E (arg.value z) = _
    rw [arg.identity z hz,mul_assoc,smul_eq_mul,pow_one]
  refine ⟨fun z hz => (reg z hz).pow d,?_,fun z hz ne => ?_⟩
  · change analyticOrderAt (G ^ d) a = _
    rw [analyticOrderAt_pow (reg a mem),order]
    simp
  · apply pow_ne_zero
    apply mul_ne_zero _ (exp_ne_zero _)
    rw [arg.identity z hz]
    exact mul_ne_zero (sub_ne_zero.mpr ne) (arg.nz z hz)

-- Separate the factor at any prescribed point. Replacing it by 1
-- leaves an analytic product which is nonzero at that point.
private lemma build (op : IsOpen U) (sub : S ⊆ U) (count : S.Countable)
    (isolated : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ S) (d : ℂ → ℕ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
      (∀ a ∈ S, analyticOrderAt f a = d a) ∧ ∀ z ∈ U, z ∉ S → f z ≠ 0 := by
  classical
  haveI : Countable S := count.to_subtype
  obtain ⟨number,injective⟩ := exists_injective_nat S
  let budget (a : S) := (1/2 : ℝ)^(number a)
  have sum : Summable budget := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective injective
  let arg (a : S) := Classical.choice (argument op (sub a.property))
  choose n close using fun a : S => genus (d a) (number a)
  let h (a : S) (z : ℂ) := PrimaryFactor (n a) ((arg a).value z) ^ d a
  have facts (a : S) := primary op (sub a.property) (arg a) (n a) (d a)
  have reg (a) : AnalyticOnNhd ℂ (h a) U := (facts a).1
  have bounds (K) (ku : K ⊆ U) (k : IsCompact K) :
      ∀ᶠ a in cofinite, ∀ z ∈ K, ‖h a z - 1‖ ≤ budget a := by
    filter_upwards [smallOnCompact op isolated arg ku k] with a near
    exact fun z hz => close a _ (near z hz)
  obtain ⟨hol,good⟩ := product op reg sum bounds
  refine ⟨_,hol,?_,fun z hz outside => (good z hz).2 (fun a =>
    (facts a).2.2 z hz (fun eq => outside (eq.symm ▸ a.property)))⟩
  intro x hx
  let b : S := ⟨x,hx⟩
  let skip (a : S) : ℂ → ℂ := if a = b then 1 else h a
  have skipReg (a) : AnalyticOnNhd ℂ (skip a) U := by
    unfold skip
    split
    · exact analyticOnNhd_const
    · exact reg a
  have skipBound (K) (ku : K ⊆ U) (k : IsCompact K) :
      ∀ᶠ a in cofinite, ∀ z ∈ K, ‖skip a z - 1‖ ≤ budget a := by
    filter_upwards [bounds K ku k,eventually_cofinite_ne b] with a bound ne
    rwa [show skip a = h a from if_neg ne]
  obtain ⟨analytic,remainder⟩ := product op skipReg sum skipBound
  let R (z : ℂ) := ∏' a, skip a z
  have nonzero : R x ≠ 0 := by
    apply (remainder x (sub hx)).2
    intro a
    by_cases ab : a = b
    · simp [skip,ab]
    rw [show skip a = h a from if_neg ab]
    exact (facts a).2.2 x (sub hx) (fun eq => ab (Subtype.ext eq.symm))
  have split : (fun z => ∏' a, h a z) =ᶠ[𝓝 x] h b * R := by
    filter_upwards [op.mem_nhds (sub hx)] with z hz
    have same : Function.update (fun a => h a z) b 1 = fun a => skip a z := by
      funext a
      by_cases ab : a = b <;> simp [skip,ab]
    have mult : Multipliable (Function.update (fun a => h a z) b 1) := by
      rw [same]
      exact (remainder z hz).1
    rw [Multipliable.tprod_eq_mul_tprod_ite' (f := fun a => h a z) b mult,Pi.mul_apply]
    congr 1
    apply tprod_congr
    intro a
    by_cases ab : a = b <;> simp [skip,ab]
  rw [analyticOrderAt_congr split,analyticOrderAt_mul (reg b x (sub hx)) (analytic x (sub hx)),
    (analytic x (sub hx)).analyticOrderAt_eq_zero.mpr nonzero,add_zero]
  exact (facts b).2.1

private lemma divideUnit {g h : ℂ → ℂ} (dg : AnalyticAt ℂ g a)
    (dh : AnalyticAt ℂ h a) (nz : h a ≠ 0) :
    analyticOrderAt (g / h) a = analyticOrderAt g a := by
  have unit := dh.inv nz
  rw [div_eq_mul_inv,analyticOrderAt_mul dg unit,
    unit.analyticOrderAt_eq_zero.mpr (inv_ne_zero nz),add_zero]

end Prescribed

open Prescribed in
theorem theorem_B_36 {U Z P : Set ℂ} (domain : Chapter00.p006_l08 U)
    (zeros : Z ⊆ U) (poles : P ⊆ U) (apart : Disjoint Z P)
    (countZ : Z.Countable) (countP : P.Countable)
    (discZ : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    (discP : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ P)
    (n m : ℂ → ℕ) (positiveZ : ∀ a ∈ Z, 0 < n a) (positiveP : ∀ b ∈ P, 0 < m b) :
    ∃ f : ℂ → ℂ, SphereMeromorphic U P f ∧ (∀ z ∈ U \ P, f z = 0 ↔ z ∈ Z) ∧
      (∀ a ∈ Z, analyticOrderAt f a = n a) ∧ (∀ b ∈ P, PoleOrder f b (m b)) := by
  obtain ⟨g,dg,orderG,nonzeroG⟩ := build domain.1 zeros countZ discZ n
  obtain ⟨h,dh,orderH,nonzeroH⟩ := build domain.1 poles countP discP m
  let f := g / h
  have regular (z) (hz : z ∈ U \ P) : AnalyticAt ℂ f z :=
    (dg z hz.1).div (dh z hz.1) (nonzeroH z hz.1 hz.2)
  have order (a) (ha : a ∈ Z) : analyticOrderAt f a = n a := by
    have nz := nonzeroH a (zeros ha) (Disjoint.notMem_of_mem_left apart ha)
    exact (divideUnit (dg a (zeros ha)) (dh a (zeros ha)) nz).trans (orderG a ha)
  have pole (b) (hb : b ∈ P) : Pole f b ∧ PoleOrder f b (m b) := by
    have nz := nonzeroG b (poles hb) (Disjoint.notMem_of_mem_right apart hb)
    have ratio : AnalyticAt ℂ (h / g) b := (dh b (poles hb)).div (dg b (poles hb)) nz
    have count := (divideUnit (dh b (poles hb)) (dg b (poles hb)) nz).trans (orderH b hb)
    have reciprocal := p210_l27 ratio (positiveP b hb) count
    have eq : (fun z => ((h / g) z)⁻¹) = f := by funext z; simp [f]
    rwa [eq] at reciprocal
  have finiteLocus : (U \ P).Nonempty := by
    obtain ⟨z,hz⟩ := domain.2.nonempty
    have stays : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds (domain.1.mem_nhds hz)
    obtain ⟨w,hw,out⟩ := (stays.and (discP z hz)).exists
    exact ⟨w,hw,out⟩
  have meromorphic := (p210_l39 domain.1 poles finiteLocus discP
    (fun z hz => (regular z hz).differentiableAt.differentiableWithinAt)
    (fun b hb => (pole b hb).1)).1
  refine ⟨f,meromorphic,fun z hz => ⟨?_,?_⟩,order,fun b hb => (pole b hb).2⟩
  · intro zero
    by_contra outside
    exact div_ne_zero (nonzeroG z hz.1 outside) (nonzeroH z hz.1 hz.2) zero
  · intro inside
    apply (regular z hz).analyticOrderAt_ne_zero.mp
    rw [order z inside]
    exact Nat.cast_ne_zero.mpr (positiveZ z inside).ne'
abbrev WeierstrassProduct := @theorem_B_36

structure PoleData where
  order : ℕ
  positive : 0 < order
  coeff : ℕ → ℂ
  leading : coeff order ≠ 0

def p215_l52 (a : ℂ) (p : PoleData) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 p.order, p.coeff n / (z-a)^n
abbrev PrescribedPrincipalPart := p215_l52

namespace MittagLeffler
open Metric Prescribed

variable {U S : Set ℂ} {a : ℂ}

-- Clearing the prescribed order leaves the leading coefficient
-- at the center. The remaining terms are an ordinary polynomial.
private def cleared (a : ℂ) (p : PoleData) (z : ℂ) :=
  ∑ j ∈ Finset.Icc 1 p.order, p.coeff j * (z-a)^(p.order-j)

private lemma clears (p : PoleData) {z : ℂ} (ne : z ≠ a) :
    (z-a)^p.order * PrescribedPrincipalPart a p z = cleared a p z := by
  unfold PrescribedPrincipalPart p215_l52 cleared
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pow_sub₀ _ (sub_ne_zero.mpr ne) (Finset.mem_Icc.mp hj).2]
  ring

private lemma leading (a : ℂ) (p : PoleData) : cleared a p a = p.coeff p.order := by
  unfold cleared
  rw [Finset.sum_eq_single_of_mem p.order (Finset.mem_Icc.mpr ⟨p.positive,le_rfl⟩)]
  · simp
  intro j hj ne
  have lt := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 ne
  simp [zero_pow (Nat.sub_pos_of_lt lt).ne']

private lemma isPole {f h : ℂ → ℂ} (p : PoleData) (hol : AnalyticAt ℂ h a)
    (principal : ∀ᶠ z in 𝓝[≠] a, f z = PrescribedPrincipalPart a p z + h z) :
    Pole f a ∧ PoleOrder f a p.order := by
  let g (z : ℂ) := cleared a p z + (z-a)^p.order * h z
  have polynomial : Differentiable ℂ (cleared a p) := by unfold cleared; fun_prop
  have dg : AnalyticAt ℂ g a := (polynomial.analyticAt a).add
    (((analyticAt_id.sub analyticAt_const).pow p.order).mul hol)
  have nz : g a ≠ 0 := by simpa [g,leading,zero_pow p.positive.ne'] using p.leading
  have order : PoleOrder f a p.order := by
    refine ⟨p.positive,g,dg,nz,?_⟩
    filter_upwards [principal,self_mem_nhdsWithin] with z eq ne
    rw [eq,mul_add,clears p ne]
  obtain ⟨u,du,_,depth,agree⟩ := order.reciprocal
  have pole := (p210_l27 du p.positive depth).1
  refine ⟨Tendsto.congr' ?_ pole,order⟩
  filter_upwards [agree] with z eq
  rw [eq,inv_inv]

-- With q(a) = 1, the factor 1 - q^N contains one copy of z-a.
-- Its kth power therefore clears every term of the principal part
-- when k is the order of the pole.
private def correction (p : PoleData) (q : Argument U a) (N : ℕ) (z : ℂ) :=
  cleared a p z * (q.unit z * ∑ j ∈ Finset.range N, q.value z ^ j)^p.order

private lemma analyticCorrection (op : IsOpen U) (p : PoleData)
    (q : Argument U a) (N : ℕ) : AnalyticOnNhd ℂ (correction p q N) U := by
  have polynomial : Differentiable ℂ (cleared a p) := by unfold cleared; fun_prop
  apply DifferentiableOn.analyticOnNhd _ op
  exact polynomial.differentiableOn.mul ((q.reg.differentiableOn.mul
    (DifferentiableOn.fun_sum (fun j _ => q.hol.differentiableOn.pow j))).pow p.order)

private lemma remainder (p : PoleData) (q : Argument U a) (N : ℕ)
    {z : ℂ} (hz : z ∈ U) (ne : z ≠ a) :
    PrescribedPrincipalPart a p z - correction p q N z =
    PrescribedPrincipalPart a p z * (1 - (1 - q.value z ^ N)^p.order) := by
  have cancel : 1 - q.value z ^ N =
      (z-a) * (q.unit z * ∑ j ∈ Finset.range N, q.value z ^ j) := by
    rw [← geom_sum_mul_neg,q.identity z hz]
    ring
  rw [cancel,mul_pow,correction,← clears p ne]
  ring

private def bound (p : PoleData) (i : ℕ) :=
  ∑ j ∈ Finset.Icc 1 p.order, ‖p.coeff j‖ * ((i:ℝ)+1)^j

private lemma smallPrincipal (p : PoleData) (i : ℕ) {z : ℂ}
    (gap : ‖(z-a)⁻¹‖ ≤ (i:ℝ)+1) :
    ‖PrescribedPrincipalPart a p z‖ ≤ bound p i := by
  unfold PrescribedPrincipalPart p215_l52 bound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [div_eq_mul_inv,← inv_pow,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) gap j) (norm_nonneg _)

private lemma chooseDegree (p : PoleData) (i : ℕ) :
    ∃ N : ℕ, ∀ w : ℂ, ‖w‖ ≤ 1/2 →
      bound p i * ‖1 - (1 - w^N)^p.order‖ ≤ (1/2 : ℝ)^i := by
  let error (v : ℂ) := bound p i * ‖1 - (1-v)^p.order‖
  have near : ∀ᶠ v in 𝓝 (0 : ℂ), error v ≤ (1/2 : ℝ)^i :=
    (show Continuous error by unfold error; fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simp [error]))
  obtain ⟨r,pos,good⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨N,small⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds pos)).exists
  refine ⟨N,fun w hw => good (mem_ball_zero_iff.mpr ?_)⟩
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hw N).trans_lt small

private lemma separated (op : IsOpen U)
    (isolated : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ S)
    {number : S → ℕ} (injective : Function.Injective number)
    {K : Set ℂ} (sub : K ⊆ U) (compact : IsCompact K) :
    ∀ᶠ a : S in cofinite, ∀ z ∈ K, z ≠ (a : ℂ) ∧ ‖(z-a)⁻¹‖ ≤ (number a : ℝ)+1 := by
  obtain ⟨r,pos,inside⟩ := compact.exists_cthickening_subset_open op sub
  have sparse : Sᶜ ∈ codiscreteWithin (cthickening r K) := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    exact fun z hz => mem_of_superset (isolated z (inside hz)) subset_union_left
  have finite := compact.cthickening.finite_sdiff_of_mem_codiscreteWithin sparse
  have avoid : ∀ᶠ a : S in cofinite, (a : ℂ) ∉ cthickening r K := by
    apply (finite.preimage (show Set.InjOn (Subtype.val : S → ℂ) _ from
      Subtype.val_injective.injOn)).eventually_cofinite_notMem.mono
    exact fun a h t => h ⟨t,fun outside => outside a.property⟩
  have large : Tendsto (fun a => (number a : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (show Tendsto number cofinite atTop by
      rw [← Nat.cofinite_eq_atTop]; exact injective.tendsto_cofinite)
  filter_upwards [avoid,large.eventually (eventually_ge_atTop r⁻¹)] with a outside size
  intro z hz
  have far : r < dist z (a : ℂ) := by
    by_contra! near
    exact outside (closedBall_subset_cthickening hz r (mem_closedBall.mpr (by rwa [dist_comm])))
  refine ⟨dist_pos.mp (pos.trans far),?_⟩
  rw [norm_inv,← dist_eq_norm]
  exact (inv_anti₀ pos far.le).trans (size.trans (le_add_of_nonneg_right zero_le_one))

private lemma regularSum {V : Set ℂ} (op : IsOpen V) {h : S → ℂ → ℂ}
    (reg : ∀ a, DifferentiableOn ℂ (h a) V) {budget : S → ℝ} (sum : Summable budget)
    (bounds : ∀ K ⊆ V, IsCompact K → ∀ᶠ a in cofinite,
      ∀ z ∈ K, ‖h a z‖ ≤ budget a) :
    AnalyticOnNhd ℂ (fun z => ∑' a, h a z) V := by
  have convergence : TendstoLocallyUniformlyOn (fun s : Finset S =>
      fun z => ∑ a ∈ s, h a z) (fun z => ∑' a, h a z) atTop V :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact op).mpr fun K sub c =>
      tendstoUniformlyOn_tsum_of_cofinite_eventually sum (bounds K sub c)
  exact (convergence.differentiableOn (Eventually.of_forall fun _ =>
    DifferentiableOn.fun_sum (fun i _ => reg i)) op).analyticOnNhd op

-- Assign a summable error to each prescribed point. The correction
-- removes the singularity of the subtracted expression while making
-- the difference small on every fixed compact set, eventually.
private lemma terms (op : IsOpen U) (sub : S ⊆ U) (count : S.Countable)
    (isolated : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ S) (data : S → PoleData) :
    ∃ (H : S → ℂ → ℂ) (budget : S → ℝ), Summable budget ∧
      (∀ a, AnalyticOnNhd ℂ (H a) U) ∧
      ∀ K ⊆ U, IsCompact K → ∀ᶠ a : S in cofinite,
        ∀ z ∈ K, ‖PrescribedPrincipalPart a (data a) z - H a z‖ ≤ budget a := by
  classical
  haveI : Countable S := count.to_subtype
  obtain ⟨number,injective⟩ := exists_injective_nat S
  let budget (a : S) := (1/2 : ℝ)^(number a)
  have sum : Summable budget := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp_injective injective
  let q (a : S) := Classical.choice (argument op (sub a.property))
  choose N small using fun a : S => chooseDegree (data a) (number a)
  refine ⟨fun a => correction (data a) (q a) (N a),budget,sum,
    fun a => analyticCorrection op _ _ _,?_⟩
  intro K ku k
  filter_upwards [smallOnCompact op isolated q ku k,separated op isolated injective ku k]
    with a half gap
  intro z hz
  obtain ⟨ne,dist⟩ := gap z hz
  rw [remainder _ _ _ (ku hz) ne,norm_mul]
  exact (mul_le_mul_of_nonneg_right (smallPrincipal (data a) (number a) dist) (norm_nonneg _)).trans
    (small a _ (half z hz))

private lemma differentiablePart (p : PoleData) {z : ℂ} (ne : z ≠ a) :
    DifferentiableAt ℂ (PrescribedPrincipalPart a p) z := by
  unfold PrescribedPrincipalPart p215_l52
  apply DifferentiableAt.fun_sum
  exact fun i _ => (differentiableAt_const _).div
    ((differentiableAt_id.sub_const a).pow i) (pow_ne_zero i (sub_ne_zero.mpr ne))

end MittagLeffler

open MittagLeffler in
theorem theorem_B_38 {U S : Set ℂ} (op : IsOpen U) (sub : S ⊆ U) (count : S.Countable)
    (isolated : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∉ S) (data : S → PoleData) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (U \ S) ∧
      (∀ a : S, Pole f a ∧ PoleOrder f a (data a).order ∧
        ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
          ∀ᶠ z in 𝓝[≠] (a : ℂ), f z = PrescribedPrincipalPart a (data a) z + h z) ∧
      (U.Nonempty → SphereMeromorphic U S f) := by
  classical
  obtain ⟨H,budget,sum,reg,bound⟩ := terms op sub count isolated data
  let term (a : S) (z : ℂ) := PrescribedPrincipalPart a (data a) z - H a z
  let f (z : ℂ) := ∑' a, term a z
  have existsSum (z) (hz : z ∈ U) : Summable (fun a => term a z) := by
    apply sum.of_norm_bounded_eventually
    filter_upwards [bound {z} (singleton_subset_iff.mpr hz) isCompact_singleton] with a le
    exact le z rfl
  have hol (a : S) (z) (hz : z ∈ U) (ne : z ≠ (a : ℂ)) : DifferentiableAt ℂ (term a) z :=
    (differentiablePart _ ne).sub (reg a z hz).differentiableAt
  have openSet : IsOpen (U \ S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,out⟩
    filter_upwards [op.mem_nhds hx,eventually_nhdsWithin_iff.mp (isolated x hx)] with y hy away
    exact ⟨hy,if eq : y = x then eq.symm ▸ out else away eq⟩
  have regular : DifferentiableOn ℂ f (U \ S) :=
    (regularSum openSet (h := term)
      (fun a z hz => (hol a z hz.1 (fun eq => hz.2 (eq.symm ▸ a.property))).differentiableWithinAt)
      sum (fun K ku => bound K (ku.trans sdiff_subset))).differentiableOn
  have poleData (a : S) : Pole f a ∧ PoleOrder f a (data a).order ∧
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
        ∀ᶠ z in 𝓝[≠] (a : ℂ), f z = PrescribedPrincipalPart a (data a) z + h z := by
    -- The remaining series is holomorphic even at a.
    let V := interior {z ∈ U | z ≠ (a : ℂ) → z ∉ S}
    have mem : (a : ℂ) ∈ V := mem_interior_iff_mem_nhds.mpr
      (inter_mem (op.mem_nhds (sub a.property)) (eventually_nhdsWithin_iff.mp
        (isolated a (sub a.property))))
    have vu : V ⊆ U := fun _ hz => (interior_subset hz).1
    let remaining (b : S) (z : ℂ) := if b = a then 0 else term b z
    have other (b : S) : DifferentiableOn ℂ (remaining b) V := by
      by_cases ba : b = a
      · simp [remaining,ba,differentiableOn_const]
      have ne (z) (hz : z ∈ V) : z ≠ (b : ℂ) := by
        rintro rfl
        exact (interior_subset hz).2 (fun eq => ba (Subtype.ext eq)) b.property
      exact (show DifferentiableOn ℂ (term b) V from fun z hz =>
        (hol b z (vu hz) (ne z hz)).differentiableWithinAt).congr fun z _ => if_neg ba
    have convergence (K) (ku : K ⊆ V) (k : IsCompact K) :
        ∀ᶠ b in cofinite, ∀ z ∈ K, ‖remaining b z‖ ≤ budget b := by
      filter_upwards [bound K (ku.trans vu) k,eventually_cofinite_ne a] with b le ne
      exact fun z hz => by rw [show remaining b z = term b z from if_neg ne]; exact le z hz
    let h (z) := (∑' b, remaining b z) - H a z
    have analytic : AnalyticAt ℂ h a :=
      (regularSum isOpen_interior other sum convergence a mem).sub (reg a a (sub a.property))
    have prescribed : ∀ᶠ z in 𝓝[≠] (a : ℂ), f z = PrescribedPrincipalPart a (data a) z + h z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds (sub a.property))] with z hz
      rw [show f z = term a z + ∑' b, remaining b z from (existsSum z hz).tsum_eq_add_tsum_ite a]
      unfold h term
      ring
    have actual := isPole (data a) analytic prescribed
    exact ⟨actual.1,actual.2,h,analytic,prescribed⟩
  refine ⟨f,regular,poleData,?_⟩
  rintro ⟨z,hz⟩
  have stays : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds (op.mem_nhds hz)
  obtain ⟨w,hw,out⟩ := (stays.and (isolated z hz)).exists
  exact (p210_l39 op sub ⟨w,hw,out⟩ isolated regular (fun a ha => (poleData ⟨a,ha⟩).1)).1
abbrev MittagLefflerTheorem := @theorem_B_38

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
