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

structure PoleData where
  order : ℕ
  positive : 0 < order
  coeff : ℕ → ℂ
  leading : coeff order ≠ 0

def p215_l52 (a : ℂ) (p : PoleData) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 p.order, p.coeff n / (z-a)^n
abbrev PrescribedPrincipalPart := p215_l52

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
