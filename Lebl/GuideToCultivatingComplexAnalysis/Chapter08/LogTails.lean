import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Products
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Complex Filter
open scoped Real
open scoped Topology
variable {a : ℕ → ℂ}

theorem p197_l21 (t : Tendsto a atTop (𝓝 0)) (v : ∀ᶠ i in atTop, a i ≠ 0) :
    Tendsto (fun i => ‖log (1+a i)‖ / ‖a i‖) atTop (𝓝 1) ∧
    (Summable (fun i => ‖log (1+a i)‖) ↔ Summable (fun i => ‖a i‖)) := by
  have u : Tendsto a atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨t,v⟩
  have q : Tendsto (fun i => ‖log (1+a i)‖ / ‖a i‖) atTop (𝓝 1) := by
    simpa [smul_eq_mul,Function.comp_def,norm_div,div_eq_mul_inv,mul_comm] using
      ((hasDerivAt_iff_tendsto_slope_zero.mp (Complex.hasDerivAt_log one_mem_slitPlane)).comp u).norm
  have e := (Asymptotics.isEquivalent_iff_tendsto_one
    (v := fun i => ‖a i‖) (u := fun i => ‖log (1+a i)‖)
      (v.mono fun i h => norm_ne_zero_iff.mpr h)).mpr q
  exact ⟨q,fun h => summable_of_isEquivalent_nat h e.symm,
    fun h => summable_of_isEquivalent_nat h e⟩
abbrev LogComparison := @p197_l21

lemma localExpCancel {b c : ℕ → ℂ} (t : Tendsto b atTop (𝓝 0))
    (u : Tendsto c atTop (𝓝 0)) (h : ∀ n, exp (b n) = exp (c n)) :
    ∀ᶠ n in atTop, b n = c n := by
  have v : Set.Ioo (-π) π ∈ 𝓝 (0 : ℂ).im :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [((continuous_im.tendsto _).comp t).eventually v,((continuous_im.tendsto _).comp u).eventually v] with n p q
  exact exp_inj_of_neg_pi_lt_of_le_pi p.1 p.2.le q.1 q.2.le (h n)

theorem exercise_8_1_4 (b : ∀ n, -1 < (a n).re) :
    (∃ L, orderedProd (fun n => 1+a n) L ∧ L ≠ 0) ↔
    (∃ S, Tendsto (fun n => ∑ i ∈ Finset.range n, log (1+a i)) atTop (𝓝 S)) := by
  let f := fun i => 1+a i
  let P := prefixProd f
  let S := fun n => ∑ i ∈ Finset.range n, log (f i)
  have e (n) : exp (S n) = P n := (p197_l57 (rightNonzero b) n).1
  constructor
  · rintro ⟨L,h,v⟩
    have p : Tendsto P atTop (𝓝 L) := h
    have t : Tendsto (fun i => P i / L) atTop (𝓝 1) := by
      simpa [div_self v] using p.div_const L
    let B := fun i => log (P i / L)
    have r : Tendsto B atTop (𝓝 0) := by simpa [B] using t.clog one_mem_slitPlane
    have u : Tendsto (fun n => log (f n)) atTop (𝓝 0) := by
      simpa using (p196_l08 h v).2.2.clog one_mem_slitPlane
    have m : Tendsto (fun n => B (n+1)-B n) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr r).sub r
    have pn (n) : P n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => rightNonzero b i
    have w (n) : exp (B (n+1)-B n) = exp (log (f n)) := by
      rw [exp_sub,exp_log (rightNonzero b n)]
      unfold B
      rw [exp_log (div_ne_zero (pn _) v),exp_log (div_ne_zero (pn _) v),
        show P (n+1) = P n * f n from Finset.prod_range_succ _ _]
      have j := pn n
      field_simp; rfl
    obtain ⟨N,k⟩ := eventually_atTop.1 (localExpCancel m u w)
    have j (n) (hn : N ≤ n) : S n = B n + (S N - B N) := by
      induction n, hn using Nat.le_induction with
      | base => ring
      | succ i hi ih =>
        rw [show S (i+1) = S i + log (f i) from Finset.sum_range_succ _ _,ih,← k i hi]
        ring
    refine ⟨0 + (S N - B N), (r.add_const _).congr' ?_⟩
    exact (eventually_ge_atTop N).mono fun n hn => (j n hn).symm
  · rintro ⟨T,t⟩
    exact ⟨exp T,t.cexp.congr e,exp_ne_zero _⟩
abbrev OrderedLogCriterion := @exercise_8_1_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
