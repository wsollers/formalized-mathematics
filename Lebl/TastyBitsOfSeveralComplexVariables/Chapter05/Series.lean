import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.UniformSpace.Dini

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex Filter Set Metric
open scoped InnerProductSpace ComplexConjugate Topology
variable {H X ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace X] {v : X → H}

theorem p163_l75 (b : HilbertBasis ι ℂ H) (v : X → H) (x y : X) :
    HasSum (fun i => ⟪v x,b i⟫_ℂ * conj ⟪v y,b i⟫_ℂ) ⟪v x,v y⟫_ℂ := by
  simpa only [inner_conj_symm] using b.hasSum_inner_mul_inner (v x) (v y)
abbrev ReproducingBasisSeries := @p163_l75

theorem p164_l05 (b : HilbertBasis ι ℂ H) (v : X → H) (x : X) :
    HasSum (fun i => ‖⟪v x,b i⟫_ℂ‖^2) (‖v x‖^2) := by
  have h := (p163_l75 b v x x).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,Complex.mul_conj,normSq_eq_norm_sq,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using h
abbrev DiagonalParseval := @p164_l05

private lemma two_product (a b : ℂ) : 2 * ‖a * conj b‖ ≤ ‖a‖^2 + ‖b‖^2 := by
  rw [norm_mul,norm_conj]
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem p164_l17 (b : HilbertBasis ι ℂ H) (v : X → H) (x y : X) :
    Summable (fun i => ‖⟪v x,b i⟫_ℂ * conj ⟪v y,b i⟫_ℂ‖) ∧
    (∑' i, ‖⟪v x,b i⟫_ℂ * conj ⟪v y,b i⟫_ℂ‖) ≤ ‖v x‖ * ‖v y‖ := by
  have h := (p163_l75 b v x y).summable.norm
  refine ⟨h,le_of_tendsto h.hasSum (Eventually.of_forall fun s => ?_)⟩
  simp only [norm_mul,norm_conj]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  have t (z) : Real.sqrt (∑ i ∈ s, ‖⟪v z,b i⟫_ℂ‖^2) ≤ ‖v z‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _,?_⟩
    rw [← (p164_l05 b v z).tsum_eq]
    exact (p164_l05 b v z).summable.sum_le_tsum s (fun i _ => sq_nonneg _)
  exact mul_le_mul (t x) (t y) (Real.sqrt_nonneg _) (norm_nonneg _)
abbrev AbsoluteKernelBound := @p164_l17

-- A bounded total sum alone gives no uniform tail estimate. Apply Dini
-- on the two compact projections and dominate a finite off-diagonal tail.
theorem p164_l43 (b : HilbertBasis ι ℂ H) {K : Set (X × X)} (k : IsCompact K)
    (h₁ : ContinuousOn v (Prod.fst '' K)) (h₂ : ContinuousOn v (Prod.snd '' K)) :
    TendstoUniformlyOn
      (fun s : Finset ι => fun p : X × X => ∑ i ∈ s, ⟪v p.1,b i⟫_ℂ * conj ⟪v p.2,b i⟫_ℂ)
      (fun p => ⟪v p.1,v p.2⟫_ℂ) atTop K := by
  classical
  let D (s : Finset ι) (x : X) := ∑ i ∈ s, ‖⟪v x,b i⟫_ℂ‖^2
  let T (s : Finset ι) (x y : X) := ∑ i ∈ s, ⟪v x,b i⟫_ℂ * conj ⟪v y,b i⟫_ℂ
  have diag {S : Set X} (c : IsCompact S) (a : ContinuousOn v S) :
      TendstoUniformlyOn D (fun z => ‖v z‖^2) atTop S := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto c
    · intro s
      exact continuousOn_finsetSum _ fun _ _ => (a.inner continuousOn_const).norm.pow _
    · intro z _ s t st
      exact Finset.sum_le_sum_of_subset_of_nonneg st (fun _ _ _ => sq_nonneg _)
    · exact a.norm.pow _
    exact fun x _ => p164_l05 b v x
  have bound (s : Finset ι) (x y : X) :
      2 * ‖⟪v x,v y⟫_ℂ - T s x y‖ ≤
        (‖v x‖^2-D s x) + (‖v y‖^2-D s y) := by
    have t : Tendsto (fun u => T u x y) atTop (𝓝 ⟪v x,v y⟫_ℂ) := p163_l75 b v x y
    have d (z) : Tendsto (fun u => D u z) atTop (𝓝 (‖v z‖^2)) := p164_l05 b v z
    apply le_of_tendsto_of_tendsto ((t.sub_const (T s x y)).norm.const_mul 2)
      (((d x).sub_const (D s x)).add ((d y).sub_const (D s y)))
    filter_upwards [eventually_ge_atTop s] with u hu
    simp only [D,T,← Finset.sum_sdiff_eq_sub hu]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => two_product _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (diag (k.image continuous_fst) h₁) ε p,
    Metric.tendstoUniformlyOn_iff.mp (diag (k.image continuous_snd) h₂) ε p] with s a d
  intro u hu
  have a' := a _ (mem_image_of_mem Prod.fst hu)
  have d' := d _ (mem_image_of_mem Prod.snd hu)
  rw [Real.dist_eq] at a' d'
  change dist ⟪v u.1,v u.2⟫_ℂ (T s u.1 u.2) < ε
  rw [dist_eq_norm_sub]
  linarith [(abs_lt.mp a').2,(abs_lt.mp d').2,bound s u.1 u.2]
abbrev CompactKernelExpansion := @p164_l43

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
