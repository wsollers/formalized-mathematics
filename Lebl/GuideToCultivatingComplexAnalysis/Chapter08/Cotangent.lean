import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Sine

import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter03
open scoped Real
open scoped Topology

def fraction (i : ℕ) (z : ℂ) := 2*z / (z^2-(i+1:ℂ)^2)
def cotPrefix (n : ℕ) (z : ℂ) := 1/z + ∑ i ∈ Finset.range n, fraction i z

theorem p204_l03 (K : Set ℂ) (k : IsCompact K) :
    ∀ᶠ i in atTop, ∀ z ∈ K, 0 < (paired i z).re := by
  obtain ⟨R,t⟩ := k.isBounded.exists_norm_le
  obtain ⟨n,w⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop n] with i hi
  intro z hz
  have m : ‖z‖ < (i : ℝ)+1 := by
    have l : (n:ℝ) ≤ i := by exact_mod_cast hi
    linarith [t _ hz]
  have b : ‖z^2/(i+1:ℂ)^2‖ < 1 := by
    rw [norm_div,norm_pow,norm_pow,show ‖(i:ℂ)+1‖ = (i:ℝ)+1 from rootNorm i,
      div_lt_one (by positivity)]
    nlinarith [norm_nonneg z]
  rw [paired,sub_re,one_re]
  exact sub_pos.mpr ((re_le_norm _).trans_lt b)
abbrev PrincipalTailHalfPlane := p204_l03

theorem p204_l58 {f g h : ℂ → ℂ} {z : ℂ} (d : DifferentiableAt ℂ g z)
    (e : DifferentiableAt ℂ h z) (a : f =ᶠ[𝓝 z] fun w => exp (g w))
    (b : f =ᶠ[𝓝 z] fun w => exp (h w)) :
    deriv g z = deriv h z ∧ deriv g z = deriv f z / f z := by
  have aux (u : ℂ → ℂ) (m : DifferentiableAt ℂ u z)
      (r : f =ᶠ[𝓝 z] fun w => exp (u w)) : deriv u z = deriv f z / f z := by
    rw [(m.hasDerivAt.cexp.congr_of_eventuallyEq r).deriv,r.eq_of_nhds]
    field_simp [exp_ne_zero]
  exact ⟨(aux g d a).trans (aux h e b).symm,aux g d a⟩
abbrev LocalLogChoicesDifferentiateAlike := @p204_l58

lemma fractionsEq {z : ℂ} (hz : z ∈ integerComplement) (i : ℕ) :
    fraction i z = cotTerm z i := by
  rw [fraction,cotTerm_identity hz,show (z+((i:ℂ)+1))*(z-(i+1)) = z^2-(i+1:ℂ)^2 by ring]
  ring

lemma fractionLimit :
    CompactLimit (fun n z => ∑ i ∈ Finset.range n, fraction i z)
      (logDeriv (prodValue paired)) integerComplement := by
  have d (i) : Holomorphic (paired i) integerComplement := fun z _ => pairDiff i z trivial
  have h := exercise_8_2_9 isOpen_compl_range_intCast d
    (fun K _ => pairNormal K (subset_univ _)) (fun i _ hz => pairNZ hz i)
  intro K s k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K s k) ε e] with N t
  intro z hz
  have a (i) : fraction i z = deriv (paired i) z / paired i z := by
    rw [fractionsEq (s hz),← logDeriv_sineTerm_eq_cotTerm (s hz)]
    unfold paired
    simp [logDeriv_apply,sineTerm,sub_eq_add_neg,neg_div]
  simp_rw [a]
  exact t z hz

theorem p204_l10 {g : ℂ → ℂ} (d : Differentiable ℂ g)
    (a : ∀ z, sine z = exp (g z) * (π*z*prodValue paired z))
    {z : ℂ} (hz : z ∈ integerComplement) :
    Tendsto (fun n => deriv g z + cotPrefix n z) atTop (𝓝 (π*cot (π*z))) := by
  let P := prodValue paired
  have v : P z ≠ 0 := by
    intro e
    obtain ⟨i,j⟩ := (corollary_8_1_9 isOpen_univ pairDiff pairNormal).2 z trivial |>.mp e
    exact pairNZ hz i j
  have q := (corollary_8_1_9 isOpen_univ pairDiff pairNormal).1 z trivial
  have E := (((d z).hasDerivAt.cexp).mul
    (((hasDerivAt_id' z).const_mul (π:ℂ)).mul q.hasDerivAt)).deriv
  simp only [Pi.mul_def,Function.comp_def] at E
  erw [← funext a,(sineD z).deriv] at E
  have j : (π:ℂ)*cot (π*z) = deriv g z + (1/z + logDeriv P z) := by
    rw [cot,show sin (π*z) = _ from a z,logDeriv_apply]
    have x := integerComplement.ne_zero hz
    unfold P at *
    rw [← mul_div_assoc,E]
    field_simp [exp_ne_zero,piNZ] <;> ring
  rw [j]
  exact ((fractionLimit _ (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at
    (mem_singleton z)).const_add (1/z) |>.const_add _
abbrev DifferentiateSineFactorization := @p204_l10

theorem exercise_8_2_6_c :
    CompactLimit cotPrefix (fun z => π*cot (π*z)) integerComplement ∧
    ∀ z ∈ integerComplement, π*cot (π*z) = 1/z + ∑' i, fraction i z := by
  have L (z) (hz : z ∈ integerComplement) :
      π*cot (π*z) - 1/z = logDeriv (prodValue paired) z := by
    apply tendsto_nhds_unique (tendsto_logDeriv_euler_cot_sub hz)
    simpa only [fractionsEq hz] using
      (fractionLimit _ (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at
        (mem_singleton z)
  constructor
  · intro K s k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (fractionLimit K s k) ε e] with N t
    intro z hz
    rw [cotPrefix,show (π:ℂ)*cot (π*z) = 1/z + logDeriv (prodValue paired) z by
      rw [← L z (s hz)]; ring,dist_add_left]
    exact t z hz
  intro z hz
  simp_rw [fractionsEq hz]
  exact (sub_eq_iff_eq_add'.mp (cot_series_rep' hz))
abbrev CompactCotangentExpansion := exercise_8_2_6_c

theorem p204_l92 {g : ℂ → ℂ} (d : Differentiable ℂ g) (b : g 0 = 0)
    (a : ∀ z, sine z = exp (g z) * (π*z*prodValue paired z)) :
    deriv g = 0 ∧ g = 0 := by
  have h : EqOn (deriv g) 0 integerComplement := by
    intro z hz
    have t := (exercise_8_2_6_c.1 _ (singleton_subset_iff.mpr hz) isCompact_singleton).tendsto_at
      (mem_singleton z)
    have v := tendsto_nhds_unique (t.const_add (deriv g z)) (p204_l10 d a hz)
    exact add_right_cancel (v.trans (zero_add _).symm)
  have u : Dense integerComplement := (countable_range ((↑) : ℤ → ℂ)).dense_compl ℝ
  have w : deriv g = 0 := funext fun z =>
    h.of_subset_closure d.deriv.continuous.continuousOn continuousOn_const
      (subset_univ _) (fun x _ => u x) (mem_univ z)
  exact ⟨w,funext fun z => (is_const_of_deriv_eq_zero d (fun x => congrFun w x) z 0).trans b⟩
abbrev NormalizedUnitVanishes := @p204_l92

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
