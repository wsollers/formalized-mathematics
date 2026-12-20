import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Polynomials

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Complex Set Metric Filter Chapter02 Chapter03 Polynomial
open scoped Topology ENNReal

def squareK := {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}
def squareDen (z : ℂ) := (z-1.1)*(z+1.1)
def squareF (z : ℂ) := (squareDen z)⁻¹

theorem p208_l27 : IsOpen {z | squareDen z ≠ 0} ∧ squareK ⊆ {z | squareDen z ≠ 0} ∧
    DifferentiableOn ℂ squareF {z | squareDen z ≠ 0} := by
  have d : Differentiable ℂ squareDen := by unfold squareDen; fun_prop
  refine ⟨isOpen_ne_fun d.continuous continuous_const,fun z hz => ?_,
    d.differentiableOn.inv fun _ h => h⟩
  have a := abs_le.mp hz.1
  change (z-1.1)*(z+1.1) ≠ 0
  intro h
  rcases mul_eq_zero.mp h with h|h <;> have b := congrArg re h <;>
    norm_num at b <;> linarith
abbrev SquareRegularity := p208_l27

-- The average squared distance to opposite corners beats the average at the poles.
theorem p208_l29 (p : ℂ) (hp : squareDen p ≠ 0) :
    ¬∀ z ∈ squareK, ∃ w, OrderedSum (Term (taylor squareF p) p z) w := by
  intro h
  let c := taylor squareF p
  obtain ⟨z,hz,q,hq,b⟩ : ∃ z ∈ squareK, ∃ q, squareDen q = 0 ∧ ‖q-p‖ < ‖z-p‖ := by
    by_contra! a
    have l := a (1+I) (by norm_num [squareK]) 1.1 (by norm_num [squareDen])
    have r := a (-1-I) (by norm_num [squareK]) (-1.1) (by norm_num [squareDen])
    have u := pow_le_pow_left₀ (norm_nonneg _) l 2
    have v := pow_le_pow_left₀ (norm_nonneg _) r 2
    norm_num [Complex.sq_norm,normSq_apply] at u v
    nlinarith
  obtain ⟨_,l⟩ := h z hz
  have j : q ∈ Disk p (Radius c) := lt_of_lt_of_le
    (by rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr b) (radiusLower l)
  obtain ⟨r,e,s⟩ := Metric.isOpen_iff.mp p208_l27.1 p hp
  have d := p208_l27.2.2.mono s
  have u : 0 < Radius c := (ENNReal.ofReal_pos.mpr e).trans_le (diskLower d)
  have T := expValue (a := c) p (le_refl (Radius c))
  have B := (scalarAnalytic (diskOpen _ _)).mp (remark_2_4_5 T u)
  have E : (fun x => squareDen x * value c p x) =ᶠ[𝓝 p] (fun _ => 1) := by
    filter_upwards [ball_mem_nhds p e,(diskOpen _ _).eventually_mem (center p u)] with x hx hy
    rw [tendsto_nhds_unique (T x hy) ((theorem_3_3_1 d).1 x hx).tendsto_sum_nat]
    exact mul_inv_cancel₀ (s hx)
  have D : Differentiable ℂ squareDen := by unfold squareDen; fun_prop
  have w := ((D.differentiableOn.analyticOnNhd (diskOpen _ _)).mul B).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1:ℂ)))
      (by rw [disk_eq]; exact isPreconnected_eball) (center p u) E
  simpa [hq] using w j
abbrev NoSingleSquareExpansion := p208_l29

lemma geometricUniform {K : Set ℂ} (k : IsCompact K) {r b : ℂ → ℂ}
    (hr : ContinuousOn r K) (hb : ContinuousOn b K) (small : ∀ z ∈ K, ‖r z‖ < 1) :
    TendstoUniformlyOn (fun n z => ∑ i ∈ Finset.range n, b z * r z ^ i)
      (fun z => b z * (1-r z)⁻¹) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl|a
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨w,hw,t⟩ := k.exists_isMaxOn a hr.norm
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn hb
  have u := tendstoUniformlyOn_tsum_nat (f := fun i z => b z * r z ^ i) (s := K)
    ((summable_geometric_of_lt_one (norm_nonneg _) (small w hw)).mul_left M)
    (fun i z hz => by rw [norm_mul,norm_pow]
                      exact mul_le_mul (m z hz) (pow_le_pow_left₀ (norm_nonneg _) (t hz) _)
                        (by positivity) ((norm_nonneg _).trans (m z hz)))
  exact u.congr_right fun z hz => ((hasSum_geometric_of_norm_lt_one (small z hz)).mul_left _).tsum_eq

def shiftPoly (n : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range n, C (-1/11.1) * ((Polynomial.X + C 10) * C (1/11.1))^i

lemma shiftLimit : TendstoUniformlyOn (fun n z => (shiftPoly n).eval z)
    (fun z => (z-1.1)⁻¹) atTop squareK := by
  have k : IsCompact squareK := by
    apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_re.abs continuous_const).inter
        (isClosed_le continuous_im.abs continuous_const))
    intro z hz
    rw [mem_closedBall_zero_iff]
    have e : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,normSq_apply]; ring
    have j := abs_le.mp (show |z.re| ≤ 1 from hz.1)
    have l := abs_le.mp (show |z.im| ≤ 1 from hz.2)
    nlinarith
  let r := fun z : ℂ => (z+10)*(1/11.1)
  have s (z) (hz : z ∈ squareK) : ‖r z‖ < 1 := by
    have j := abs_le.mp (show |z.re| ≤ 1 from hz.1)
    have l := abs_le.mp (show |z.im| ≤ 1 from hz.2)
    have e : ‖z+10‖^2 = (z.re+10)^2+z.im^2 := by
      norm_num [Complex.sq_norm,normSq_apply]; ring
    have b : ‖z+10‖ < (111:ℝ)/10 := by nlinarith
    norm_num [r,norm_mul,norm_div]; linarith
  have h := geometricUniform (b := fun _ => -1/11.1) k (by unfold r; fun_prop)
    continuousOn_const s
  have e (z : ℂ) : -1/11.1 * (1-r z)⁻¹ = (z-1.1)⁻¹ := by
    rw [show 1-r z = (-1/11.1)*(z-1.1) by unfold r; ring,mul_inv_rev,
      mul_left_comm,mul_inv_cancel₀ (by norm_num : (-1/11.1:ℂ) ≠ 0),mul_one]
  simpa only [shiftPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_X,e] using h

def squarePoly (n : ℕ) : ℂ[X] := (shiftPoly n + (shiftPoly n).comp (-Polynomial.X)) * C (1/2.2)

theorem exercise_9_1_1 : TendstoUniformlyOn (fun n z => (squarePoly n).eval z)
    squareF atTop squareK := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp shiftLimit ε e] with n hn
  intro z hz
  have a := hn z hz
  have b := hn (-z) (by simpa [squareK] using hz)
  rw [dist_eq_norm] at a b ⊢
  have j : (z-1.1)*(z+1.1) ≠ 0 := p208_l27.2.1 hz
  have u := left_ne_zero_of_mul j
  have v := right_ne_zero_of_mul j
  rw [squarePoly,eval_mul,eval_C,eval_add,eval_comp,eval_neg,eval_X]
  rw [show squareF z = ((z-1.1)⁻¹ + (-z-1.1)⁻¹)*(1/2.2) by
      unfold squareF squareDen; rw [show -z-1.1 = -(z+1.1) by ring,inv_neg]
      field_simp; ring,← sub_mul,add_sub_add_comm,norm_mul]
  have w := norm_add_le ((z-1.1)⁻¹-(shiftPoly n).eval z)
    ((-z-1.1)⁻¹-(shiftPoly n).eval (-z))
  norm_num [norm_div]; linarith
abbrev ExplicitSquarePolynomials := exercise_9_1_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
