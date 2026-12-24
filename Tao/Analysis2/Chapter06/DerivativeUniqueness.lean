import Tao.Analysis2.Chapter06.TotalDerivative

/-! Lemma 6.2.4 and Exercise 6.2.2, PDF 134–135. Distinct
linear maps disagree at a nonzero vector. Along the ray in
that direction the difference quotients would then have two
distinct limits. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f g L K : RowVector n → RowVector m} {x v : RowVector n}

def rayQuotient (f : RowVector n → RowVector m) (x v : RowVector n) (t : ℝ) :=
  t⁻¹ • (f (x+t • v)-f x)

theorem rayTendsto (x v : RowVector n) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem rayPunctured (hx : x ∈ interior E) (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝[E \ {x}] x) := by
  rw [puncturedInterior hx]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨rayTendsto x v,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ne_of_gt ht
  change x+t • v ≠ x
  intro he
  exact (smul_ne_zero h hv) (add_left_cancel (show x+t • v = x+0 by rwa [add_zero]))

theorem rayError (hL : LinearTransformation L) (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖rayQuotient f x v t - L v‖ = relativeError f L x (x+t • v) * ‖v‖ := by
  have he : rayQuotient f x v t - L v =
      t⁻¹ • (f (x+t • v) - (f x + t • L v)) := by
    conv_rhs => rw [sub_add_eq_sub_sub,smul_sub,inv_smul_smul₀ ht.ne']
    rfl
  rw [he,relativeError,add_sub_cancel_left,hL.2,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos (inv_pos.mpr ht)]
  have h := norm_ne_zero_iff.mpr hv
  field_simp

theorem rayLimit (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L) (hv : v ≠ 0) :
    Tendsto (rayQuotient f x v) (𝓝[>] 0) (𝓝 (L v)) := by
  have ht := (hd.2.2.2.comp (rayPunctured hx hv)).mul_const ‖v‖
  rw [zero_mul] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rayError hd.2.2.1 hv ht).symm

theorem lemma_6_2_4 (hx : x ∈ interior E) (hL : HasTotalDerivative E f x L)
    (hK : HasTotalDerivative E f x K) : L = K := by
  by_contra h
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  have hn : v ≠ 0 := by
    rintro rfl
    have he : L 0 = 0 := map_zero (asLinearMap hL.2.2.1)
    have hu : K 0 = 0 := map_zero (asLinearMap hK.2.2.1)
    exact hv (he.trans hu.symm)
  exact hv (tendsto_nhds_unique (rayLimit hx hL hn) (rayLimit hx hK hn))

abbrev TotalDerivativeUnique := @lemma_6_2_4
abbrev exercise_6_2_2 := @lemma_6_2_4
abbrev VerifyTotalDerivativeUnique := @exercise_6_2_2

def p134_l34 (hd : ∃ L, HasTotalDerivative E f x L) := hd.choose
abbrev totalDerivative := @p134_l34

theorem p134_l36 (hx : x ∈ interior E) (hd : ∃ L, HasTotalDerivative E f x L) :
    LinearTransformation (totalDerivative hd) ∧
    Tendsto (relativeError f (totalDerivative hd) x) (𝓝[≠] x) (𝓝 0) ∧
    ∀ L, HasTotalDerivative E f x L → L = totalDerivative hd := by
  have h : HasTotalDerivative E f x (totalDerivative hd) := hd.choose_spec
  rw [← puncturedInterior hx]
  exact ⟨h.2.2.1,h.2.2.2,fun _ hl => lemma_6_2_4 hx hl h⟩

abbrev NewtonApproximation := @p134_l36

theorem p134_l48 (hx : x ∈ interior E) (he : EqOn f g E)
    (hL : HasTotalDerivative E f x L) (hK : HasTotalDerivative E g x K) : L = K := by
  apply lemma_6_2_4 hx hL
  refine ⟨hK.1,hK.2.1,hK.2.2.1,hK.2.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [relativeError,relativeError,he hy.1,he hK.1]

abbrev EqualMapsEqualTotalDerivatives := @p134_l48

end

end Tao.Analysis2.Chapter06
