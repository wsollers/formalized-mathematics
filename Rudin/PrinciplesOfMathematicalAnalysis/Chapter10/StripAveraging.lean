import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripEstimate
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory
local notation "P" => (Fin 2 → ℝ)
local notation "D" => (fun (v : P) (f : P → ℝ) (x : P) => fderiv ℝ f x v)
variable {g ρ H : P → ℝ} {e t : P}

theorem helper_strip_parts (v : P) (p : ContDiff ℝ 1 ρ) (c : HasCompactSupport ρ)
    (q : ContDiff ℝ 1 g) :
    (∫ x, ρ x * D v g x) = - ∫ x, D v ρ x * g x := by
  have dc : HasCompactSupport (D v ρ) := c.fderiv_apply ℝ v
  have dp : Continuous (D v ρ) := (p.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dq : Continuous (D v g) := (q.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (dp.mul q.continuous).integrable_of_hasCompactSupport dc.mul_right
  · exact (p.continuous.mul dq).integrable_of_hasCompactSupport c.mul_right
  · exact (p.continuous.mul q.continuous).integrable_of_hasCompactSupport c.mul_right
  · exact fun x _ => p.differentiable one_ne_zero x
  · exact fun x _ => q.differentiable one_ne_zero x
noncomputable abbrev CompactWeightIntegrationByParts := @helper_strip_parts

theorem helper_strip_transfer (p : ContDiff ℝ 2 ρ) (c : HasCompactSupport ρ)
    (q : ContDiff ℝ 1 g) (w : ContDiff ℝ 2 H) (z : ∀ x, D t (D e H) x = 0) :
    (∫ x, ρ x * D e H x * D t g x) =
      ∫ x, (D t ρ x * D e g x + g x * D e (D t ρ) x) * H x := by
  have a : ContDiff ℝ 1 (D e H) :=
    (w.fderiv_right (by decide)).clm_apply contDiff_const
  have b : ContDiff ℝ 1 (D t ρ) :=
    (p.fderiv_right (by decide)).clm_apply contDiff_const
  have r : ContDiff ℝ 1 ρ := p.of_le (by decide)
  have s : ContDiff ℝ 1 H := w.of_le (by decide)
  have d : HasCompactSupport (D t ρ) := c.fderiv_apply ℝ t
  calc
    _ = - ∫ x, D t (ρ * D e H) x * g x :=
      helper_strip_parts t (r.mul a) c.mul_right q
    _ = - ∫ x, (D t ρ x * g x) * D e H x := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      change fderiv ℝ (ρ * D e H) x t * g x = _
      rw [fderiv_mul (r.differentiable one_ne_zero x) (a.differentiable one_ne_zero x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, z x]
      ring
    _ = ∫ x, D e (D t ρ * g) x * H x := by
      rw [helper_strip_parts e (b.mul q) d.mul_right s, neg_neg]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change fderiv ℝ (D t ρ * g) x e * H x = _
      rw [fderiv_mul (b.differentiable one_ne_zero x) (q.differentiable one_ne_zero x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
noncomputable abbrev TransferTangentialDerivative := @helper_strip_transfer

theorem helper_strip_error (p : ContDiff ℝ 2 ρ) (c : HasCompactSupport ρ)
    (q : ContDiff ℝ 1 g) (w : ContDiff ℝ 2 H) (z : ∀ x, D t (D e H) x = 0)
    {B δ : ℝ} (hδ : 0 ≤ δ) (small : ∀ x, |H x| ≤ δ)
    (bound : ∀ x ∈ tsupport ρ, |g x| ≤ B ∧ |D e g x| ≤ B) :
    |∫ x, ρ x * D e H x * D t g x| ≤
      (B*δ) * ∫ x, |D t ρ x| + |D e (D t ρ) x| := by
  rw [helper_strip_transfer p c q w z, ← integral_const_mul, ← Real.norm_eq_abs]
  have b : ContDiff ℝ 1 (D t ρ) :=
    (p.fderiv_right (by decide)).clm_apply contDiff_const
  have d : HasCompactSupport (D t ρ) := c.fderiv_apply ℝ t
  have a : Continuous (D e (D t ρ)) :=
    (b.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply norm_integral_le_of_norm_le
  · exact (((b.continuous.integrable_of_hasCompactSupport d).abs).add
      (a.integrable_of_hasCompactSupport (d.fderiv_apply ℝ e)).abs).const_mul _
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ tsupport ρ
  · obtain ⟨l,r⟩ := bound x hx
    apply (mul_le_mul (abs_add_le _ _) (small x) (abs_nonneg _) (by positivity)).trans
    rw [abs_mul, abs_mul]
    apply (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left r (abs_nonneg _))
      (mul_le_mul_of_nonneg_right l (abs_nonneg _))) hδ).trans
    exact le_of_eq (by ring)
  · have hn : x ∉ tsupport (D t ρ) := fun h => hx (tsupport_fderiv_apply_subset ℝ t h)
    simp [fderiv_of_notMem_tsupport ℝ hx, fderiv_of_notMem_tsupport ℝ hn]
noncomputable abbrev TangentialAverageError := @helper_strip_error

theorem helper_strip_normalize {B δ L R Z μ ε : ℝ}
    (hb : 0 ≤ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hz : |Z-1| ≤ δ) (hm : |μ| ≤ 2*B) (hr : |R| ≤ B*δ*L)
    (hl : 2*(δ*L+2*δ) ≤ ε) :
    |(μ+R)/Z - μ| ≤ ε*B := by
  have hp : 0 < Z := by linarith [(abs_le.mp hz).1]
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show μ+R-Z*μ = R - μ*(Z-1) by ring]
  have a := mul_le_mul hm hz (abs_nonneg _) (by positivity)
  rw [← abs_mul] at a
  have h := abs_add_le R (-(μ*(Z-1)))
  rw [abs_neg, ← sub_eq_add_neg] at h
  linarith only [h,a,hr,
    mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_left (show 1/2 ≤ Z by linarith [(abs_le.mp hz).1]) (show 0 ≤ ε*B by positivity)]
noncomputable abbrev NormalizeStripAverage := @helper_strip_normalize

theorem helper_strip_mass (p : ContDiff ℝ 1 ρ) (c : HasCompactSupport ρ)
    (w : ContDiff ℝ 1 H) (e : P) {δ : ℝ} (small : ∀ x, |H x| ≤ δ) :
    |∫ x, ρ x * D e H x| ≤ δ * ∫ x, |D e ρ x| := by
  rw [helper_strip_parts e p c w, abs_neg, ← integral_const_mul, ← Real.norm_eq_abs]
  have dc : HasCompactSupport (D e ρ) := c.fderiv_apply ℝ e
  have dp : Continuous (D e ρ) := (p.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply norm_integral_le_of_norm_le ((dp.integrable_of_hasCompactSupport dc).abs.const_mul _)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (small x) (abs_nonneg _)
noncomputable abbrev StripDensityMassError := @helper_strip_mass

theorem helper_strip_uniform (p : ContDiff ℝ 2 ρ) (c : HasCompactSupport ρ)
    (mass : (∫ x, ρ x) = 1) (pos : ∀ x, 0 ≤ ρ x) (t e : P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : P → ℝ, ContDiff ℝ 2 H →
      (∀ x, D t (D e H) x = 0) → (∀ x, |H x| ≤ δ) →
      let σ := fun x => ρ x * (1 + D e H x)
      (1:ℝ)/2 < (∫ x, σ x) ∧
      ∀ (B : ℝ), 0 ≤ B → ∀ (g : P → ℝ), ContDiff ℝ 1 g →
        (∀ x ∈ tsupport ρ, |g x| ≤ B ∧ |D e g x| ≤ B ∧ |D t g x| ≤ 2*B) →
        |(∫ x, σ x * D t g x) / (∫ x, σ x) - (∫ x, ρ x * D t g x)| ≤ ε*B := by
  let A := ∫ x, |D e ρ x|
  let L := ∫ x, |D t ρ x| + |D e (D t ρ) x|
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), r*(1+A) < 1/2 ∧
      2*(r*(1+A)*L + 2*(r*(1+A))) ≤ ε := by
    have u : Tendsto (fun r : ℝ => r*(1+A)) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.mul_const (1+A)
    have v := ((u.mul_const L).add (u.const_mul 2)).const_mul 2
    filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      v.eventually (gt_mem_nhds (by simpa using hε : 2*(0*L+2*0)<ε))] with r hr h
    exact ⟨hr,le_of_lt h⟩
  obtain ⟨δ,hδ,hs,hl⟩ := (eventually_mem_nhdsWithin.and ev).exists
  have hd : 0 < δ := hδ
  have hle : δ ≤ δ*(1+A) := by nlinarith
  refine ⟨δ,hd,?_⟩
  intro H w z small σ
  have h : Continuous (D e H) := (w.continuous_fderiv (by decide)).clm_apply continuous_const
  have ip := p.continuous.integrable_of_hasCompactSupport c (μ := volume)
  have hz : |(∫ x, σ x) - 1| ≤ δ*(1+A) := by
    have id : σ = fun x => ρ x + ρ x * D e H x := by ext x; simp [σ,mul_add]
    have iz : Integrable (fun x => ρ x * D e H x) := (p.continuous.mul h).integrable_of_hasCompactSupport c.mul_right
    rw [id, integral_add ip iz,
      mass, add_sub_cancel_left]
    exact (helper_strip_mass (p.of_le (by decide)) c (w.of_le (by decide)) e small).trans
      (show δ*A ≤ _ by nlinarith)
  refine ⟨by linarith [(abs_le.mp hz).1],?_⟩
  intro B hb g q bound
  have r : Continuous (D t g) := (q.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hm : |∫ x, ρ x * D t g x| ≤ 2*B := by
    have eq : (∫ x, ρ x * (2*B)) = 2*B := by rw [integral_mul_const, mass, one_mul]
    apply le_trans _ eq.le
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (ip.mul_const _)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos x)]
    by_cases hx : x ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (bound x hx).2.2 (pos x)
    · have he : ρ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [he]
  have err := helper_strip_error p c q w z (hd.le.trans hle)
    (fun x => (small x).trans hle) (fun x hx => ⟨(bound x hx).1,(bound x hx).2.1⟩)
  have sum : (∫ x, σ x * D t g x) =
      (∫ x, ρ x * D t g x) + ∫ x, ρ x * D e H x * D t g x := by
    have i : Integrable (fun x => ρ x * D t g x) :=
      (p.continuous.mul r).integrable_of_hasCompactSupport c.mul_right
    have j : Integrable (fun x => ρ x * D e H x * D t g x) :=
      ((p.continuous.mul h).mul r).integrable_of_hasCompactSupport c.mul_right.mul_right
    rw [← integral_add i j]
    apply integral_congr_ae
    filter_upwards with x
    simp [σ,mul_add,add_mul]
  rw [sum]
  exact helper_strip_normalize hb hε.le (hd.le.trans hle) hs.le hz hm err hl
noncomputable abbrev UniformStripReweighting := @helper_strip_uniform

theorem helper_strip_frequency (p : ContDiff ℝ 2 ρ) (c : HasCompactSupport ρ)
    (mass : (∫ x, ρ x) = 1) (pos : ∀ x, 0 ≤ ρ x) (t e : P)
    (l : P →L[ℝ] ℝ) (lt : l t = 0) (le : l e = 1)
    (W : ℝ → ℝ) (w : ContDiff ℝ 2 W) {C : ℝ} (hw : ∀ s, |W s| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, let σ := fun x => ρ x * (1 + deriv W (r * l x))
    (1:ℝ)/2 < (∫ x, σ x) ∧
    ∀ (B : ℝ), 0 ≤ B → ∀ (g : P → ℝ), ContDiff ℝ 1 g →
      (∀ x ∈ tsupport ρ, |g x| ≤ B ∧ |D e g x| ≤ B ∧ |D t g x| ≤ 2*B) →
      |(∫ x, σ x * D t g x) / (∫ x, σ x) - (∫ x, ρ x * D t g x)| ≤ ε*B := by
  obtain ⟨δ,hd,s⟩ := helper_strip_uniform p c mass pos t e hε
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (C/δ)] with r hr h
  let L := r • l
  let H := fun x => W (L x) / r
  have a : ContDiff ℝ 2 H := (w.comp L.contDiff).div_const r
  have b (x) : |H x| ≤ δ := by
    unfold H
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
    exact (hw _).trans ((div_le_iff₀ hd).mp h)
  have chain (f : ℝ → ℝ) (q : Differentiable ℝ f) (x v : P) :
      fderiv ℝ (f ∘ L) x v = deriv f (L x) * (r * l v) := by
    rw [fderiv_comp x (q _) (L.differentiable _),L.fderiv,ContinuousLinearMap.comp_apply]
    rw [fderiv_eq_deriv_mul]
    rfl
  have m : D e H = deriv W ∘ L := by
    ext x
    change fderiv ℝ (fun y => (W ∘ L) y / r) x e = deriv W (L x)
    simp only [div_eq_inv_mul, ← smul_eq_mul]
    rw [fderiv_fun_const_smul (show DifferentiableAt ℝ (W ∘ L) x from
      ((w.differentiable (by decide)).comp L.differentiable) x)]
    rw [ContinuousLinearMap.smul_apply, chain W (w.differentiable (by decide)),le,smul_eq_mul]
    field_simp
  have z (x) : D t (D e H) x = 0 := by
    rw [m]
    have u : ContDiff ℝ 1 (deriv W) := ContDiff.deriv' (n := 1) (w.of_le (by decide))
    change fderiv ℝ (deriv W ∘ L) x t = _
    rw [chain _ (u.differentiable one_ne_zero),lt,mul_zero,mul_zero]
  have res := s H a z b
  rw [m] at res
  exact res
noncomputable abbrev HighFrequencyStripAveraging := @helper_strip_frequency

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
