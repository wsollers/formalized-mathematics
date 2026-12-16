import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripCutoff
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripChange

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter Topology
local notation "P" => (Fin 2 → ℝ)
local notation "e" i:max => (Pi.single (i : Fin 2) (1:ℝ))
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))
local notation "avg" => helper_strip_mean
local notation "den" => helper_strip_density
local notation "step" => helper_strip_transition
local notation "con" => helper_strip_constraint
variable {O : Set P} {ρ σ f g : P → ℝ} {B t ε : ℝ}

local notation "dir" => (fun (s : ℝ) => ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ) +
  s • (ContinuousLinearMap.proj 1 : P →L[ℝ] ℝ)))

theorem helper_wave_derivative (H χ : P → ℝ) (h : ContDiff ℝ 1 H) (c : ContDiff ℝ 1 χ)
    (x v : P) : fderiv ℝ (χ*H) x v =
    χ x * fderiv ℝ H x v + H x * fderiv ℝ χ x v := by
  rw [fderiv_mul (c.differentiable one_ne_zero x) (h.differentiable one_ne_zero x)]
  simp
noncomputable abbrev WaveProductRule := @helper_wave_derivative

theorem helper_wave_linear {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (v : P) :
    |a*v 0 + b*v 1| ≤ 4*‖v‖ := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h (i : Fin 2) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  linarith [mul_le_mul ha (h 0) (abs_nonneg _) (by norm_num),
    mul_le_mul hb (h 1) (abs_nonneg _) (by norm_num)]
noncomputable abbrev TwoCoordinateBound := @helper_wave_linear

theorem helper_wave {H : ℝ → ℝ} {χ : P → ℝ} {b C δ : ℝ}
    (h : ContDiff ℝ 2 H) (bH : ∀ x, |H x| ≤ C ∧ |deriv H x| ≤ C)
    (c : ContDiff ℝ 2 χ) (k : HasCompactSupport χ) (a : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ 1) (hb : |b| ≤ 2) (hd : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, ∃ f : P → ℝ, ContDiff ℝ 1 f ∧ tsupport f ⊆ tsupport χ ∧
      (∀ x, |f x| ≤ δ ∧ ‖fderiv ℝ f x‖ ≤ 1+4*C) ∧
      ∀ x, (∀ᶠ y in 𝓝 x, χ y = 1) → deriv H (r * dir t x) = 1 →
        ∀ v, fderiv ℝ f x v = b*(v 0 + t*v 1) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (bH 0).1
  obtain ⟨M,hM⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by decide))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((2*C)/δ),
    eventually_ge_atTop (2*C*M)] with r hr hl hu
  let L := r • dir t
  let g := fun x => (b/r) • (H ∘ L) x
  have hh : ContDiff ℝ 1 H := h.of_le (by decide)
  have cg : ContDiff ℝ 1 g := (show ContDiff ℝ 1 (fun _ : P => b/r) from contDiff_const).smul (hh.comp L.contDiff)
  have cq : ContDiff ℝ 1 χ := c.of_le (by decide)
  have vg (x) : |g x| ≤ (2*C)/r := by
    simp only [g,smul_eq_mul,abs_mul,abs_div,abs_of_pos hr,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul hb (bH _).1 (abs_nonneg _) (by norm_num)) hr.le
  have dg (x v) : fderiv ℝ g x v = b * deriv H (r * dir t x) * (v 0 + t*v 1) := by
    have hL := (h.differentiable (by decide)).comp L.differentiable
    unfold g
    rw [fderiv_fun_const_smul (hL x),ContinuousLinearMap.smul_apply,
      fderiv_comp x (h.differentiable (by decide) _) (L.differentiable _),L.fderiv,
      ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
    change b/r * (deriv H (r * dir t x) * (r * (v 0 + t*v 1))) = _
    field_simp
  refine ⟨χ*g,cq.mul cg,tsupport_mul_subset_left,fun x => ⟨?_,?_⟩,?_⟩
  · rw [Pi.mul_apply,abs_mul,abs_of_nonneg (a x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a x).2).trans
      ((vg x).trans ((div_le_iff₀ hr).mpr (by rw [mul_comm δ r]; exact (div_le_iff₀ hd).mp hl)))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Real.norm_eq_abs,helper_wave_derivative g χ cg cq,dg]
    apply (abs_add_le _ _).trans
    have h1 : |b * deriv H (r * dir t x)| ≤ 2*C := by
      rw [abs_mul]; exact mul_le_mul hb (bH _).2 (abs_nonneg _) (by norm_num)
    have h2 : |v 0 + t*v 1| ≤ 2*‖v‖ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
      have h3 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
      linarith [mul_le_mul ht h3 (abs_nonneg _) zero_le_one]
    rw [abs_mul,abs_of_nonneg (a x).1,abs_mul (b * _),abs_mul (g x)]
    have main := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have q : |fderiv ℝ χ x v| ≤ M*‖v‖ :=
      ((fderiv ℝ χ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
    have tiny : 2*C/r*M ≤ 1 := by rw [div_mul_eq_mul_div]; exact (div_le_one hr).mpr hu
    have z := mul_le_mul (vg x) q (abs_nonneg _) (by positivity)
    apply (add_le_add ((mul_le_of_le_one_left (by positivity) (a x).2).trans main) z).trans
    linarith [mul_le_mul_of_nonneg_right tiny (norm_nonneg v)]
  · intro x hx eq v
    have q : χ * g =ᶠ[𝓝 x] g := by filter_upwards [hx] with y hy; simp [hy]
    rw [q.fderiv_eq,dg,eq,mul_one]
noncomputable abbrev LocalizedStripWave := @helper_wave

theorem helper_wave_increment {K W H : ℝ → ℝ} {C b η : ℝ}
    (k : ContDiff ℝ 2 K) (w : ContDiff ℝ 2 W) (h : ContDiff ℝ 2 H)
    (kp : ∀ x, 0 ≤ K x) (dw : ∀ x, deriv W x = K x - 1)
    (bd : ∀ x, |W x| ≤ C ∧ |H x| ≤ C ∧ |deriv H x| ≤ C)
    (sep : ∀ x ∈ tsupport K, ∀ᶠ y in 𝓝 x, deriv H y = 1)
    {U : Set P} (o : IsOpen U) (sub : tsupport ρ ⊆ U)
    (ht : |t| ≤ 1) (hb : |b| ≤ 2) (hε : 0 < ε) (hη : 0 < η)
    (p : den O ρ) (v : ℕ → P → ℝ) (N : ℕ) (hv : ∀ i ≤ N, den O (v i)) :
    ∃ (σ g : P → ℝ), den O σ ∧ step O t ε ρ σ ∧ tsupport σ ⊆ tsupport ρ ∧
      ContDiff ℝ 1 g ∧ tsupport g ⊆ U ∧
      (∀ x, |g x| ≤ η ∧ ‖fderiv ℝ g x‖ ≤ 1+4*C) ∧
      (∀ i ≤ N, |avg (v i) (D 0 g)| ≤ η) ∧
      ∀ x ∈ tsupport σ, ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ g y z = b * (z 0 + t*z 1) := by
  obtain ⟨χ,c,hc,hU,a,one⟩ := helper_strip_cutoff p.2.1 o sub
  let A := fun i => ∫ x, |D 0 (v i) x|
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i ∈ Iic N, δ*A i ≤ η := by
    apply (eventually_all_finite (finite_Iic N)).mpr
    intro i _
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((hi.mul_const (A i)).eventually (gt_mem_nhds (by simpa using hη : 0*A i < η))).mono
      fun _ hx => le_of_lt hx
  obtain ⟨δ,hd,hs,small⟩ := (eventually_mem_nhdsWithin.and
    (((show ∀ᶠ x in 𝓝[>] (0:ℝ), x < η from (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds)).and ev)).exists
  have hδ : 0 < δ := hd
  have u := helper_strip_change p ht k w kp dw (fun x => (bd x).1) hε
  have j := helper_wave h (fun x => (bd x).2) c hc a ht hb hδ
  obtain ⟨r,⟨σ,d,q,l,z⟩,g,cg,sg,bg,formula⟩ := (u.and j).exists
  refine ⟨σ,g,d,q,l,cg,sg.trans hU,fun x => ⟨(bg x).1.trans (le_of_lt hs),(bg x).2⟩,?_,?_⟩
  · intro i hi
    have m := hv i hi
    exact (helper_strip_mass (m.1.of_le (by decide)) m.2.1 cg (e 0)
      (fun x => (bg x).1)).trans (small i hi)
  · intro x hx
    have hχ : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, χ z = 1 := eventually_eventually_nhds.mpr (one x (l hx))
    have hl : Continuous (fun y => r * dir t y) := continuous_const.mul (dir t).continuous
    filter_upwards [hχ,hl.continuousAt.eventually (sep _ (z x hx))] with y hy hz
    exact formula y hy hz
noncomputable abbrev OneNestedStripStep := @helper_wave_increment

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
