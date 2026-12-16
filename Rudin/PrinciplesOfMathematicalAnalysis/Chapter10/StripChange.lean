import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripWeights
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripProfile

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

theorem helper_strip_normalized (p : ContDiff ℝ 2 ρ) (k : HasCompactSupport ρ)
    (s : tsupport ρ ⊆ O) (b : ∀ x, 0 ≤ ρ x) (m : 0 < ∫ x, ρ x) :
    den O ((∫ x, ρ x)⁻¹ • ρ) ∧ tsupport ((∫ x, ρ x)⁻¹ • ρ) ⊆ tsupport ρ ∧
    ∀ g, avg ((∫ x, ρ x)⁻¹ • ρ) g = avg ρ g / (∫ x, ρ x) := by
  have sub : tsupport ((∫ x, ρ x)⁻¹ • ρ) ⊆ tsupport ρ :=
    tsupport_smul_subset_right (fun _ => (∫ x, ρ x)⁻¹) ρ
  refine ⟨⟨contDiff_const.smul p,k.mono' (fun x h => sub (subset_closure h)),sub.trans s,
    fun x => mul_nonneg (inv_nonneg.mpr m.le) (b x),?_⟩,sub,fun g => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,inv_mul_cancel₀ m.ne']
  · simp only [helper_strip_mean,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,div_eq_inv_mul]
noncomputable abbrev NormalizeSmoothDensity := @helper_strip_normalized

theorem helper_strip_start (o : IsOpen O) (ne : O.Nonempty) : ∃ ρ, den O ρ := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨v,s,k,h,a,u⟩ := exists_contDiff_tsupport_subset (n := 2) (o.mem_nhds hx)
  have b : 0 ≤ v := fun y => (a (mem_range_self y)).1
  have p : 0 < ∫ x, v x := h.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k b
    (u.trans_ne one_ne_zero)
  exact ⟨_,(helper_strip_normalized h k s b p).1⟩
noncomputable abbrev DensityInsideOpenSet := @helper_strip_start

theorem helper_strip_change (p : den O ρ) (ht : |t| ≤ 1)
    {K W : ℝ → ℝ} {C : ℝ} (k : ContDiff ℝ 2 K) (w : ContDiff ℝ 2 W)
    (kp : ∀ x, 0 ≤ K x) (dw : ∀ x, deriv W x = K x - 1) (hw : ∀ x, |W x| ≤ C)
    (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ σ, den O σ ∧ step O t ε ρ σ ∧
      tsupport σ ⊆ tsupport ρ ∧ ∀ x ∈ tsupport σ, r * dir t x ∈ tsupport K := by
  have u : dir t (e 1 - t • e 0) = 0 := by simp [Pi.single_apply]
  have v : dir t (e 0) = 1 := by simp [Pi.single_apply]
  have h := helper_strip_frequency p.1 p.2.1 p.2.2.2.2 p.2.2.2.1 _ _ _ u v W w hw hε
  simp only [dw,show ∀ z : ℝ, 1+(z-1)=z by intro z; ring] at h
  filter_upwards [h] with r hr
  let l := fun x => r * dir t x
  have a : ContDiff ℝ 2 l := contDiff_const.mul (dir t).contDiff
  let q := ρ * (K ∘ l)
  have sub : tsupport q ⊆ tsupport ρ := tsupport_mul_subset_left
  have m : 0 < ∫ x, q x := lt_trans (by norm_num : (0:ℝ)<1/2) hr.1
  obtain ⟨d,s,y⟩ := helper_strip_normalized (show ContDiff ℝ 2 q from p.1.mul (k.comp a))
    p.2.1.mul_right (sub.trans p.2.2.1) (fun x => mul_nonneg (p.2.2.2.1 x) (kp _)) m
  refine ⟨_,d,?_,s.trans sub,?_⟩
  · intro B hb g j
    have z (x) (hx : x ∈ tsupport ρ) := j.2 x (p.2.2.1 hx)
    have b := hr.2 B hb g j.1 (fun x hx => ⟨(z x hx).1,(z x hx).2.1,by
      rw [map_sub,map_smul,smul_eq_mul,sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg,abs_mul]
      have l1 := mul_le_mul ht (z x hx).2.1 (abs_nonneg _) zero_le_one
      linarith [(z x hx).2.2]⟩)
    change |avg q (fun x => fderiv ℝ g x (e 1 - t • e 0)) / (∫ x, q x) - avg ρ (fun x => fderiv ℝ g x (e 1 - t • e 0))| ≤ _ at b
    rw [← y,helper_weight_direction d j.1,helper_weight_direction p j.1] at b
    convert b using 2
    ring
  · have z : tsupport q ⊆ l ⁻¹' tsupport K := by
      apply closure_minimal _ (isClosed_closure.preimage a.continuous)
      intro x hx
      exact subset_closure (show l x ∈ Function.support K from
        fun h0 => hx (by simp [q,h0]))
    exact fun x hx => z (s hx)
noncomputable abbrev ChangeDensityAlongStrips := @helper_strip_change

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
