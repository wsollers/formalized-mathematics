import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripGluing
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Squared

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

local notation "P" => (Fin 2 → ℝ)
local notation "r" => (fun i : ℕ => (1/2 : ℝ)^i)
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))

def helper_strip_constraint (O : Set P) (B : ℝ) (a : P → ℝ) : Prop :=
  ContDiff ℝ 1 a ∧ ∀ x ∈ O, |a x| ≤ B ∧ |D 0 a x| ≤ B ∧ |D 1 a x| ≤ B
noncomputable abbrev BoundedFirstPartials := @helper_strip_constraint

def helper_strip_excludes (O : Set P) (B : ℝ) (f : P → ℝ) : Prop :=
  ∀ a b c : P → ℝ, helper_strip_constraint O B a → helper_strip_constraint O B b →
    helper_strip_constraint O B c → D 0 b = D 1 a →
    EqOn (D 0 f) (D 0 a + D 1 c) O → False
noncomputable abbrev ExcludesBoundedDivergence := @helper_strip_excludes

theorem helper_strip_compact {a : P → ℝ} (h : ContDiff ℝ 1 a) :
    ∃ B : ℝ, helper_strip_constraint (Icc (-1) 1) B a := by
  have k : IsCompact (Icc (-1:P) 1) := isCompact_Icc
  have t (i : Fin 2) : Continuous (D i a) :=
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨A,u⟩ := k.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨B,v⟩ := k.exists_bound_of_continuousOn (t 0).continuousOn
  obtain ⟨C,w⟩ := k.exists_bound_of_continuousOn (t 1).continuousOn
  refine ⟨max A (max B C),h,fun x hx => ?_⟩
  simp only [Real.norm_eq_abs] at u v w
  exact ⟨(u x hx).trans (le_max_left ..),
    (v x hx).trans ((le_max_left ..).trans (le_max_right ..)),
    (w x hx).trans ((le_max_right ..).trans (le_max_right ..))⟩
noncomputable abbrev FirstPartialsOnCompactSquare := @helper_strip_compact

theorem helper_strip_scale {O : Set P} {B : ℝ} {a : P → ℝ} (h : helper_strip_constraint O B a)
    {s : ℝ} (hs : 0 < s) :
    helper_strip_constraint O (s*B) (s • a) ∧ ∀ i, D i (s • a) = s • D i a := by
  have e (i) : D i (s • a) = s • D i a := by
    ext x
    change fderiv ℝ (s • a) x _ = _
    rw [fderiv_const_smul (h.1.differentiable one_ne_zero x)]
    rfl
  refine ⟨⟨contDiff_const.smul h.1, fun x hx => ?_⟩,e⟩
  obtain ⟨u,v,w⟩ := h.2 x hx
  rw [e,e]
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs]
  exact ⟨mul_le_mul_of_nonneg_left u hs.le,mul_le_mul_of_nonneg_left v hs.le,
    mul_le_mul_of_nonneg_left w hs.le⟩
noncomputable abbrev ScaleFirstPartials := @helper_strip_scale

theorem helper_strip_global {C : ℝ}
    (localData : ∀ O : Set P, IsOpen O → O.Nonempty → ∀ B : ℝ, 0 ≤ B →
      ∃ f : P → ℝ, ContDiff ℝ 1 f ∧ Function.support f ⊆ O ∧
      (∀ x, |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C) ∧ helper_strip_excludes O B f) :
    ¬ (∀ F : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 1 F → definition_10_42_div F = 0 →
      ∃ G, ContDiff ℝ 2 G ∧ F = definition_10_42_curl G) := by
  intro h
  obtain ⟨O,o,d⟩ := helper_strip_windows
  have ex (i : ℕ) := localData (O i) (o i).1 (o i).2.1 ((r i)⁻¹*i) (by positivity)
  choose f hf sf bf bad using ex
  obtain ⟨F,w,q⟩ := helper_strip_glue d f hf sf bf
  obtain ⟨u,v,hu,hv,p⟩ := helper_planar_necessity h w
  have cd {y : P → ℝ} (z : ContDiff ℝ 2 y) (i : Fin 2) : ContDiff ℝ 1 (D i y) :=
    (z.fderiv_right (by decide)).clm_apply contDiff_const
  obtain ⟨A,j⟩ := helper_strip_compact (cd hu 0)
  obtain ⟨B,k⟩ := helper_strip_compact (cd hu 1)
  obtain ⟨E,l⟩ := helper_strip_compact (cd hv 0)
  obtain ⟨i,hi⟩ := exists_nat_gt (max A (max B E))
  simp only [max_lt_iff] at hi
  have sub {g : P → ℝ} {R : ℝ} (hg : helper_strip_constraint (Icc (-1) 1) R g)
      (lt : R < i) : helper_strip_constraint (O i) i g := by
    refine ⟨hg.1,fun x hx => ?_⟩
    obtain ⟨a,b,c⟩ := hg.2 x ((o i).2.2 hx)
    exact ⟨a.trans lt.le,b.trans lt.le,c.trans lt.le⟩
  have hr : 0 < (r i)⁻¹ := by positivity
  obtain ⟨a,da⟩ := helper_strip_scale (sub j hi.1) hr
  obtain ⟨b,db⟩ := helper_strip_scale (sub k hi.2.1) hr
  obtain ⟨c,dc⟩ := helper_strip_scale (sub l hi.2.2) hr
  apply bad i _ _ _ a b c
  · rw [db,da,show D 0 (D 1 u) = D 1 (D 0 u) from
      funext fun x => theorem_10_20_mixed hu.contDiffAt 0 1]
  rw [da,dc]
  intro x hx
  have eq : f i =ᶠ[𝓝 x] (r i)⁻¹ • (D 0 u + D 1 v) := by
    filter_upwards [(o i).1.mem_nhds hx] with y hy
    change f i y = (r i)⁻¹ * (D 0 u y + D 1 v y)
    rw [← show F y = D 0 u y + D 1 v y from p y,q i hy]
    exact (inv_mul_cancel_left₀ (by positivity : r i ≠ 0) _).symm
  change fderiv ℝ (f i) x _ = _
  have de : DifferentiableAt ℝ (D 0 u + D 1 v) x := ((cd hu 0).add (cd hv 1)).differentiable one_ne_zero x
  rw [eq.fderiv_eq, fderiv_const_smul de,
    fderiv_add ((cd hu 0).differentiable one_ne_zero x) ((cd hv 1).differentiable one_ne_zero x)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,smul_add,Pi.add_apply,
    Pi.smul_apply]
  rw [theorem_10_20_mixed (hv.contDiffAt (x := x)) 0 1]
noncomputable abbrev LocalObstructionsRefuteVectorPotential := @helper_strip_global

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
