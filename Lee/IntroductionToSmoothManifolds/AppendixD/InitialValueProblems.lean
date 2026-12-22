import Lee.IntroductionToSmoothManifolds.AppendixC.TotalDerivatives
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.AppendixD

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {J : Set ℝ}
  {V : E → E} {f g : ℝ → E} {t₀ : ℝ}

theorem theorem_D_4 (hV : LocallyLipschitzOn U V) (hJ : OrdConnected J) (h₀ : t₀ ∈ J)
    (hf : ∀ t ∈ J, HasDerivAt f (V (f t)) t ∧ f t ∈ U)
    (hg : ∀ t ∈ J, HasDerivAt g (V (g t)) t ∧ g t ∈ U) (he : f t₀ = g t₀) : EqOn f g J := by
  intro t ht
  have hseg : uIcc t₀ t ⊆ J := hJ.uIcc_subset h₀ ht
  have hfc : ContinuousOn f (uIcc t₀ t) := HasDerivAt.continuousOn fun s hs => (hf s (hseg hs)).1
  have hgc : ContinuousOn g (uIcc t₀ t) := HasDerivAt.continuousOn fun s hs => (hg s (hseg hs)).1
  let K := (f '' uIcc t₀ t) ∪ (g '' uIcc t₀ t)
  have hK : IsCompact K := (isCompact_uIcc.image_of_continuousOn hfc).union
    (isCompact_uIcc.image_of_continuousOn hgc)
  have hKU : K ⊆ U := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hf s (hseg hs)).2
    · exact (hg s (hseg hs)).2
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK (hV.mono hKU)
  have hfm : ∀ s ∈ uIcc t₀ t, f s ∈ K := fun s hs => Or.inl ⟨s, hs, rfl⟩
  have hgm : ∀ s ∈ uIcc t₀ t, g s ∈ K := fun s hs => Or.inr ⟨s, hs, rfl⟩
  rcases le_total t₀ t with h | h
  · have hi : Ico t₀ t ⊆ uIcc t₀ t := Ico_subset_Icc_self.trans Icc_subset_uIcc
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => K)
      (fun _ _ => hC) (hfc.mono Icc_subset_uIcc)
      (fun s hs => (hf s (hseg (hi hs))).1.hasDerivWithinAt) (fun s hs => hfm s (hi hs))
      (hgc.mono Icc_subset_uIcc)
      (fun s hs => (hg s (hseg (hi hs))).1.hasDerivWithinAt) (fun s hs => hgm s (hi hs))
      he (show t ∈ Icc t₀ t from ⟨h, le_rfl⟩)
  · have hi : Ioc t t₀ ⊆ uIcc t₀ t := Ioc_subset_Icc_self.trans Icc_subset_uIcc'
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => K)
      (fun _ _ => hC) (hfc.mono Icc_subset_uIcc')
      (fun s hs => (hf s (hseg (hi hs))).1.hasDerivWithinAt) (fun s hs => hfm s (hi hs))
      (hgc.mono Icc_subset_uIcc')
      (fun s hs => (hg s (hseg (hi hs))).1.hasDerivWithinAt) (fun s hs => hgm s (hi hs))
      he (show t ∈ Icc t t₀ from ⟨le_rfl, h⟩)
abbrev AutonomousUniqueness := @theorem_D_4

theorem theorem_D_1_b (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hJ : OrdConnected J) (h₀ : t₀ ∈ J)
    (hf : ∀ t ∈ J, HasDerivAt f (V (f t)) t ∧ f t ∈ U)
    (hg : ∀ t ∈ J, HasDerivAt g (V (g t)) t ∧ g t ∈ U) (he : f t₀ = g t₀) : EqOn f g J :=
  theorem_D_4 (AppendixC.corollary_C_30 hU hV) hJ h₀ hf hg he
abbrev SmoothFieldUniqueness := @theorem_D_1_b

theorem theorem_D_6_b {T : Set ℝ} {W : ℝ × E → E} (hT : IsOpen T) (hU : IsOpen U)
    (hW : ContDiffOn ℝ 1 W (T ×ˢ U)) (hJ : OrdConnected J) (hJT : J ⊆ T) (h₀ : t₀ ∈ J)
    (hf : ∀ t ∈ J, HasDerivAt f (W (t, f t)) t ∧ f t ∈ U)
    (hg : ∀ t ∈ J, HasDerivAt g (W (t, g t)) t ∧ g t ∈ U) (he : f t₀ = g t₀) : EqOn f g J := by
  let A := fun p : ℝ × E => ((1 : ℝ), W p)
  have hA : ContDiffOn ℝ 1 A (T ×ˢ U) := contDiffOn_const.prodMk hW
  have heq : EqOn (fun t => (t, f t)) (fun t => (t, g t)) J :=
    theorem_D_1_b (hT.prod hU) hA hJ h₀
      (fun t ht => ⟨(hasDerivAt_id' t).prodMk (hf t ht).1, hJT ht, (hf t ht).2⟩)
      (fun t ht => ⟨(hasDerivAt_id' t).prodMk (hg t ht).1, hJT ht, (hg t ht).2⟩)
      (Prod.ext rfl he)
  exact fun _ ht => congrArg Prod.snd (heq ht)
abbrev TimeDependentUniqueness := @theorem_D_6_b

theorem exercise_D_7_a (x₀ : ℝ) :
    let x := fun t : ℝ => x₀ / (1 - x₀ * t)
    x 0 = x₀ ∧ ∀ t, 0 < 1 - x₀ * t → HasDerivAt x (x t ^ 2) t := by
  dsimp only
  refine ⟨by simp, ?_⟩
  intro t ht
  have hd := ((hasDerivAt_id' t).const_mul x₀).const_sub 1
  refine ((hasDerivAt_const t x₀).fun_div hd ht.ne').congr_deriv ?_
  rw [div_pow]
  ring
abbrev QuadraticGrowth := @exercise_D_7_a

theorem exercise_D_7_b (x₀ : ℝ) (hx : 0 < x₀) :
    let x := fun t : ℝ => Real.sqrt (x₀ ^ 2 + 2 * t)
    x 0 = x₀ ∧ ∀ t, 0 < x₀ ^ 2 + 2 * t → HasDerivAt x (1 / x t) t := by
  dsimp only
  refine ⟨by rw [mul_zero, add_zero, Real.sqrt_sq hx.le], ?_⟩
  intro t ht
  have hd := ((hasDerivAt_id' t).const_mul 2).const_add (x₀ ^ 2)
  refine (hd.sqrt ht.ne').congr_deriv ?_
  have hn : Real.sqrt (x₀ ^ 2 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp <;> ring
abbrev ReciprocalGrowth := @exercise_D_7_b

theorem exercise_D_7_c (x₀ y₀ : ℝ) :
    let x := fun t : ℝ => x₀ + y₀ * t + t ^ 2 / 2
    let y := fun t : ℝ => y₀ + t
    x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, HasDerivAt x (y t) t ∧ HasDerivAt y 1 t := by
  dsimp only
  refine ⟨by simp, by simp, fun t => ⟨?_, (hasDerivAt_id' t).const_add y₀⟩⟩
  have hd := hasDerivAt_id' t
  refine (((hd.const_mul y₀).const_add x₀).add ((hd.pow 2).div_const 2)).congr_deriv ?_
  norm_num <;> ring
abbrev ConstantAcceleration := @exercise_D_7_c

theorem exercise_D_7_d (x₀ y₀ : ℝ) :
    let x := fun t : ℝ => x₀ * Real.exp t
    let y := fun t : ℝ => y₀ * Real.exp (2 * t)
    x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, HasDerivAt x (x t) t ∧ HasDerivAt y (2 * y t) t := by
  dsimp only
  refine ⟨by simp, by simp, fun t => ⟨(Real.hasDerivAt_exp t).const_mul x₀, ?_⟩⟩
  exact (((hasDerivAt_id' t).const_mul 2).exp.const_mul y₀).congr_deriv (by ring)
abbrev IndependentExponentials := @exercise_D_7_d

theorem exercise_D_7_e (x₀ y₀ : ℝ) :
    let x := fun t : ℝ => x₀ * Real.cos t - y₀ * Real.sin t
    let y := fun t : ℝ => x₀ * Real.sin t + y₀ * Real.cos t
    x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, HasDerivAt x (-y t) t ∧ HasDerivAt y (x t) t := by
  dsimp only
  refine ⟨by simp, by simp, ?_⟩
  intro t
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  exact ⟨((hc.const_mul x₀).sub (hs.const_mul y₀)).congr_deriv (by ring),
    ((hs.const_mul x₀).add (hc.const_mul y₀)).congr_deriv (by ring)⟩
abbrev UniformRotation := @exercise_D_7_e

theorem exercise_D_7_f (x₀ y₀ : ℝ) :
    let x := fun t : ℝ => Real.exp (-t) * (x₀ * Real.cos t + y₀ * Real.sin t)
    let y := fun t : ℝ => Real.exp (-t) * (y₀ * Real.cos t - x₀ * Real.sin t)
    x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, HasDerivAt x (-x t + y t) t ∧ HasDerivAt y (-x t - y t) t := by
  dsimp only
  refine ⟨by simp, by simp, ?_⟩
  intro t
  have hd := (hasDerivAt_id' t).neg.exp
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  constructor
  · refine (hd.mul ((hc.const_mul x₀).add (hs.const_mul y₀))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  · refine (hd.mul ((hc.const_mul y₀).sub (hs.const_mul x₀))).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
abbrev DampedRotation := @exercise_D_7_f

theorem exercise_D_7_g (x₀ y₀ : ℝ) :
    let x := fun t : ℝ => x₀ + t
    let y := fun t : ℝ => y₀ + (Real.arctan (x t) - Real.arctan x₀)
    x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, HasDerivAt x 1 t ∧ HasDerivAt y (1 / (1 + x t ^ 2)) t := by
  dsimp only
  refine ⟨by simp, by simp, ?_⟩
  intro t
  have hd := (hasDerivAt_id' t).const_add x₀
  exact ⟨hd, ((hd.arctan.sub_const (Real.arctan x₀)).const_add y₀).congr_deriv (mul_one _)⟩
abbrev ArctangentTrajectory := @exercise_D_7_g

end Lee.IntroductionToSmoothManifolds.AppendixD
