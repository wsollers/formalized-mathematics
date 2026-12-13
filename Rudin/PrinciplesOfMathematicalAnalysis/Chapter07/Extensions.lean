import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Integration
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Ascoli
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorIntegral
import Mathlib.Topology.UniformSpace.Ascoli

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

theorem exercise_7_15 {f : ℝ → ℝ}
    (E : UniformEquicontinuous (fun n : ℕ => fun t : Icc (0:ℝ) 1 => f ((n+1:ℝ)*t))) :
    ∀ x : ℝ, 0 ≤ x → f x = f 0 := by
  intro x hx
  by_contra h
  obtain ⟨δ,p,H⟩ := Metric.uniformEquicontinuous_iff.mp E _ (dist_pos.mpr h)
  obtain ⟨n,N⟩ := exists_nat_gt (x / min δ 1)
  have P : 0 < (n+1:ℝ) := by positivity
  have L := (div_lt_iff₀ P).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ (lt_min p zero_lt_one)).mp (N.trans (lt_add_one _)) :
      x < min δ 1 * (n+1:ℝ))
  let t : Icc (0:ℝ) 1 := ⟨x/(n+1),by exact ⟨by positivity,(lt_min_iff.mp L).2.le⟩⟩
  have R := H t ⟨0,by simp⟩ (by
    change dist (x / (n+1:ℝ)) 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact (lt_min_iff.mp L).1) n
  simpa [t,mul_div_cancel₀ _ P.ne'] using R
noncomputable abbrev EquicontinuousDilates := @exercise_7_15

theorem exercise_7_16 [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {u : ℕ → X → Y} {f : X → Y} (E : UniformEquicontinuous u)
    (T : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    TendstoUniformly u f atTop :=
  UniformFun.tendsto_iff_tendstoUniformly.mp
    ((E.equicontinuous.tendsto_uniformFun_iff_pi atTop f).mpr (tendsto_pi_nhds.mpr T))
noncomputable abbrev EquicontinuousPointwiseLimit := @exercise_7_16

open Chapter06

theorem exercise_7_17 {k : ℕ} {α : ℝ → ℝ}
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin k)} {f : ℝ → EuclideanSpace ℝ (Fin k)}
    (H : ∀ n, VectorIntegrable (u n) α a b) (T : TendstoUniformlyOn u f atTop (Icc a b)) :
    VectorIntegrable f α a b ∧
    Tendsto (fun n => VectorIntegral (u n) α a b) atTop (𝓝 (VectorIntegral f α a b)) := by
  have R (i : Fin k) := theorem_7_16_real (f := fun t => f t i) (fun n => H n i)
    (Metric.tendstoUniformlyOn_iff.mpr (by
      intro ε he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp T ε he] with n hn t ht
      exact (PiLp.dist_apply_le _ _ i).trans_lt (hn t ht)))
  exact ⟨fun i => (R i).1, (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun i => (R i).2))⟩
noncomputable abbrev MetricExtensions := @exercise_7_17

theorem exercise_7_18 {u : ℕ → ℝ → ℝ} {M : ℝ}
    (H : ∀ n, RiemannIntegrable (u n) a b)
    (B : ∀ n t, t ∈ Icc a b → |u n t| ≤ M) :
    ∃ (k : ℕ → ℕ) (f : Icc a b → ℝ), StrictMono k ∧
      TendstoUniformly (fun n (t : Icc a b) => IntegralPrimitive (u (k n)) a t) f atTop := by
  let v := fun n (t : Icc a b) => IntegralPrimitive (u n) a t
  have P := (abs_nonneg _).trans (B 0 _ (left_mem_Icc.mpr (H 0).1))
  have E : UniformEquicontinuous v := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε he
    obtain ⟨δ,p,D⟩ := helper_budget M he
    refine ⟨δ,p,fun x y h i => (theorem_6_20_lipschitz (H i) (B i) x.2 y.2).trans_lt ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h.le P).trans_lt D
  apply (theorem_7_25 _ E).2
  intro t
  refine ⟨M*(t.val-a)+1, fun i => ?_⟩
  exact (theorem_6_12_d (theorem_6_12_c (H i) t.2.1 t.2.2).1
    (fun z hz => B i z (Icc_subset_Icc le_rfl t.2.2 hz))).trans_lt (lt_add_one _)
noncomputable abbrev PrimitiveSubsequence := @exercise_7_18
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
