import Lee.IntroductionToSmoothManifolds.Chapter14.Alternation

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.Chapter16

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

def p446_l15 (μ : (Fin n → V) → ℝ) : Prop :=
  ∀ (T : V →ₗ[ℝ] V) (v : Fin n → V), μ (T ∘ v) = |LinearMap.det T| * μ v
abbrev DensityLaw := @p446_l15

def proposition_16_35_a (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ ((Fin n → V) → ℝ) where
  carrier := {μ | p446_l15 μ}
  zero_mem' := by
    intro T v
    exact (mul_zero _).symm
  add_mem' := by
    intro μ ν hμ hν T v
    change μ (T ∘ v) + ν (T ∘ v) = |LinearMap.det T| * (μ v + ν v)
    rw [hμ T v, hν T v, mul_add]
  smul_mem' := by
    intro a μ hμ T v
    change a * μ (T ∘ v) = |LinearMap.det T| * (a * μ v)
    rw [hμ T v, mul_left_comm]
abbrev DensitySpace := @proposition_16_35_a

theorem proposition_16_35_b (e : Module.Basis (Fin n) ℝ V) {μ ν : (Fin n → V) → ℝ}
    (hμ : p446_l15 μ) (hν : p446_l15 ν) (he : μ e = ν e) : μ = ν := by
  funext v
  let T : V →ₗ[ℝ] V := e.constr ℝ v
  have ht : T ∘ e = v := by funext i; simp [T]
  calc
    μ v = μ (T ∘ e) := by rw [ht]
    _ = |LinearMap.det T| * μ e := hμ T e
    _ = |LinearMap.det T| * ν e := by rw [he]
    _ = ν (T ∘ e) := (hν T e).symm
    _ = ν v := by rw [ht]
abbrev DensityDeterminedByBasis := @proposition_16_35_b

theorem proposition_16_35_c (e : Module.Basis (Fin n) ℝ V) (ω : AlternatingMap ℝ V ℝ (Fin n)) :
    p446_l15 (fun v => |ω v|) := by
  intro T v
  change |ω (T ∘ v)| = |LinearMap.det T| * |ω v|
  rw [Chapter14.proposition_14_9 e ω T v, abs_mul]
abbrev AbsoluteTopFormDensity := @proposition_16_35_c

end Lee.IntroductionToSmoothManifolds.Chapter16
