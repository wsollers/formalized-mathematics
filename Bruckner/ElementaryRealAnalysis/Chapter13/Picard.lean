import Bruckner.ElementaryRealAnalysis.Chapter13.PicardContraction

/-! Picard's theorem. The Picard–Lindelöf fixed point lies in C₁. Uniqueness is on
the entire interval among *all* solutions in D, including those not
initially known to take their values in the smaller rectangle. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter11 Picard
open scoped NNReal

variable {D : Set (Rn 2)} {f : ℝ → ℝ → ℝ} {x₀ y₀ a b : ℝ} {M : ℝ≥0}

theorem p903_l17_unique (hl : LipschitzInY D f M) (hx : x₀ ∈ Ioo a b)
    {φ ψ : ℝ → ℝ} (hφ : PicardSolutionOn D f x₀ y₀ (Icc a b) φ)
    (hψ : PicardSolutionOn D f x₀ y₀ (Icc a b) ψ) : EqOn φ ψ (Icc a b) := by
  obtain ⟨_, h₁, hD₁, d₁⟩ := hφ
  obtain ⟨_, h₂, hD₂, d₂⟩ := hψ
  exact ODE_solution_unique_of_mem_Icc (v := f) (s := fun t => {y | !₂[t, y] ∈ D})
    (K := M) (fun t _ => hl t) hx
    (fun t ht => (d₁ t ht).continuousWithinAt)
    (fun t ht => (d₁ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => hD₁ t (Ioo_subset_Icc_self ht))
    (fun t ht => (d₂ t ht).continuousWithinAt)
    (fun t ht => (d₂ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => hD₂ t (Ioo_subset_Icc_self ht)) (h₁.trans h₂.symm)

abbrev PicardUniquenessOutsideTheChosenStrip := @p903_l17_unique

theorem p903_l18 (ho : IsOpen D) (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hl : LipschitzInY D f M) (h₀ : !₂[x₀, y₀] ∈ D) :
    ∃ d : ℝ, 0 < d ∧ ∃ φ, PicardIntegralOn D f x₀ y₀ (Icc (x₀ - d) (x₀ + d)) φ ∧
      ∀ ψ, PicardIntegralOn D f x₀ y₀ (Icc (x₀ - d) (x₀ + d)) ψ →
        EqOn ψ φ (Icc (x₀ - d) (x₀ + d)) := by
  obtain ⟨K, δ, hd, hm, _, hproper, hb⟩ := figure_13_6 ho h₀ hf M
  have hN := hproper.1
  have h := p902_l15 hf hl hN hb
  obtain ⟨u, hu, _⟩ := (p903_l17 h hm).2
  have hD : ∀ t ∈ Icc (x₀ - δ) (x₀ + δ), !₂[t, curve u t] ∈ D := by
    intro t ht
    have hv := curve_mem u t ht
    rw [Real.closedBall_eq_Icc] at hv
    exact hN ⟨ht, hv⟩
  have hi : PicardIntegralOn D f x₀ y₀ (Icc (x₀ - δ) (x₀ + δ)) (curve u) := by
    apply (p893_l09 ordConnected_Icc (center x₀ δ).property hf
      (curve_continuous u).continuousOn hD).mpr
    intro x hx
    have he : PicardSelfMap h u = u := hu
    calc
      curve u x = u.val ⟨x, hx⟩ := IccExtend_of_mem _ _ hx
      _ = (PicardSelfMap h u).val ⟨x, hx⟩ :=
        congrArg (fun v : ↥(PicardStrip (center x₀ δ) y₀ (K * δ)) => v.val ⟨x, hx⟩) he.symm
      _ = PicardOperator f x₀ y₀ (curve u) x := rfl
  have hd' : (0 : ℝ) < δ := hd
  exact ⟨δ, hd', curve u, hi, fun ψ hψ =>
    p903_l17_unique hl ⟨sub_lt_self _ hd', lt_add_of_pos_right _ hd'⟩
      ((p901_l17 hf).mpr hψ) ((p901_l17 hf).mpr hi)⟩

abbrev PicardUniqueLocalIntegralSolution := @p903_l18

theorem theorem_13_86 (ho : IsOpen D)
    (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hl : LipschitzInY D f M) (h₀ : !₂[x₀, y₀] ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ φ, PicardSolutionOn D f x₀ y₀ (Icc (x₀ - δ) (x₀ + δ)) φ ∧
      ∀ ψ, PicardSolutionOn D f x₀ y₀ (Icc (x₀ - δ) (x₀ + δ)) ψ →
        EqOn ψ φ (Icc (x₀ - δ) (x₀ + δ)) := by
  obtain ⟨δ, hd, φ, hi, hu⟩ := p903_l18 ho hf hl h₀
  exact ⟨δ, hd, φ, (p901_l17 hf).mpr hi, fun ψ hψ => hu ψ ((p901_l17 hf).mp hψ)⟩

abbrev PicardLocalExistenceAndUniqueness := @theorem_13_86

end Bruckner.ElementaryRealAnalysis.Chapter13
