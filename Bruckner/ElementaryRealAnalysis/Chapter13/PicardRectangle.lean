import Bruckner.ElementaryRealAnalysis.Chapter13.PicardEquation
import Mathlib.Tactic.Positivity

/-! §13.11.4. The closed sphere is a Euclidean closed ball, not its
boundary. Only an auxiliary neighborhood of the coordinate pair uses
the product metric. The rectangle may be flat when K = 0. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric Chapter11
open scoped NNReal Topology

variable {D : Set (Rn 2)} {f : ℝ → ℝ → ℝ} {x₀ y₀ r : ℝ} {M K δ : ℝ≥0}

abbrev definition_13_85 (D : Set (Rn 2)) (f : ℝ → ℝ → ℝ) (M : ℝ≥0) : Prop :=
  ∀ x : ℝ, LipschitzOnWith M (f x) {y | !₂[x, y] ∈ D}

abbrev LipschitzInY := definition_13_85

theorem p900_l25 (g : ℝ → ℝ) :
    LipschitzInY univ (fun _ => g) M ↔ LipschitzWith M g := by
  constructor
  · intro h
    exact LipschitzWith.of_dist_le_mul fun u v =>
      (h 0).dist_le_mul u (mem_univ _) v (mem_univ _)
  · exact fun h _ => h.lipschitzOnWith

abbrev VerticalLipschitzExtendsOneVariableLipschitz := @p900_l25

theorem p901_l06 :
    LipschitzInY D f M ↔ ∀ x y₂ y₁ : ℝ, !₂[x, y₂] ∈ D → !₂[x, y₁] ∈ D →
      |f x y₂ - f x y₁| ≤ (M : ℝ) * |y₂ - y₁| := by
  constructor
  · intro h x u v hu hv
    simpa only [Real.dist_eq] using (h x).dist_le_mul u hu v hv
  · intro h x
    exact LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      simpa only [Real.dist_eq] using h x u v hu hv

abbrev VerticalLipschitzAbsoluteDifference := @p901_l06

theorem p901_l23 (ho : IsOpen D) (h₀ : !₂[x₀, y₀] ∈ D) :
    ∃ r : ℝ, 0 < r ∧ closedBall (!₂[x₀, y₀] : Rn 2) r ⊆ D :=
  nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h₀)

abbrev PicardClosedSphereInsideDomain := @p901_l23

theorem p901_l24 (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hr : 0 < r) (hS : closedBall (!₂[x₀, y₀] : Rn 2) r ⊆ D) :
    ∃ K : ℝ≥0, IsGreatest ((fun z : Rn 2 => |f (z 0) (z 1)|) ''
      closedBall (!₂[x₀, y₀] : Rn 2) r) (K : ℝ) := by
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (!₂[x₀, y₀] : Rn 2) r).exists_isMaxOn
    ⟨_, mem_closedBall_self hr.le⟩ (hf.mono hS).abs
  refine ⟨⟨|f (z 0) (z 1)|, abs_nonneg _⟩, ⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hm hw

abbrev PicardMaximumOnTheClosedSphere := @p901_l24

set_option maxHeartbeats 800000 in
theorem p901_l26 (x₀ y₀ : ℝ) (hr : 0 < r) (K M : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ M * δ < 1 ∧
      (0 < (M : ℝ) → (δ : ℝ) < 1 / (M : ℝ)) ∧
      ∀ x y : ℝ, |x - x₀| ≤ δ → |y - y₀| ≤ (K : ℝ) * δ →
        (!₂[x, y] : Rn 2) ∈ closedBall (!₂[x₀, y₀] : Rn 2) r := by
  have hn : {p : ℝ × ℝ | (!₂[p.1, p.2] : Rn 2) ∈ closedBall (!₂[x₀, y₀] : Rn 2) r}
      ∈ 𝓝 (x₀, y₀) :=
    (Picard.coordinates.continuousAt (x := (x₀, y₀))).preimage_mem_nhds
      (closedBall_mem_nhds _ hr)
  obtain ⟨ε, hε, he⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hM : 0 < (M : ℝ) + 1 := by positivity
  obtain ⟨d, hd, hs⟩ := exists_between
    (lt_min (div_pos hε hK) (div_pos zero_lt_one hM))
  have heK := (lt_div_iff₀ hK).mp (lt_min_iff.mp hs).1
  have heM := (lt_div_iff₀ hM).mp (lt_min_iff.mp hs).2
  have hmd : (M : ℝ) * d < 1 := by nlinarith
  refine ⟨⟨d, hd.le⟩, hd, hmd, fun hm => (lt_div_iff₀ hm).mpr ?_, ?_⟩
  · change d * (M : ℝ) < 1
    rwa [mul_comm]
  · intro x y hx hy
    change |x - x₀| ≤ d at hx
    change |y - y₀| ≤ (K : ℝ) * d at hy
    change closedBall (x₀, y₀) ε ⊆ {p : ℝ × ℝ | (!₂[p.1, p.2] : Rn 2) ∈ closedBall (!₂[x₀, y₀] : Rn 2) r} at he
    apply he (a := (x,y))
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hx.trans (by nlinarith [mul_nonneg K.coe_nonneg hd.le]))
      (hy.trans (by nlinarith))

abbrev PicardRadiusWithStrictContractionFactor := @p901_l26

def p901_l29 (x₀ y₀ : ℝ) (K δ : ℝ≥0) : Set (Rn 2) :=
  {p | p 0 ∈ Icc (x₀ - δ) (x₀ + δ) ∧
    p 1 ∈ Icc (y₀ - ↑(K * δ)) (y₀ + ↑(K * δ))}

abbrev PicardRectangle := p901_l29

namespace Picard

theorem deviation {x c r : ℝ} (hx : x ∈ Icc (c - r) (c + r)) : |x - c| ≤ r := by
  rwa [← Real.closedBall_eq_Icc, mem_closedBall, Real.dist_eq] at hx

abbrev AbsoluteDeviationInsideSymmetricInterval := @deviation

def center (x₀ : ℝ) (δ : ℝ≥0) : Icc (x₀ - δ) (x₀ + δ) :=
  ⟨x₀, sub_le_self _ δ.coe_nonneg, le_add_of_nonneg_right δ.coe_nonneg⟩

abbrev SymmetricIntervalCenter := center

end Picard

theorem figure_13_6 (ho : IsOpen D) (h₀ : !₂[x₀, y₀] ∈ D)
    (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D) (M : ℝ≥0) :
    ∃ K δ : ℝ≥0, 0 < δ ∧ M * δ < 1 ∧
      !₂[x₀, y₀] ∈ PicardRectangle x₀ y₀ K δ ∧
      PicardRectangle x₀ y₀ K δ ⊂ D ∧
      ∀ z ∈ PicardRectangle x₀ y₀ K δ, |f (z 0) (z 1)| ≤ K := by
  obtain ⟨r, hr, hS⟩ := p901_l23 ho h₀
  obtain ⟨K, hK⟩ := p901_l24 hf hr hS
  obtain ⟨δ, hd, hm, _, hrect⟩ := p901_l26 x₀ y₀ hr K M
  have hN : PicardRectangle x₀ y₀ K δ ⊆ closedBall (!₂[x₀, y₀] : Rn 2) r := by
    intro z hz
    have he : (!₂[z 0, z 1] : Rn 2) = z := by
      ext i
      fin_cases i <;> rfl
    exact he ▸ hrect (z 0) (z 1) (Picard.deviation hz.1) (Picard.deviation hz.2)
  have hsub := hN.trans hS
  have hright : !₂[x₀ + δ, y₀] ∈ D := hsub
    ⟨right_mem_Icc.mpr ((Picard.center x₀ δ).property.1.trans
      (Picard.center x₀ δ).property.2), (Picard.center y₀ (K * δ)).property⟩
  have hproper : PicardRectangle x₀ y₀ K δ ⊂ D := by
    have hp : Continuous (fun t : ℝ => (!₂[t, y₀] : Rn 2)) :=
      Picard.coordinates.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.mp
      ((hp.continuousAt (x := x₀ + δ)).preimage_mem_nhds (ho.mem_nhds hright))
    apply (Set.ssubset_iff_of_subset hsub).mpr
    have hx : x₀ + δ + ε ∈ closedBall (x₀ + δ) ε := by
      simpa only [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
        using (le_refl ε)
    exact ⟨!₂[x₀ + δ + ε, y₀], hεD hx,
      fun hz => (lt_add_of_pos_right (x₀ + δ) hε).not_ge hz.1.2⟩
  exact ⟨K, δ, hd, hm, ⟨(Picard.center x₀ δ).property,
    (Picard.center y₀ (K * δ)).property⟩, hproper,
    fun z hz => hK.2 ⟨z, hN hz, rfl⟩⟩

abbrev PicardRectangleInsideDomainWithFieldBound := @figure_13_6

theorem p902_l15 (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hl : LipschitzInY D f M) (hN : PicardRectangle x₀ y₀ K δ ⊆ D)
    (hb : ∀ z ∈ PicardRectangle x₀ y₀ K δ, |f (z 0) (z 1)| ≤ K) :
    IsPicardLindelof f (Picard.center x₀ δ) y₀ (K * δ) 0 K M := by
  have hn (x : ℝ) (hx : x ∈ Icc (x₀ - δ) (x₀ + δ)) (y : ℝ)
      (hy : y ∈ closedBall y₀ ↑(K * δ)) : !₂[x, y] ∈ PicardRectangle x₀ y₀ K δ :=
    ⟨hx, by rw [Real.closedBall_eq_Icc] at hy; exact hy⟩
  constructor
  · exact fun x hx => (hl x).mono (fun y hy => hN (hn x hx y hy))
  · intro y hy
    exact Picard.along (φ := fun _ => y) hf continuousOn_const
      (fun x hx => hN (hn x hx y hy))
  · intro x hx y hy
    rw [Real.norm_eq_abs]
    exact hb _ (hn x hx y hy)
  · simp [Picard.center]

abbrev RectangleSuppliesPicardLindelofData := @p902_l15

theorem p902_l20 (x₀ y₀ : ℝ) (δ : ℝ≥0) :
    ∃ D : Set (Rn 2), IsOpen D ∧ !₂[x₀, y₀] ∈ D ∧
      ∃ φ : C(Icc (x₀ - δ) (x₀ + δ), ℝ), !₂[x₀, φ (Picard.center x₀ δ)] ∉ D := by
  refine ⟨{z | z 1 < y₀ + 1}, isOpen_lt
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const, ?_,
    ContinuousMap.const _ (y₀ + 1), ?_⟩
  · exact lt_add_one y₀
  · exact lt_irrefl (y₀ + 1)

abbrev UnrestrictedContinuousGraphsMayLeaveTheDomain := p902_l20

end Bruckner.ElementaryRealAnalysis.Chapter13
