import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit mathematical assertions in the introduction (PDF 14–15).
The estimates below use supplied radii and meshes, independently of compactness. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

open Set

def p014_l09 (F : Set (ℚ × ℚ)) : Prop :=
  (∀ I ∈ F, ∀ J ∈ F, (Icc I.1 I.2 ∩ Icc J.1 J.2).Nonempty) ∧
  ∀ ε : ℚ, 0 < ε → ∃ I ∈ F, I.2 - I.1 < ε

abbrev ConsistentFineFamily := p014_l09

-- A pointwise overlap test and an explicit selector give the two preview conditions.
theorem p014_l10 (F : Set (ℚ × ℚ)) (overlap : ∀ I ∈ F, ∀ J ∈ F, I.1 ≤ J.2)
    (pick : ∀ ε : ℚ, 0 < ε → {I : ℚ × ℚ // I ∈ F ∧ I.2 - I.1 < ε}) : p014_l09 F := by
  refine ⟨?_, fun ε h => ⟨(pick ε h).val, (pick ε h).property⟩⟩
  intro I hI J hJ
  exact ⟨max I.1 J.1, ⟨le_max_left _ _, max_le (overlap _ hI _ hI) (overlap _ hJ _ hI)⟩,
    ⟨le_max_right _ _, max_le (overlap _ hI _ hJ) (overlap _ hJ _ hJ)⟩⟩

abbrev RationalEnclosureWitnesses := p014_l10

theorem p015_l07 (a b : ℝ) (f : ℝ → ℝ) (h : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous h

abbrev ClosedIntervalUniformityBridge := p015_l07

private theorem mesh (a b d : ℝ) (hd : 0 < d) (P : ℕ → ℝ → Prop) (base : P 0 a)
    (step : ∀ n x y, a ≤ x → x ≤ y → y ≤ b → y - x < d → P n x → P (n + 1) y)
    (n : ℕ) (y : ℝ) (hy : y ∈ Icc a b) (len : y - a ≤ n * (d / 2)) : P n y := by
  induction n generalizing y with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at len
    rw [show y = a by linarith [hy.1]]
    exact base
  | succ n ih =>
    rw [Nat.cast_succ] at len
    let x := max a (y - d / 2)
    have ax : a ≤ x := le_max_left _ _
    have xy : x ≤ y := max_le hy.1 (by linarith)
    have short : y - x < d := by linarith [show y - d / 2 ≤ x from le_max_right _ _]
    apply step n x y ax xy hy.2 short
    apply ih x ⟨ax, xy.trans hy.2⟩
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (half_pos hd).le])
      (by linarith)

private theorem meshLength (a b d : ℝ) (hd : 0 < d) :
    b - a ≤ (⌈(b - a) / (d / 2)⌉₊ : ℝ) * (d / 2) :=
  (div_le_iff₀ (half_pos hd)).mp (Nat.le_ceil _)

theorem p015_l08 (a b : ℝ) (f : ℝ → ℝ) (δ : ℝ) (hd : 0 < δ)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → dist (f x) (f y) < 1)
    (y : ℝ) (hy : y ∈ Icc a b) :
    |f y| ≤ |f a| + (⌈(b - a) / (δ / 2)⌉₊ : ℝ) := by
  refine mesh a b δ hd (fun n x => |f x| ≤ |f a| + n) (by simp) ?_ _ y hy
    (le_trans (sub_le_sub_right hy.2 a) (meshLength a b δ hd))
  intro n x z ax xz zb short prev
  have near := h z ⟨ax.trans xz, zb⟩ x ⟨ax, xz.trans zb⟩
    (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr xz)]; exact short)
  rw [Real.dist_eq] at near
  rw [Nat.cast_succ]
  linarith [abs_sub_abs_le_abs_sub (f z) (f x)]

abbrev UnitModulusGivesBound := p015_l08

theorem p015_l08_bounded (a b : ℝ) (f : ℝ → ℝ) (h : UniformContinuousOn f (Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨δ, hd, hf⟩ := Metric.uniformContinuousOn_iff.mp h 1 zero_lt_one
  exact ⟨_, p015_l08 a b f δ hd hf⟩

abbrev UniformIntervalBound := p015_l08_bounded

-- This overlap argument only uses the two samples, not a pre-existing extension.
theorem p015_l09_samples (X : Type) [MetricSpace X] (D : Set X) (f : D → ℝ)
    (x : X) (u v : D) (ε η δ ρ : ℝ) (he : 0 < ε) (hh : 0 < η)
    (hu : dist u.val x < δ / 2) (hv : dist v.val x < ρ / 2)
    (left : ∀ a b : D, dist a b < δ → dist (f a) (f b) < ε)
    (right : ∀ a b : D, dist a b < ρ → dist (f a) (f b) < η) :
    (Icc (f u - ε) (f u + ε) ∩ Icc (f v - η) (f v + η)).Nonempty ∧
      (f u + ε) - (f u - ε) = 2 * ε := by
  have tri := dist_triangle u.val x v.val
  rw [dist_comm x v.val] at tri
  have gap : |f u - f v| < ε + η := by
    rcases le_total ρ δ with h | h
    · have h₁ := left u v (show dist u.val v.val < δ by linarith)
      rw [Real.dist_eq] at h₁
      linarith
    · have h₂ := right u v (show dist u.val v.val < ρ by linarith)
      rw [Real.dist_eq] at h₂
      linarith
  obtain ⟨lo, hi⟩ := abs_lt.mp gap
  exact ⟨⟨max (f u - ε) (f v - η),
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩,
    ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩⟩, by ring⟩

abbrev CompatibleSampleIntervals := p015_l09_samples

theorem p015_l09 (X : Type) [MetricSpace X] (D : Set X) (dense : Dense D)
    (f : D → ℝ) (hf : UniformContinuous f) :
    ∃ g : X → ℝ, UniformContinuous g ∧ (∀ y : D, g y = f y) ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        (∀ u v : D, dist u v < δ → dist (f u) (f v) < ε) →
        ∀ (x : X) (y : D), dist x y.val < δ → g x ∈ Icc (f y - ε) (f y + ε) := by
  let g := dense.extend f
  have ug : UniformContinuous g := dense.uniformContinuous_extend hf
  have agree : ∀ y : D, g y = f y := dense.extend_of_ind hf
  refine ⟨g, ug, agree, ?_⟩
  intro ε δ hε hd modF x y near
  have bound : dist (g x) (f y) ≤ ε := by
    apply le_of_not_gt
    intro gap
    obtain ⟨ρ, hr, close⟩ := Metric.uniformContinuous_iff.mp ug _ (sub_pos.mpr gap)
    obtain ⟨z, hz, hzD⟩ := Metric.dense_iff.mp dense x (min ρ (δ - dist x y.val))
      (lt_min hr (sub_pos.mpr near))
    have hz' := lt_min_iff.mp (Metric.mem_ball.mp hz)
    have small := close hz'.1
    have sampleBound := modF ⟨z, hzD⟩ y
      (show dist z y.val < δ by linarith [dist_triangle z x y.val, hz'.2])
    rw [← agree ⟨z, hzD⟩] at sampleBound
    rw [dist_comm (g z) (g x)] at small
    change dist (g z) (f y) < ε at sampleBound
    linarith [dist_triangle (g x) (g z) (f y)]
  rw [Real.dist_eq, abs_le] at bound
  exact ⟨by linarith [bound.1], by linarith [bound.2]⟩

abbrev DenseExtensionEnclosures := p015_l09

theorem p015_l10 (a b : ℝ) (hab : a < b) (holes : Finset (Icc a b))
    (f : ↥((univ : Set (Icc a b)) \ (holes : Set (Icc a b))) → ℝ)
    (hf : UniformContinuous f) :
    ∃ g : Icc a b → ℝ, UniformContinuous g ∧
      ∀ y : ↥((univ : Set (Icc a b)) \ (holes : Set (Icc a b))), g y = f y := by
  letI : Nontrivial (Icc a b) :=
    ⟨⟨⟨a, le_rfl, hab.le⟩, ⟨b, hab.le, le_rfl⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨g, ug, agree, _⟩ := p015_l09 _ _ (dense_univ.sdiff_finset holes) f hf
  exact ⟨g, ug, agree⟩

abbrev FinitePunctureExtension := p015_l10

-- The local remainder bound is the uniform derivative condition, not a secant bound.
def UniformRemainder (f D : ℝ → ℝ) (a b : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → v - u < δ ε →
      |f v - f u - D u * (v - u)| ≤ ε * (v - u)

private theorem forwardChange (a b : ℝ) (f D δ : ℝ → ℝ) (A B : ℝ)
    (rem : UniformRemainder f D a b δ) (bounds : ∀ t ∈ Icc a b, D t ∈ Icc A B)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (lt : x < y) :
    (f y - f x) / (y - x) ∈ Icc A B := by
  have slack (ε : ℝ) (hε : 0 < ε) :
      (f y - f x) / (y - x) ∈ Icc (A - ε) (B + ε) := by
    obtain ⟨hd, localEstimate⟩ := rem ε hε
    have dy := sub_pos.mpr lt
    rw [mem_Icc, le_div_iff₀ dy, div_le_iff₀ dy]
    refine mesh x y (δ ε) hd (fun _ z =>
      (A - ε) * (z - x) ≤ f z - f x ∧ f z - f x ≤ (B + ε) * (z - x))
      (by simp) ?_ _ y ⟨lt.le, le_rfl⟩ (meshLength x y _ hd)
    intro n u v xu uv vy near prev
    have hu : u ∈ Icc a b := ⟨hx.1.trans xu, uv.trans (vy.trans hy.2)⟩
    have hv : v ∈ Icc a b := ⟨hu.1.trans uv, vy.trans hy.2⟩
    obtain ⟨lo, hi⟩ := abs_le.mp (localEstimate u hu v hv uv near)
    obtain ⟨lower, upper⟩ := bounds u hu
    exact ⟨by linarith [prev.1, mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr uv)],
      by linarith [prev.2, mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr uv)]⟩
  constructor
  · apply le_of_not_gt
    intro h
    linarith [(slack ((A - (f y - f x) / (y - x)) / 2) (by linarith)).1]
  · apply le_of_not_gt
    intro h
    linarith [(slack (((f y - f x) / (y - x) - B) / 2) (by linarith)).2]

theorem p015_l27 (a b : ℝ) (f D δ : ℝ → ℝ) (A B : ℝ)
    (rem : UniformRemainder f D a b δ) (bounds : ∀ t ∈ Icc a b, D t ∈ Icc A B)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hne : x ≠ y) :
    (f y - f x) / (y - x) ∈ Icc A B := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact forwardChange a b f D δ A B rem bounds x y hx hy h
  · rw [← neg_sub (f x) (f y), ← neg_sub x y, neg_div_neg_eq]
    exact forwardChange a b f D δ A B rem bounds y x hy hx h

abbrev BoundedChangeBySubdivision := p015_l27

end Bridger.RealAnalysisConstructive.Chapter00
