import Tao.Analysis2.Chapter03.UniformIntegralBounds
import Tao.Analysis2.Chapter03.StepAntiderivative

/-! Theorem 3.6.1, PDF 67. Compare the limit's two Darboux integrals with
the integrals of the approximants shifted down and up by ε. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}

def minorantAreas (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {t | ∃ g, StepArea g a b t ∧ ∀ x ∈ Icc a b, g x ≤ f x}

def majorantAreas (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {t | ∃ g, StepArea g a b t ∧ ∀ x ∈ Icc a b, f x ≤ g x}

def lowerDarboux (f : ℝ → ℝ) (a b : ℝ) := sSup (minorantAreas f a b)
def upperDarboux (f : ℝ → ℝ) (a b : ℝ) := sInf (majorantAreas f a b)

theorem darbouxBounds (ordered : a ≤ b) (bounded : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    IsLUB (minorantAreas f a b) (lowerDarboux f a b) ∧
    IsGLB (majorantAreas f a b) (upperDarboux f a b) ∧
    lowerDarboux f a b ≤ upperDarboux f a b := by
  obtain ⟨M, bound⟩ := bounded
  have small : -M * (b-a) ∈ minorantAreas f a b :=
    ⟨fun _ => -M, .constant ordered fun _ _ => rfl, fun x hx => (abs_le.mp (bound x hx)).1⟩
  have large : M * (b-a) ∈ majorantAreas f a b :=
    ⟨fun _ => M, .constant ordered fun _ _ => rfl, fun x hx => (abs_le.mp (bound x hx)).2⟩
  have compare {u v} (hu : u ∈ minorantAreas f a b) (hv : v ∈ majorantAreas f a b) : u ≤ v := by
    obtain ⟨_, left, below⟩ := hu
    obtain ⟨_, right, above⟩ := hv
    exact left.mono right fun x hx => (below x hx).trans (above x hx)
  have lower : IsLUB (minorantAreas f a b) (lowerDarboux f a b) :=
    isLUB_csSup ⟨_, small⟩ ⟨_, fun _ hu => compare hu large⟩
  have upper : IsGLB (majorantAreas f a b) (upperDarboux f a b) :=
    isGLB_csInf ⟨_, large⟩ ⟨_, fun _ hv => compare small hv⟩
  exact ⟨lower, upper, lower.2 fun _ hu => upper.2 fun _ hv => compare hu hv⟩

theorem p067_l25 (h : ∀ n, 0 < n → RiemannArea (F n) a b (s n))
    (ht : UniformOnSet (Icc a b) F f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n > N,
      s n - ε * (b-a) ≤ lowerDarboux f a b ∧ lowerDarboux f a b ≤ upperDarboux f a b ∧
      upperDarboux f a b ≤ s n + ε * (b-a) := by
  obtain ⟨lower, upper, order⟩ := darbouxBounds (h 1 zero_lt_one).ordered (p067_l19 h ht)
  obtain ⟨N, positive, near⟩ := ht ε hε
  refine ⟨N, positive, fun n hn => ?_⟩
  have area := h n (positive.trans hn)
  have close (x : ℝ) (hx : x ∈ Icc a b) : |F n x - f x| < ε := near n hn ⟨x, hx⟩
  refine ⟨?_, order, ?_⟩
  · apply sub_le_iff_le_add.mpr
    apply area.lower.2
    rintro u ⟨g, step, below⟩
    have shifted : u + -ε * (b-a) ∈ minorantAreas f a b := by
      refine ⟨_, step.addConstant (-ε), fun x hx => ?_⟩
      linarith [below x hx, (abs_lt.mp (close x hx)).2]
    linarith [lower.1 shifted]
  · apply sub_le_iff_le_add.mp
    apply area.upper.2
    rintro v ⟨g, step, above⟩
    have shifted : v + ε * (b-a) ∈ majorantAreas f a b := by
      refine ⟨_, step.addConstant ε, fun x hx => ?_⟩
      linarith [above x hx, (abs_lt.mp (close x hx)).1]
    linarith [upper.1 shifted]

abbrev EncloseDarbouxIntegrals := @p067_l25

theorem p067_l62 (h : ∀ n, 0 < n → RiemannArea (F n) a b (s n))
    (ht : UniformOnSet (Icc a b) F f) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ upperDarboux f a b - lowerDarboux f a b ∧
      upperDarboux f a b - lowerDarboux f a b ≤ 2 * ε * (b-a) := by
  obtain ⟨N, _, enclosure⟩ := p067_l25 h ht hε
  obtain ⟨lower, order, upper⟩ := enclosure (N+1) (Nat.lt_succ_self N)
  refine ⟨sub_nonneg.mpr order, ?_⟩
  calc
    upperDarboux f a b - lowerDarboux f a b ≤
        (s (N+1) + ε * (b-a)) - (s (N+1) - ε * (b-a)) := sub_le_sub upper lower
    _ = 2 * ε * (b-a) := by ring

abbrev DarbouxGapEstimate := @p067_l62

theorem p067_l75 (h : ∀ n, 0 < n → RiemannArea (F n) a b (s n))
    (ht : UniformOnSet (Icc a b) F f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, |s n - lowerDarboux f a b| ≤ ε * (b-a) := by
  obtain ⟨N, _, enclosure⟩ := p067_l25 h ht hε
  refine ⟨N+1, Nat.succ_pos N, fun n hn => ?_⟩
  obtain ⟨lower, order, upper⟩ := enclosure n hn
  have right : lowerDarboux f a b ≤ s n + ε * (b-a) := order.trans upper
  exact abs_le.mpr ⟨by linarith only [right], by linarith only [lower]⟩

abbrev IntegralErrorByWidth := @p067_l75

end

end Tao.Analysis2.Chapter03
