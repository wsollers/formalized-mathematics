import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Set MeasureTheory

-- Values at the cuts are arbitrary. The index v records the integral
-- of the step function, not a tag chosen in each closed cell.
inductive Step (g : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | flat {a b k} (e : a ≤ b) (h : ∀ x ∈ Ioo a b, g x = k) : Step g a b (k*(b-a))
  | join {a b c u v} (l : Step g a b u) (r : Step g b c v) : Step g a c (u+v)

def envelope (r : ℝ → ℝ → Prop) (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {v | ∃ g, Step g a b v ∧ ∀ x ∈ Icc a b, r (g x) (f x)}

def p270_l21 (f : ℝ → ℝ) (a b : ℝ) :=
  (sInf (envelope (· ≥ ·) f a b), sSup (envelope (· ≤ ·) f a b))
abbrev UpperAndLowerStepIntegrals := p270_l21

namespace Step
variable {a b c u v : ℝ} {f g : ℝ → ℝ}

lemma ordered (h : Step f a b u) : a ≤ b := by
  induction h with
  | flat e => exact e
  | join _ _ l r => exact l.trans r

/-- Only evaluate the interval integral on a step function. On each open
cell the integral is the constant value times the width, regardless of
what values were assigned to the cuts. -/
lemma value (h : Step f a b u) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = u := by
  induction h with
  | @flat a b k e eq =>
    have same : EqOn (fun _ => k) f (uIoo a b) := by
      rw [uIoo_of_le e]
      exact fun t ht => (eq t ht).symm
    refine ⟨intervalIntegrable_const.congr_uIoo same, ?_⟩
    rw [← intervalIntegral.integral_congr_uIoo same, intervalIntegral.integral_const]
    simp [mul_comm]
  | join _ _ l r =>
    exact ⟨l.1.trans r.1, by rw [← intervalIntegral.integral_add_adjacent_intervals l.1 r.1,
      l.2, r.2]⟩

lemma compare (hl : Step f a b u) (hr : Step g a b v)
    (bound : ∀ t ∈ Icc a b, f t ≤ g t) : u ≤ v := by
  rw [← hl.value.2, ← hr.value.2]
  exact intervalIntegral.integral_mono_on hl.ordered hl.value.1 hr.value.1 bound

lemma splitAt (h : Step f a b u) (hc : c ∈ Icc a b) :
    ∃ l r, Step f a c l ∧ Step f c b r := by
  induction h with
  | flat e w =>
    exact ⟨_, _, .flat hc.1 (fun t ht => w t ⟨ht.1, ht.2.trans_le hc.2⟩),
      .flat hc.2 (fun t ht => w t ⟨hc.1.trans_lt ht.1, ht.2⟩)⟩
  | @join a x b _ _ l r ih jh =>
    rcases le_total c x with left | right
    · obtain ⟨u, v, s, t⟩ := ih ⟨hc.1, left⟩
      exact ⟨_, _, s, t.join r⟩
    · obtain ⟨u, v, s, t⟩ := jh ⟨right, hc.2⟩
      exact ⟨_, _, l.join s, t⟩

lemma transform (h : Step f a b u) (φ : ℝ → ℝ) : ∃ v, Step (fun x => φ (f x)) a b v := by
  induction h with
  | flat e k => exact ⟨_, .flat e fun t ht => congrArg _ (k t ht)⟩
  | join _ _ l r =>
    obtain ⟨_, p⟩ := l
    obtain ⟨_, q⟩ := r
    exact ⟨_, p.join q⟩

lemma combine (h : Step f a b u) (k : Step g a b v) (φ : ℝ → ℝ → ℝ) :
    ∃ w, Step (fun t => φ (f t) (g t)) a b w := by
  induction h generalizing v with
  | @flat a b x e eq =>
    clear e
    induction k with
    | flat e w => exact ⟨_, .flat e fun t ht => congrArg₂ φ (eq t ht) (w t ht)⟩
    | join l r ih jh =>
      obtain ⟨_, p⟩ := ih fun t ht => eq t ⟨ht.1, ht.2.trans_le r.ordered⟩
      obtain ⟨_, q⟩ := jh fun t ht => eq t ⟨l.ordered.trans_lt ht.1, ht.2⟩
      exact ⟨_, p.join q⟩
  | join l r ih jh =>
    obtain ⟨_, _, gl, gr⟩ := k.splitAt ⟨l.ordered, r.ordered⟩
    obtain ⟨_, p⟩ := ih gl
    obtain ⟨_, q⟩ := jh gr
    exact ⟨_, p.join q⟩

lemma plus (h : Step f a b u) (k : Step g a b v) : Step (fun t => f t + g t) a b (u + v) := by
  obtain ⟨_, sum⟩ := h.combine k (· + ·)
  have eq := sum.value.2
  rw [intervalIntegral.integral_add h.value.1 k.value.1, h.value.2, k.value.2] at eq
  rwa [eq]

lemma minus (h : Step f a b u) (k : Step g a b v) : Step (fun t => f t - g t) a b (u - v) := by
  obtain ⟨_, diff⟩ := h.combine k (· - ·)
  have eq := diff.value.2
  rw [intervalIntegral.integral_sub h.value.1 k.value.1, h.value.2, k.value.2] at eq
  rwa [eq]

lemma negative (h : Step f a b u) : Step (fun t => -f t) a b (-u) := by
  obtain ⟨_, opposite⟩ := h.transform (fun x => -x)
  have eq := opposite.value.2
  rw [intervalIntegral.integral_neg, h.value.2] at eq
  rwa [eq]

end Step

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
