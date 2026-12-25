import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.StepFunctions

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open AppendixB Set

namespace Riemann

/-- The step majorants and minorants from Appendix B, p. 270, can
be chosen with an arbitrarily small difference of areas. This includes
arbitrary function values at the two endpoints of the interval. -/
def Integrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ l u x y, Step l a b x ∧ Step u a b y ∧
    (∀ t ∈ Icc a b, l t ≤ f t ∧ f t ≤ u t) ∧ y - x < ε

def area (f : ℝ → ℝ) (a b : ℝ) := (p270_l21 f a b).2

variable {f g : ℝ → ℝ} {a b v : ℝ}

lemma lower (h : Integrable f a b) (s : Step g a b v)
    (le : ∀ t ∈ Icc a b, g t ≤ f t) : v ≤ area f a b := by
  obtain ⟨_, _, _, y, _, upper, bound, _⟩ := h 1 one_pos
  refine le_csSup (s := envelope (· ≤ ·) f a b) ⟨y, ?_⟩ ⟨g, s, le⟩
  rintro x ⟨l, hl, low⟩
  exact hl.compare upper fun t ht => (low t ht).trans (bound t ht).2

lemma upper (h : Integrable f a b) (s : Step g a b v)
    (le : ∀ t ∈ Icc a b, f t ≤ g t) : area f a b ≤ v := by
  obtain ⟨l, _, x, _, sl, _, bound, _⟩ := h 1 one_pos
  refine csSup_le (s := envelope (· ≤ ·) f a b) ⟨x, l, sl, fun t ht => (bound t ht).1⟩ ?_
  rintro y ⟨u, su, low⟩
  exact su.compare s fun t ht => (low t ht).trans (le t ht)

/-- The common value is precisely the lower envelope. The small-gap
condition forces the upper envelope to agree. -/
lemma agreement (h : Integrable f a b) : (p270_l21 f a b).1 = area f a b := by
  obtain ⟨_, u, _, y, _, su, bound, _⟩ := h 1 one_pos
  have nonempty : (envelope (· ≥ ·) f a b).Nonempty := ⟨y, u, su, fun t ht => (bound t ht).2⟩
  have below : area f a b ∈ lowerBounds (envelope (· ≥ ·) f a b) := by
    rintro x ⟨g, s, k⟩
    exact upper h s k
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) (le_csInf nonempty below)
  obtain ⟨l, r, i, j, sl, sr, both, gap⟩ := h ε pos
  have left := lower h sl (fun t ht => (both t ht).1)
  refine (csInf_le (s := envelope (· ≥ ·) f a b) ⟨_, below⟩
    (show j ∈ envelope (· ≥ ·) f a b from ⟨r, sr, fun t ht => (both t ht).2⟩)).trans ?_
  linarith

/-- Equivalence with Lebl's criterion on p. 270. The nonemptiness
conditions prevent assigning an integral to an unbounded function by
taking two empty envelopes. -/
lemma integrable_iff :
    Integrable f a b ↔
      (envelope (· ≤ ·) f a b).Nonempty ∧ (envelope (· ≥ ·) f a b).Nonempty ∧
        (p270_l21 f a b).1 = (p270_l21 f a b).2 := by
  constructor
  · intro h
    obtain ⟨l, u, i, j, sl, su, bounds, _⟩ := h 1 one_pos
    exact ⟨⟨i, l, sl, fun t ht => (bounds t ht).1⟩,
      ⟨j, u, su, fun t ht => (bounds t ht).2⟩, agreement h⟩
  · rintro ⟨low, high, eq⟩ ε pos
    change sInf (envelope (· ≥ ·) f a b) = sSup (envelope (· ≤ ·) f a b) at eq
    obtain ⟨i, ⟨l, sl, small⟩, left⟩ :=
      exists_lt_of_lt_csSup low (sub_lt_self _ (half_pos pos))
    obtain ⟨j, ⟨u, su, large⟩, right⟩ :=
      exists_lt_of_csInf_lt high (lt_add_of_pos_right _ (half_pos pos))
    exact ⟨l, u, i, j, sl, su, fun t ht => ⟨small t ht, large t ht⟩, by linarith⟩

end Riemann

/-- Real integral inequality recalled on p. 12. Surround |f| by |l| plus
or minus the step gap u - l. For the area bound, both l and -u are
minorants of |f|, and their areas approach the two possible signs of
the integral of f. -/
theorem p012_l43 {f : ℝ → ℝ} {a b : ℝ} (h : Riemann.Integrable f a b) :
    Riemann.Integrable (fun t => |f t|) a b ∧
      |Riemann.area f a b| ≤ Riemann.area (fun t => |f t|) a b := by
  have integrable : Riemann.Integrable (fun t => |f t|) a b := by
    intro ε pos
    obtain ⟨l, u, i, j, sl, su, bounds, gap⟩ := h (ε / 2) (half_pos pos)
    obtain ⟨_, absolute⟩ := sl.transform abs
    have width := su.minus sl
    refine ⟨_, _, _, _, absolute.minus width, absolute.plus width, ?_, by linarith⟩
    intro t ht
    obtain ⟨low, high⟩ := bounds t ht
    have dist := abs_abs_sub_abs_le_abs_sub (f t) (l t)
    rw [abs_of_nonneg (sub_nonneg.mpr low)] at dist
    obtain ⟨left, right⟩ := abs_le.mp dist
    constructor <;> linarith
  refine ⟨integrable, le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨l, u, i, j, sl, su, bounds, gap⟩ := h ε pos
  have lower := Riemann.lower h sl fun t ht => (bounds t ht).1
  have upper := Riemann.upper h su fun t ht => (bounds t ht).2
  have left := Riemann.lower integrable sl fun t ht =>
    (bounds t ht).1.trans (le_abs_self _)
  have right := Riemann.lower integrable su.negative fun t ht =>
    (neg_le_neg (bounds t ht).2).trans (neg_le_abs _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

abbrev RealIntegralTriangle := @p012_l43

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
