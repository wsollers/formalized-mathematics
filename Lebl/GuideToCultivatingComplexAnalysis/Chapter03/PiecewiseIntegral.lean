import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.RealIntegral
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Partitions

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Riemann
open AppendixB MeasureTheory Set

variable {f g l u : ℝ → ℝ} {a b c i j δ ε : ℝ}

/-- A step function can be assigned arbitrary values at the two endpoints. -/
lemma replaceEndpoints (step : Step f a b i) (same : EqOn g f (Ioo a b)) : Step g a b i := by
  induction step with
  | flat le val => exact .flat le fun t ht => (same ht).trans (val t ht)
  | join p q ih jh =>
    exact .join (ih (same.mono (Ioo_subset_Ioo le_rfl q.ordered)))
      (jh (same.mono (Ioo_subset_Ioo p.ordered le_rfl)))

/-- Record the difference of the step areas on a subinterval. -/
def Enclosure (f : ℝ → ℝ) (a b gap : ℝ) : Prop :=
  ∃ l u i j, Step l a b i ∧ Step u a b j ∧
    (∀ t ∈ Icc a b, l t ≤ f t ∧ f t ≤ u t) ∧ j - i = gap

lemma Enclosure.join (left : Enclosure f a b i) (right : Enclosure f b c j) :
    Enclosure f a c (i + j) := by
  obtain ⟨l, u, x, y, sl, su, bounds, rfl⟩ := left
  obtain ⟨m, v, z, w, sm, sv, limits, rfl⟩ := right
  refine ⟨fun t => if t ≤ b then l t else m t, fun t => if t ≤ b then u t else v t,
    x + z, y + w, ?_, ?_, ?_, by ring⟩
  · exact .join (replaceEndpoints sl (fun _ ht => if_pos ht.2.le))
      (replaceEndpoints sm (fun _ ht => if_neg ht.1.not_ge))
  · exact .join (replaceEndpoints su (fun _ ht => if_pos ht.2.le))
      (replaceEndpoints sv (fun _ ht => if_neg ht.1.not_ge))
  · intro t ht
    by_cases cut : t ≤ b
    · simpa [cut] using bounds t ⟨ht.1, cut⟩
    · simpa [cut] using limits t ⟨(lt_of_not_ge cut).le, ht.2⟩

/-- On each open cell, the oscillation is bounded by ε. At the cuts use
the actual value of f for both bounds, with no continuity requirement. -/
lemma encloseOnGrid (p : Partition a b) (fine : p.fine δ)
    (osc : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, dist t s < δ → dist (g t) (g s) < ε)
    (same : EqOn f g (Ioo a b)) : Enclosure f a b (2 * ε * (b-a)) := by
  induction p with
  | point x =>
    have flat : Step f x x (0 * (x - x)) := .flat le_rfl (by simp)
    exact ⟨_, _, _, _, flat, flat, fun t _ => ⟨le_rfl, le_rfl⟩, by ring⟩
  | @cell x y lt =>
    refine ⟨fun t => if t ∈ Ioo x y then g x - ε else f t,
      fun t => if t ∈ Ioo x y then g x + ε else f t,
      (g x - ε) * (y-x), (g x + ε) * (y-x),
      .flat lt.le (fun _ ht => if_pos ht), .flat lt.le (fun _ ht => if_pos ht), ?_, by ring⟩
    intro t ht
    by_cases inside : t ∈ Ioo x y
    · have small : dist t x < δ := by
        change y - x < δ at fine
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2]
      have close := osc t ht x (left_mem_Icc.mpr lt.le) small
      rw [Real.dist_eq, abs_lt] at close
      simp only [if_pos inside, same inside]
      constructor <;> linarith
    · simp [inside]
  | @join x m y left right ih jh =>
    have l := Icc_subset_Icc (le_refl x) right.le
    have r := Icc_subset_Icc left.le (le_refl y)
    have first := ih fine.1 (fun t ht s hs => osc t (l ht) s (l hs))
      (same.mono (Ioo_subset_Ioo le_rfl right.le))
    have last := jh fine.2 (fun t ht s hs => osc t (r ht) s (r hs))
      (same.mono (Ioo_subset_Ioo left.le le_rfl))
    rw [show 2 * ε * (y-x) = 2 * ε * (m-x) + 2 * ε * (y-m) by ring]
    exact first.join last

/-- As on p. 53, use a continuous extension on the closed interval,
even if its endpoint values differ from the chosen integrand. -/
lemma integrableOfExtension (le : a ≤ b) (continuous : ContinuousOn g (Icc a b))
    (same : EqOn f g (Ioo a b)) : Integrable f a b := by
  intro ε pos
  let η := ε / (2 * (b - a + 1))
  have width : 0 ≤ b - a := sub_nonneg.mpr le
  have small : 0 < η := by unfold η; positivity
  obtain ⟨δ, positive, osc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) η small
  obtain ⟨p, fine⟩ := smallGrid le positive
  obtain ⟨l, u, x, y, sl, su, bounds, gap⟩ := encloseOnGrid p fine osc same
  refine ⟨l, u, x, y, sl, su, bounds, ?_⟩
  have budget : η * (2 * (b - a + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

lemma Integrable.join (left : Integrable f a b) (right : Integrable f b c) :
    Integrable f a c := by
  intro ε pos
  obtain ⟨l, u, x, y, sl, su, bounds, small⟩ := left _ (half_pos pos)
  obtain ⟨m, v, z, w, sm, sv, limits, tiny⟩ := right _ (half_pos pos)
  have first : Enclosure f a b (y - x) := ⟨_, _, _, _, sl, su, bounds, rfl⟩
  have last : Enclosure f b c (w - z) := ⟨_, _, _, _, sm, sv, limits, rfl⟩
  obtain ⟨_, _, _, _, lstep, ustep, both, gap⟩ := first.join last
  exact ⟨_, _, _, _, lstep, ustep, both, by linarith⟩

/-- Compare both integrals with the same step bounds and let their gap
tend to zero. The Riemann hypothesis has already been established. -/
lemma area_eq_intervalIntegral (h : Integrable f a b) (interval : IntervalIntegrable f volume a b) :
    area f a b = ∫ t in a..b, f t := by
  suffices eq : |area f a b - ∫ t in a..b, f t| ≤ 0 by simpa [sub_eq_zero] using eq
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨l, u, x, y, sl, su, both, gap⟩ := h _ pos
  have low := lower h sl fun t ht => (both t ht).1
  have high := upper h su fun t ht => (both t ht).2
  have left := intervalIntegral.integral_mono_on sl.ordered sl.value.1 interval
    (fun t ht => (both t ht).1)
  have right := intervalIntegral.integral_mono_on su.ordered interval su.value.1
    (fun t ht => (both t ht).2)
  rw [sl.value.2] at left
  rw [su.value.2] at right
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Riemann
