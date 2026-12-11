import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Definitions
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
open scoped Classical
universe u

theorem exercise_1 (α : Type u) (r : ℝ) (hr : 0 < r) :
    ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = if a = b then 0 else r := by
  let m : MetricSpace α := {
    dist a b := if a = b then 0 else r
    dist_self a := by simp
    dist_comm a b := by by_cases h : a = b <;> simp_all [eq_comm]
    dist_triangle a b c := by
      by_cases a = b <;> by_cases a = c <;> by_cases b = c <;> simp_all <;> linarith
    eq_of_dist_eq_zero := by intro a b h; by_contra hn; simp [hn, hr.ne'] at h }
  exact ⟨m, fun _ _ => rfl⟩
abbrev TwoPointMetric := exercise_1

theorem exercise_2 (D : Fin 3 → Fin 3 → ℝ) (r s t : ℝ)
    (h0 : ∀ a, D a a = 0) (hc : ∀ a b, D a b = D b a)
    (hr : D 0 1 = r) (hs : D 0 2 = s) (ht : D 1 2 = t)
    (hp : 0 < r) (hrs : r ≤ s) (hst : s ≤ t) :
    (∃ m : MetricSpace (Fin 3), ∀ a b, @dist _ m.toDist a b = D a b) ↔ t ≤ r + s := by
  have h10 : D 1 0 = r := (hc _ _).trans hr
  have h20 : D 2 0 = s := (hc _ _).trans hs
  have h21 : D 2 1 = t := (hc _ _).trans ht
  constructor
  · rintro ⟨m, hm⟩
    have hh := @dist_triangle _ m.toPseudoMetricSpace 1 0 2
    simpa only [hm, ht, h10, hs] using hh
  · intro htri
    let m : MetricSpace (Fin 3) := {
      dist := D
      dist_self := h0
      dist_comm := hc
      dist_triangle a b c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h0, hr, hs, ht, h10, h20, h21] <;> linarith
      eq_of_dist_eq_zero := by
        intro a b hh
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h0, hr, hs, ht, h10, h20, h21] at hh ⊢ <;> (first | rfl | (exfalso; linarith)) }
    exact ⟨m, fun _ _ => rfl⟩
abbrev ThreePointMetricCriterion := exercise_2

theorem exercise_3 {α : Type u} (D : α → α → ℝ)
    (h0 : ∀ a, D a a = 0) (hc : ∀ a b, D a b = D b a)
    (hb : ∀ a b, a ≠ b → 1 ≤ D a b ∧ D a b ≤ 2) :
    ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = D a b := by
  have hn (a b : α) : 0 ≤ D a b := by
    by_cases hh : a = b
    · simp [hh, h0]
    · exact le_trans (by norm_num) (hb a b hh).1
  let m : MetricSpace α := {
    dist := D
    dist_self := h0
    dist_comm := hc
    dist_triangle a b c := by
      by_cases hab : a = b
      · simp [hab, h0]
      by_cases hbc : b = c
      · simp [hbc, h0]
      by_cases hac : a = c
      · simp only [hac, h0]; exact add_nonneg (hn _ _) (hn _ _)
      · exact (hb a c hac).2.trans (by linarith [(hb a b hab).1, (hb b c hbc).1])
    eq_of_dist_eq_zero := by
      intro a b hh
      by_contra hab
      linarith [(hb a b hab).1] }
  exact ⟨m, fun _ _ => rfl⟩
abbrev DistancesBetweenOneAndTwo := @exercise_3

theorem exercise_4 {α : Type u} (D : α → α → ℝ)
    (h0 : ∀ a, D a a = 0) (hn : ∀ a b, a ≠ b → D a b ≠ 0)
    (ht : ∀ a b c, D c a ≤ D a b + D b c) :
    ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = D a b := by
  have hc (a b : α) : D a b = D b a := by
    have h := ht a a b
    have h' := ht b b a
    rw [h0, zero_add] at h h'
    exact le_antisymm h' h
  let m : MetricSpace α := {
    dist := D
    dist_self := h0
    dist_comm := hc
    dist_triangle a b c := (hc a c).trans_le (ht a b c)
    eq_of_dist_eq_zero := by intro a b hh; by_contra hab; exact hn a b hab hh }
  exact ⟨m, fun _ _ => rfl⟩
abbrev CyclicTriangleAxioms := @exercise_4

theorem exercise_5 {α : Type u} [MetricSpace α] (a : ℕ → α) (n : ℕ) :
    dist (a 0) (a n) ≤ ∑ i ∈ Finset.range n, dist (a i) (a (i+1)) :=
  dist_le_range_sum_dist a n
abbrev PolygonalTriangleInequality := @exercise_5

theorem exercise_6 (α : Type u) :
    (∃ m : MetricSpace α, (∀ a b, @dist α m.toDist a b = if a = b then 0 else 1) ∧
      @IsUltrametricDist α m.toDist) ∧ ¬ IsUltrametricDist ℝ := by
  constructor
  · obtain ⟨m, hm⟩ := discreteMetric α
    refine ⟨m, hm, ⟨?_⟩⟩
    intro a b c
    simp only [hm]
    by_cases a = b <;> by_cases a = c <;> by_cases b = c <;> simp_all
  · intro h
    have hh := @IsUltrametricDist.dist_triangle_max ℝ _ h 0 1 2
    norm_num [Real.dist_eq] at hh
abbrev DiscreteUltrametricAndRealCounterexample := exercise_6

theorem exercise_7 {α : Type u} [base : MetricSpace α] (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Ici 0) f) (h0 : f 0 = 0)
    (hp : ∀ x, 0 < x → 0 < f x) (hm : MonotoneOn f (Ici 0)) :
    ∃ m : MetricSpace α, ∀ a b, @dist α m.toDist a b = f (@dist α base.toDist a b) := by
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : f (a+b) ≤ f a + f b := by
    by_cases hz : a+b = 0
    · have haz : a=0 := by linarith
      have hbz : b=0 := by linarith
      simp [haz, hbz, h0]
    have hab : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
    have hw : a/(a+b) + b/(a+b) = 1 := by rw [← add_div, div_self hz]
    have hwa : 0 ≤ a/(a+b) := div_nonneg ha hab.le
    have hwb : 0 ≤ b/(a+b) := div_nonneg hb hab.le
    have h1 := hf.2 hab.le (show (0 : ℝ) ∈ Ici 0 by simp) hwa hwb hw
    have h2 := hf.2 hab.le (show (0 : ℝ) ∈ Ici 0 by simp) hwb hwa (by linarith)
    simp only [smul_eq_mul, h0, mul_zero, add_zero, div_mul_cancel₀ _ hz] at h1 h2
    calc
      f (a+b) = a/(a+b)* f (a+b) + b/(a+b)* f (a+b) := by rw [← add_mul, hw, one_mul]
      _ ≤ f a + f b := add_le_add h1 h2
  let m : MetricSpace α := {
    dist a b := f (dist a b)
    dist_self a := by simp [h0]
    dist_comm a b := by rw [dist_comm]
    dist_triangle a b c :=
      (hm dist_nonneg (add_nonneg dist_nonneg dist_nonneg) (dist_triangle a b c)).trans
        (hsub _ _ dist_nonneg dist_nonneg)
    eq_of_dist_eq_zero := by
      intro a b hh
      by_contra hn
      exact (hp _ (dist_pos.mpr hn)).ne' hh }
  exact ⟨m, fun _ _ => rfl⟩
abbrev ConcaveMetricTransform := @exercise_7

theorem exercise_8 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (h : ∀ x, deriv (deriv f) x ≤ 0) :
    ConcaveOn ℝ univ f := concaveOn_univ_of_deriv2_nonpos hf hf' h
abbrev NonpositiveSecondDerivativeConcavity := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
