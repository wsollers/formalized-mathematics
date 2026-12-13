import Bruckner.ElementaryRealAnalysis.Chapter01.Density
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.DenseEmbedding

/-! Problem 7.13.7 (PDF 494, printed 472) and Note 217 (PDF 505, printed 483).
The dyadic step does not use continuity. The closure step uses continuity only
on the given interval, which need not even be open for this argument. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

variable {I : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}

def note_217_midpoint (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, f ((x + y) / 2) ≤ (f x + f y) / 2

abbrev MidpointConvexOn := note_217_midpoint

theorem note_217_chord (hI : I.OrdConnected) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ a ∈ Icc (0 : ℝ) 1,
      f (a * x + (1 - a) * y) ≤ a * f x + (1 - a) * f y := by
  constructor
  · intro h x hx y hy a ha
    simpa only [smul_eq_mul] using h.2 hx hy ha.1 (sub_nonneg.mpr ha.2) (by ring)
  · intro h
    refine ⟨hI.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [show b = 1 - a by linarith]
    simpa only [smul_eq_mul] using h x hx y hy a ⟨ha, by linarith⟩

abbrev ConvexityIffBelowEveryChord := @note_217_chord

private theorem chordPointMem (hI : I.OrdConnected) (hx : x ∈ I) (hy : y ∈ I)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : a * x + (1 - a) * y ∈ I := by
  have hc : Convex ℝ I := hI.convex
  simpa only [smul_eq_mul] using hc hx hy ha.1 (sub_nonneg.mpr ha.2) (by ring)

-- On the lower half of the grid take the midpoint with y; on the upper
-- half take the midpoint with x. The other point lies on the preceding grid.
private theorem chordOnDyadicGrid (hI : I.OrdConnected) (hm : MidpointConvexOn I f)
    (hx : x ∈ I) (hy : y ∈ I) (n : ℕ) (a : ℝ) (p : ℤ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hp : a * 2 ^ n = (p : ℝ)) :
    f (a * x + (1 - a) * y) ≤ a * f x + (1 - a) * f y := by
  induction n generalizing a p with
  | zero =>
    rw [pow_zero, mul_one] at hp
    subst a
    have hp₀ : 0 ≤ p := by exact_mod_cast ha.1
    have hp₁ : p ≤ 1 := by exact_mod_cast ha.2
    rcases (show p = 0 ∨ p = 1 by omega) with h | h <;> subst p <;> simp
  | succ n ih =>
    by_cases h : 2 * a ≤ 1
    · have ht : 2 * a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], h⟩
      have hk := ih (2 * a) p ht (by rw [← hp, pow_succ]; ring)
      have hu := hm _ (chordPointMem hI hx hy ht) y hy
      rw [show (2 * a * x + (1 - 2 * a) * y + y) / 2 = a * x + (1 - a) * y by ring] at hu
      linarith only [hk, hu]
    · have ht : 2 * a - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.2]⟩
      have hk := ih (2 * a - 1) (p - 2 ^ n) ht (by
        push_cast
        rw [← hp, pow_succ]
        ring)
      have hu := hm _ (chordPointMem hI hx hy ht) x hx
      rw [show ((2 * a - 1) * x + (1 - (2 * a - 1)) * y + x) / 2 =
        a * x + (1 - a) * y by ring] at hu
      linarith only [hk, hu]

theorem note_217_dyadic (hI : I.OrdConnected) (hm : MidpointConvexOn I f)
    (hx : x ∈ I) (hy : y ∈ I) (p q : ℤ) (ha : (p : ℝ) / 2 ^ q ∈ Icc (0 : ℝ) 1) :
    let a := (p : ℝ) / 2 ^ q
    f (a * x + (1 - a) * y) ≤ a * f x + (1 - a) * f y := by
  cases q with
  | ofNat n =>
    refine chordOnDyadicGrid hI hm hx hy n _ p ha ?_
    change (p : ℝ) / 2 ^ (n : ℤ) * 2 ^ n = (p : ℝ)
    rw [zpow_natCast, div_mul_cancel₀ _ (by positivity)]
  | negSucc n =>
    refine chordOnDyadicGrid hI hm hx hy 0 _ (p * 2 ^ (n + 1)) ha ?_
    simp [zpow_negSucc, div_inv_eq_mul]

abbrev MidpointConvexBelowDyadicChords := @note_217_dyadic

theorem note_217 (hI : I.OrdConnected) (hf : ContinuousOn f I) (hm : MidpointConvexOn I f)
    (hx : x ∈ I) (hy : y ∈ I) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    f (a * x + (1 - a) * y) ≤ a * f x + (1 - a) * f y := by
  let D := {t : ℝ | ∃ (p : ℤ) (n : ℕ), t = (p : ℝ) / 2 ^ (n + 1)}
  have hd : Dense D := Chapter01.exercise_1_9_6
  have hc : closure (Ioo (0 : ℝ) 1 ∩ D) = Icc 0 1 := by
    refine Subset.antisymm
      (closure_minimal (fun _ ht => Ioo_subset_Icc_self ht.1) isClosed_Icc) ?_
    have hs : Ioo (0 : ℝ) 1 ⊆ closure (Ioo 0 1 ∩ D) := hd.open_subset_closure_inter isOpen_Ioo
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal hs isClosed_closure
  refine le_on_closure (s := Ioo (0 : ℝ) 1 ∩ D)
    (f := fun t => f (t * x + (1 - t) * y)) (g := fun t => t * f x + (1 - t) * f y)
    ?_ ?_ (by fun_prop) (x := a) (by rwa [hc])
  · rintro t ⟨ht, p, n, hp⟩
    have he : t = (p : ℝ) / 2 ^ ((n + 1 : ℕ) : ℤ) := by rwa [zpow_natCast]
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [he] at ht' ⊢
    exact note_217_dyadic hI hm hx hy p (↑(n + 1 : ℕ)) ht'
  · rw [hc]
    exact hf.comp' (f := fun t : ℝ => t * x + (1 - t) * y) (by fun_prop)
      (fun _ ht => chordPointMem hI hx hy ht)

abbrev ContinuousMidpointConvexBelowAllChords := @note_217

theorem exercise_7_13_7 (_ho : IsOpen I) (hI : I.OrdConnected) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ MidpointConvexOn I f := by
  rw [note_217_chord hI]
  constructor
  · intro h x hx y hy
    have hu := h x hx y hy (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [show 1 / 2 * x + (1 - 1 / 2) * y = (x + y) / 2 by ring] at hu
    linarith
  · exact fun hm _ hx _ hy _ ha => note_217 hI hf hm hx hy ha

abbrev ContinuousConvexIffMidpointConvex := @exercise_7_13_7

/-- A rational linear functional normalized at 1 fixes all rationals. Its
real-valued version cannot fix √2, so it cannot be continuous. -/
theorem note_217_counterexample :
    ∃ f : ℝ → ℝ, MidpointConvexOn univ f ∧ ¬ Continuous f ∧ ¬ ConvexOn ℝ univ f := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let f (x : ℝ) : ℝ := φ x
  have hn : ¬ Continuous f := by
    intro hf
    have he : f = id := by
      refine (Rat.denseRange_cast (𝕜 := ℝ)).equalizer hf continuous_id ?_
      funext q
      change (φ (q : ℝ) : ℝ) = (q : ℝ)
      have hq : φ (q : ℝ) = q := by
        rw [← Rat.smul_one_eq_cast ℝ q, map_smul, hφ]
        simp
      rw [hq]
    exact irrational_sqrt_two.ne_rat (φ (√2)) (congrFun he (√2)).symm
  refine ⟨f, ?_, hn, fun hc => hn (continuousOn_univ.mp (hc.continuousOn isOpen_univ))⟩
  intro x _ y _
  have hadd (u v : ℝ) : f (u + v) = f u + f v := by simp [f]
  have h := hadd ((x + y) / 2) ((x + y) / 2)
  rw [show (x + y) / 2 + (x + y) / 2 = x + y by ring, hadd x y] at h
  linarith

abbrev DiscontinuousMidpointConvexButNotConvex := note_217_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter07
