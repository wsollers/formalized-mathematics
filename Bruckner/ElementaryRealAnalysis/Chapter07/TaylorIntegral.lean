import Bruckner.ElementaryRealAnalysis.Chapter07.Taylor
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Choose

/-! §7.12, Theorem 7.45 (PDF 492 / printed 470).

Use the mesh-and-arbitrary-tags limit of Definition 8.12, not a continuity
assumption or a change of integral. The two tag choices giving the larger
and smaller value on each cell control the weighted oscillation. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Chapter04 Chapter08

namespace TaylorAux

variable {a b J ε : ℝ} {m : ℕ} {p t u : ℕ → ℝ} {f w H : ℝ → ℝ}

private theorem oscillation (h : ∀ v, TagsOn m p v → |TaggedSum f m p v - J| < ε)
    (ht : TagsOn m p t) (hu : TagsOn m p u) :
    (∑ i ∈ Finset.range m, |f (t i) - f (u i)| * (p (i + 1) - p i)) < 2 * ε := by
  let T i := if f (u i) ≤ f (t i) then t i else u i
  let U i := if f (u i) ≤ f (t i) then u i else t i
  have hT : TagsOn m p T := by
    intro i hi
    unfold T
    split <;> first | exact ht i hi | exact hu i hi
  have hU : TagsOn m p U := by
    intro i hi
    unfold U
    split <;> first | exact ht i hi | exact hu i hi
  have he (i : ℕ) : |f (t i) - f (u i)| = f (T i) - f (U i) := by
    by_cases hi : f (u i) ≤ f (t i)
    · simp only [T, U, if_pos hi, abs_of_nonneg (sub_nonneg.mpr hi)]
    · simp only [T, U, if_neg hi, abs_of_neg (sub_neg.mpr (lt_of_not_ge hi)), neg_sub]
  have heq : (∑ i ∈ Finset.range m, |f (t i) - f (u i)| * (p (i + 1) - p i)) =
      TaggedSum f m p T - TaggedSum f m p U := by
    simp only [TaggedSum, p510_l19, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he, mul_comm, mul_sub]
  rw [heq]
  linarith [(abs_lt.mp (h T hT)).2, (abs_lt.mp (h U hU)).1]

private theorem samples (hp : IntervalPartition a b m p)
    (hd : ∀ y ∈ Icc a b, HasDerivAt H (f y * w y) y) :
    ∃ u, TagsOn m p u ∧
      (∑ i ∈ Finset.range m, f (u i) * w (u i) * (p (i + 1) - p i)) = H b - H a := by
  have near (i : ℕ) (hi : i < m) :
      ∃ z ∈ Icc (p i) (p (i + 1)), f z * w z * (p (i + 1) - p i) =
        H (p (i + 1)) - H (p i) := by
    have hlt := hp.2.2.2 i hi
    have hs := cellSubset hp hi
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope H (fun y => f y * w y) hlt
      (fun y hy => (hd y (hs hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (hs (Ioo_subset_Icc_self hy)))
    exact ⟨z, Ioo_subset_Icc_self hz, (eq_div_iff (sub_pos.mpr hlt).ne').mp he⟩
  choose! u hu he using near
  refine ⟨u, hu, ?_⟩
  calc
    _ = ∑ i ∈ Finset.range m, (H (p (i + 1)) - H (p i)) :=
      Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_range_sub (fun i => H (p i)), hp.2.1, hp.2.2.1]

private theorem weightedFTC (hf : HasRiemannIntegral f a b J)
    (hw : ContinuousOn w (Icc a b)) (hd : ∀ y ∈ Icc a b, HasDerivAt H (f y * w y) y) :
    HasRiemannIntegral (fun y => f y * w y) a b (H b - H a) := by
  have hab := hf.1
  refine ⟨hab, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := p534_l04 hf
  let B := |M| + 1
  have hB : 0 < B := by unfold B; positivity
  have hb (y : ℝ) (hy : y ∈ Icc a b) : |f y| ≤ B :=
    (hM y hy).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let A := |C| + 1
  have hA : 0 < A := by unfold A; positivity
  have hA' (y : ℝ) (hy : y ∈ Icc a b) : |w y| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (hc y hy).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  let r := ε / (4 * A)
  let s := ε / (4 * B * (b - a))
  have hl := sub_pos.mpr hab
  obtain ⟨δ, hδ, h⟩ := hf.2 r (by unfold r; positivity)
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw) s (by unfold s; positivity)
  refine ⟨min δ η, lt_min hδ hη, fun m p t hp hm ht => ?_⟩
  obtain ⟨u, hu, he⟩ := samples hp hd
  have hp' : MeshBelow m p δ := fun i hi => (lt_min_iff.mp (hm i hi)).1
  have hosc := oscillation (fun v => h m p v hp hp') ht hu
  have hsum : TaggedSum (fun y => f y * w y) m p t =
      ∑ i ∈ Finset.range m, f (t i) * w (t i) * (p (i + 1) - p i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum, ← he, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i ∈ Finset.range m, (A * (|f (t i) - f (u i)| * (p (i + 1) - p i)) +
        B * s * (p (i + 1) - p i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hil := Finset.mem_range.mp hi
      have hlt := hp.2.2.2 i hil
      have hmesh := hm i hil
      have hti := ht i hil
      have hui := hu i hil
      have hs := cellSubset hp hil
      have hnear : dist (t i) (u i) < η := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hti.1, hti.2, hui.1, hui.2, (lt_min_iff.mp hmesh).2]
      have hw' := hη' _ (hs hti) _ (hs hui) hnear
      rw [Real.dist_eq] at hw'
      have hcell : |f (t i) * w (t i) - f (u i) * w (u i)| ≤
          A * |f (t i) - f (u i)| + B * s := by
        rw [show f (t i) * w (t i) - f (u i) * w (u i) =
            w (t i) * (f (t i) - f (u i)) + f (u i) * (w (t i) - w (u i)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hA' _ (hs hti)) (abs_nonneg _))
          (mul_le_mul (hb _ (hs hui)) hw'.le (abs_nonneg _) hB.le)
      rw [← sub_mul, abs_mul, abs_of_pos (sub_pos.mpr hlt), ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right hcell (sub_nonneg.mpr hlt.le)
    _ = A * (∑ i ∈ Finset.range m, |f (t i) - f (u i)| * (p (i + 1) - p i)) +
        B * s * (b - a) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sumWidths hp]
    _ < A * (2 * r) + B * s * (b - a) :=
      add_lt_add_left (mul_lt_mul_of_pos_left hosc hA) _
    _ < ε := by
      have h₁ : A * (2 * r) = ε / 2 := by unfold r; field_simp <;> ring
      have h₂ : B * s * (b - a) = ε / 4 := by unfold s; field_simp <;> ring
      linarith

theorem centerDerivative {I : Set ℝ} {n : ℕ} (ho : IsOpen I) (hf : Jet f n I)
    (x : ℝ) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun y => (n.factorial : ℝ) * TaylorPolynomial f n y x)
      (iteratedDeriv (n + 1) f t * (x - t) ^ n) t := by
  obtain ⟨hn, hD⟩ := lowerOrder ho hf
  have h := (hasDerivWithinAt_taylorWithinEval (x := x) ho.uniqueDiffOn self_mem_nhdsWithin
    ht (Subset.refl I) hn (hD t ht)).hasDerivAt (ho.mem_nhds ht)
  rw [iteratedDerivWithin_of_isOpen ho ht, smul_eq_mul] at h
  refine ((h.const_mul (n.factorial : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ho.mem_nhds ht] with y hy
    exact congrArg ((n.factorial : ℝ) * ·) (onOpen ho hy f n x)
  · have hn' : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp <;> ring

end TaylorAux

open TaylorAux

theorem theorem_7_45 {I : Set ℝ} {f : ℝ → ℝ} {n : ℕ} {c x : ℝ}
    (ho : IsOpen I) (hI : OrdConnected I) (hf : Jet f n I)
    (hint : ∀ a ∈ I, ∀ b ∈ I, a < b → RiemannIntegrable (iteratedDeriv (n + 1) f) a b)
    (hc : c ∈ I) (hx : x ∈ I) :
    ∃ J, OrientedRiemannIntegral (fun t => iteratedDeriv (n + 1) f t * (x - t) ^ n) c x J ∧
      TaylorRemainder f n c x = 1 / (n.factorial : ℝ) * J := by
  let H (t : ℝ) := (n.factorial : ℝ) * TaylorPolynomial f n t x
  have oriented (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
      HasRiemannIntegral (fun t => iteratedDeriv (n + 1) f t * (x - t) ^ n) a b (H b - H a) := by
    obtain ⟨J, hJ⟩ := hint a ha b hb hab
    exact weightedFTC (H := H) (w := fun t => (x - t) ^ n) hJ (by fun_prop)
      (fun t ht => centerDerivative ho hf x t (hI.out ha hb ht))
  refine ⟨H x - H c, ?_, ?_⟩
  · unfold OrientedRiemannIntegral p492_l15
    split_ifs with hcx hxc
    · exact oriented c x hc hx hcx
    · rw [neg_sub]
      exact oriented x c hx hc hxc
    · exact sub_eq_zero.mpr (congrArg H (le_antisymm (not_lt.mp hcx) (not_lt.mp hxc)))
  · have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold H TaylorRemainder p490_l29 TaylorPolynomial p490_l27
    rw [taylorWithinEval_self, ← mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hn, one_mul]

abbrev TaylorRiemannIntegralRemainder := @theorem_7_45

end Bruckner.ElementaryRealAnalysis.Chapter07
