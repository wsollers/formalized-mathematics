import Zorich.MathematicalAnalysis2.Chapter10.ComplexImplicitBranch
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Metric Topology Polynomial

variable {n : ℕ}

-- Write the coefficients in ascending powers, so c i is the
-- printed coefficient cₙ₋ᵢ. The leading coefficient stays fixed.
noncomputable def monicEquation (c : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private theorem monicEquationSmooth (k : ℕ) :
    ContDiff ℂ k (fun p : (Fin n → ℂ) × ℂ => (monicEquation p.1).eval p.2) := by
  simp only [monicEquation, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact (contDiff_snd.pow n).add (ContDiff.sum fun i _ =>
    ((contDiff_apply ℂ ℂ i).comp contDiff_fst).mul (contDiff_snd.pow (i : ℕ)))

private theorem monicEquationNeZero (c : Fin n → ℂ) : monicEquation c ≠ 0 :=
  (monic_X_pow_add (degree_sum_fin_lt c)).ne_zero

-- Comparing the degree with the number of distinct zeros accounts
-- for the entire multiset of roots, including multiplicities.
private theorem completeRootList {c a : Fin n → ℂ} (distinct : Function.Injective a)
    (zeros : ∀ i, (monicEquation c).eval (a i) = 0) :
    (monicEquation c).roots = (Finset.univ.image a).val := by
  apply roots_eq_of_degree_eq_card
  · intro z member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact zeros i
  · have degree : (monicEquation c).degree = n := by
      unfold monicEquation
      rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X_pow]
      exact degree_sum_fin_lt c
    rw [degree, Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]

private theorem simpleRootDerivative {c a : Fin n → ℂ} (distinct : Function.Injective a)
    (zeros : ∀ i, (monicEquation c).eval (a i) = 0) (i : Fin n) :
    (monicEquation c).derivative.eval (a i) ≠ 0 := by
  intro vanishes
  have repeated := (one_lt_rootMultiplicity_iff_isRoot (monicEquationNeZero c)).mpr
    (show (monicEquation c).IsRoot (a i) ∧ (monicEquation c).derivative.IsRoot (a i)
      from ⟨zeros i, vanishes⟩)
  rw [← count_roots, completeRootList distinct zeros] at repeated
  exact (not_lt_of_ge (Multiset.nodup_iff_count_le_one.mp (Finset.univ.image a).nodup _)) repeated

-- Run the implicit function argument over ℂ. Invertibility holds
-- along the graph on a smaller ball, independent of the order k.
private theorem smoothSimpleRoot {c : Fin n → ℂ} {z : ℂ}
    (zero : (monicEquation c).eval z = 0)
    (simple : (monicEquation c).derivative.eval z ≠ 0) :
    ∃ r > 0, ∃ f : (Fin n → ℂ) → ℂ, f c = z ∧
      (∀ d ∈ ball c r, (monicEquation d).eval (f d) = 0) ∧
      ∀ k : ℕ, ContDiffOn ℂ k f (ball c r) := by
  let p := (c,z)
  let F := fun q : (Fin n → ℂ) × ℂ => (monicEquation q.1).eval q.2
  let D := fderiv ℂ F
  have smooth : ContDiff ℂ 1 F := by simpa using (monicEquationSmooth (n := n) 1)
  have derivative (q) : HasFDerivAt F (D q) q :=
    (smooth.differentiable one_ne_zero q).hasFDerivAt
  have slice : HasFDerivAt (fun y => (monicEquation c).eval y)
      (secondPartialOperator (D p)) z :=
    (derivative p).comp z ((hasFDerivAt_const (𝕜 := ℂ) c z).prodMk (hasFDerivAt_id z))
  rw [← slice.hasDerivAt.unique ((monicEquation c).hasDerivAt z)] at simple
  have rectangle : IsOpen (implicitRectangle p 1 1) := isOpen_ball.prod isOpen_ball
  have data : ImplicitHypotheses p 1 1 F D := by
    refine ⟨zero_lt_one, zero_lt_one, zero, smooth.continuous.continuousAt, ?_,
      (smooth.continuous_fderiv one_ne_zero).continuousAt, invertibleComplexPartial _ simple⟩
    intro q hq
    exact ⟨rectangle.interior_eq.symm ▸ hq, fun h => F (q+h) - F q - D q h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (derivative q)).mono nhdsWithin_le_nhds⟩
  obtain ⟨U, around, V, _, f, maps, box, graph, value, atCenter⟩ := theorem_10_7 data
  obtain ⟨s, radius, inside, continuous⟩ :=
    implicitContinuousOnSmallBall data around maps box graph value atCenter
      smooth.continuous.continuousOn
  have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := tendsto_id.prodMk_nhds into
  have invertible := data.secondPartialContinuous.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (interiorOfInvertibleOperators data.invertible))
  obtain ⟨r, positive, points⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds p.1 radius) (along invertible))
  have smaller : ball c r ⊆ ball c s := fun _ hx => (points hx).1
  have zeros (d) (hd : d ∈ ball c r) :
      (d,f d) ∈ implicitRectangle p 1 1 ∧ F (d,f d) = 0 := by
    have member := inside (smaller hd)
    exact ⟨box ⟨member, maps member⟩, (graph d member _ (maps member)).mpr rfl⟩
  refine ⟨r, positive, f, value.symm, fun d hd => (zeros d hd).2, ?_⟩
  intro k
  exact implicitSmoothInduction data isOpen_ball (continuous.mono smaller) zeros
    (fun _ hx => (points hx).2) k (monicEquationSmooth k).contDiffOn

-- PDF 123:18–20. Supplied proof. Preserve the labeling at the
-- initial polynomial. Continuity keeps each pair of roots apart
-- after one more finite intersection of neighborhoods.
theorem exercise_10_7_7 {c a : Fin n → ℂ} (distinct : Function.Injective a)
    (zeros : ∀ i, (monicEquation c).eval (a i) = 0) :
    ∃ r > 0, ∃ f : Fin n → (Fin n → ℂ) → ℂ,
      (∀ i, f i c = a i) ∧
      (∀ i, ∀ k : ℕ, continuousOrder ℂ (ball c r) (f i) k) ∧
      ∀ d ∈ ball c r, Function.Injective (fun i => f i d) ∧
        ∀ z, (monicEquation d).eval z = 0 ↔ ∃ i, f i d = z := by
  choose s radius f through branches smooth using
    fun i => smoothSimpleRoot (zeros i) (simpleRootDerivative distinct zeros i)
  have continuous (i) : ContinuousAt (f i) c :=
    (smooth i 0).continuousOn.continuousAt (ball_mem_nhds _ (radius i))
  have together : ∀ᶠ d in 𝓝 c, ∀ i, d ∈ ball c (s i) :=
    eventually_all.mpr fun i => ball_mem_nhds _ (radius i)
  have apart : ∀ᶠ d in 𝓝 c, ∀ i j, i ≠ j → f i d ≠ f j d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases different : i ≠ j
    · have initial : f i c ≠ f j c := by rw [through, through]; exact distinct.ne different
      exact (((continuous i).ne_iff_eventually_ne (continuous j)).mp initial).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (different h).elim
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp (together.and apart)
  refine ⟨r, positive, f, through, ?_, ?_⟩
  · intro i k
    exact (continuousOrder_iff_stages isOpen_ball k).mpr
      (stagesOfSmooth isOpen_ball k ((smooth i k).mono fun _ hd => (inside hd).1 i))
  intro d hd
  have injective : Function.Injective (fun i => f i d) :=
    fun i j equal => Classical.byContradiction fun different => (inside hd).2 i j different equal
  have roots := completeRootList injective (c := d) (fun i => branches i d ((inside hd).1 i))
  refine ⟨injective, fun z => ?_⟩
  change (monicEquation d).IsRoot z ↔ _
  rw [← mem_roots (monicEquationNeZero d), roots, Finset.mem_val, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

abbrev SmoothLocalBranchesOfDistinctPolynomialRoots := @exercise_10_7_7

end Zorich.MathematicalAnalysis2.Chapter10
