import Zorich.MathematicalAnalysis2.Chapter09.MappingContinuity
import Zorich.MathematicalAnalysis2.Chapter09.Category
import Mathlib.Algebra.Order.Field.GeomSum

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Function

-- PDF 51:20–29. Retain the strict bounds on the coefficient, but the
-- inequality between distances in (9.20) is non-strict.
def definition_9_7_1 {X : Type*} (f : X → X) (a : X) := f a = a

variable {X : Type*} [MetricSpace X] {f : X → X} {q : ℝ}

def p051_l26 (f : X → X) (q : ℝ) :=
  0 < q ∧ q < 1 ∧ ∀ x y, dist (f x) (f y) ≤ q * dist x y

def definition_9_7_2 (f : X → X) := ∃ q, p051_l26 f q

-- PDF 51:30–34. The empty complete space admits a contraction
-- but has no point from which to begin the iteration.
theorem theorem_9_7_obstruction :
    CompleteSpace (∅ : Set ℝ) ∧ ∃ g : (∅ : Set ℝ) → (∅ : Set ℝ),
      definition_9_7_2 g ∧ ¬ ∃ a, definition_9_7_1 g a := by
  refine ⟨exercise_9_5_2_a_obstruction.1, id,
    ⟨1/2, by norm_num, by norm_num, fun x _ => x.property.elim⟩, ?_⟩
  rintro ⟨x, _⟩
  exact x.property.elim

-- PDF 51:35–38. Iteration realizes the recursion in the theorem.
omit [MetricSpace X] in
theorem p051_l35 (f : X → X) (x : X) :
    f^[0] x = x ∧ ∀ n : ℕ, f^[n+1] x = f (f^[n] x) :=
  ⟨rfl, fun n => iterate_succ_apply' f n x⟩

-- PDF 52:3–8. Apply the contraction inequality successively.
theorem p052_l03 (contracts : p051_l26 f q) (x : X) (n : ℕ) :
    dist (f^[n+1] x) (f^[n] x) ≤ q^n * dist (f x) x := by
  induction n with
  | zero => simp
  | succ n induction =>
    calc
      _ = dist (f (f^[n+1] x)) (f (f^[n] x)) := by
        rw [(p051_l35 f x).2 (n+1), (p051_l35 f x).2 n]
      _ ≤ q * dist (f^[n+1] x) (f^[n] x) := contracts.2.2 _ _
      _ ≤ q * (q^n * dist (f x) x) := mul_le_mul_of_nonneg_left induction contracts.1.le
      _ = _ := by rw [pow_succ']; ring

-- PDF 52:9–14. Sum the successive jumps and bound the finite geometric tail.
theorem p052_l09 (contracts : p051_l26 f q) (x : X) (n k : ℕ) :
    dist (f^[n+k] x) (f^[n] x) ≤ q^n / (1-q) * dist (f x) x := by
  rw [dist_comm]
  calc
    _ ≤ ∑ i ∈ Finset.Ico n (n+k), q^i * dist (f x) x := by
      apply dist_le_Ico_sum_of_dist_le (f := fun i => f^[i] x) (Nat.le_add_right n k)
      intro i _ _
      rw [dist_comm]
      exact p052_l03 contracts x i
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (geom_sum_Ico_le_of_lt_one contracts.1.le contracts.2.1) dist_nonneg

-- PDF 52:15–16. The bound tends to zero independently of the later index.
theorem p052_l15 (contracts : p051_l26 f q) (x : X) : CauchySeq (fun n => f^[n] x) := by
  apply cauchySeq_of_le_tendsto_0' (fun n => q^n / (1-q) * dist (f x) x)
  · intro n m order
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le order
    rw [dist_comm]
    exact p052_l09 contracts x n k
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one contracts.1.le contracts.2.1).div_const
    (1-q)).mul_const (dist (f x) x)

-- PDF 52:17–20. This is the only use of completeness.
theorem p052_l17 [CompleteSpace X] (contracts : p051_l26 f q) (x : X) :
    ∃ a, Tendsto (fun n => f^[n] x) atTop (𝓝 a) :=
  (definition_9_5_3 X).mp inferInstance _ (p052_l15 contracts x)

-- PDF 52:21–22. The same tolerance works in the domain.
theorem p052_l21 (contracts : p051_l26 f q) : Continuous f := by
  apply (definition_9_6_4 f).mpr
  intro a
  apply (p047_l36 f a).mpr
  intro ε positive
  refine ⟨ε, positive, fun x near => ?_⟩
  exact (contracts.2.2 a x).trans_lt ((mul_le_of_le_one_left dist_nonneg contracts.2.1.le).trans_lt near)

-- PDF 52:23–28. The shifted sequence has both a and f(a) as limits.
theorem p052_l23 (contracts : p051_l26 f q) {x a : X}
    (limit : Tendsto (fun n => f^[n] x) atTop (𝓝 a)) : definition_9_7_1 f a := by
  have shifted : Tendsto (fun n => f (f^[n] x)) atTop (𝓝 a) := by
    simpa only [comp_def, iterate_succ_apply'] using limit.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (((p052_l21 contracts).tendsto a).comp limit) shifted

-- PDF 52:29–33. A positive distance cannot contract to itself.
theorem p052_l29 (contracts : p051_l26 f q) {a b : X}
    (first : definition_9_7_1 f a) (second : definition_9_7_1 f b) : a = b := by
  by_contra different
  have smaller := contracts.2.2 a b
  rw [show f a = a from first, show f b = b from second] at smaller
  exact (mul_lt_of_lt_one_left (dist_pos.mpr different) contracts.2.1).not_ge smaller

-- PDF 52:34–41. Pass to the limit in the later index with n fixed.
theorem p052_l34 (contracts : p051_l26 f q) {x a : X}
    (limit : Tendsto (fun n => f^[n] x) atTop (𝓝 a)) (n : ℕ) :
    dist a (f^[n] x) ≤ q^n / (1-q) * dist (f x) x := by
  apply le_of_tendsto ((limit.comp (tendsto_add_atTop_nat n)).dist tendsto_const_nhds)
  exact Eventually.of_forall fun k => by
    simpa only [comp_apply, add_comm k n] using p052_l09 contracts x n k

-- PDF 51:30–52:41. Begin at one point, then identify every other
-- iteration limit by uniqueness. This gives (9.21) for every start.
theorem theorem_9_7_corrected [CompleteSpace X] [Nonempty X] (contracts : p051_l26 f q) :
    ∃ a, definition_9_7_1 f a ∧ (∀ b, definition_9_7_1 f b → b = a) ∧
      ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 a) ∧
        ∀ n, dist a (f^[n] x) ≤ q^n / (1-q) * dist (f x) x := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a, limit⟩ := p052_l17 contracts x
  have fixed := p052_l23 contracts limit
  refine ⟨a, fixed, fun _ other => p052_l29 contracts other fixed, fun y => ?_⟩
  obtain ⟨b, other⟩ := p052_l17 contracts y
  obtain rfl := p052_l29 contracts (p052_l23 contracts other) fixed
  exact ⟨other, p052_l34 contracts other⟩

section Stability
variable {Ω : Type*} {family : Ω → X → X} {a : Ω → X}

-- PDF 52:49–50. The coefficient is shared by the whole family.
def p052_l49 (family : Ω → X → X) :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t x y, dist (family t x) (family t y) ≤ q * dist x y

-- PDF 53:9–17. Start the iteration at the old fixed point, and set
-- n = 0 in (9.21) for the map with the new parameter.
theorem p053_l09 [CompleteSpace X] (uniform : ∀ t, p051_l26 (family t) q)
    (fixed : ∀ t, definition_9_7_1 (family t) (a t)) (t₀ t : Ω) :
    dist (a t) (a t₀) ≤ 1 / (1-q) * dist (family t (a t₀)) (family t₀ (a t₀)) := by
  letI : Nonempty X := ⟨a t₀⟩
  obtain ⟨b, _, unique, iteration⟩ := theorem_9_7_corrected (uniform t)
  have bound := (iteration (a t₀)).2 0
  rw [unique (a t) (fixed t), show family t₀ (a t₀) = a t₀ from fixed t₀]
  simpa using bound

-- PDF 52:43–53:21. Only the old fixed point is needed in the
-- pointwise parameter continuity hypothesis.
theorem proposition_9_7 [CompleteSpace X] [TopologicalSpace Ω] {t₀ : Ω}
    (uniform : p052_l49 family) (parameter : ∀ x, ContinuousAt (fun t => family t x) t₀)
    (fixed : ∀ t, definition_9_7_1 (family t) (a t)) : ContinuousAt a t₀ := by
  obtain ⟨q, pos, less, bound⟩ := uniform
  have contracts (t : Ω) : p051_l26 (family t) q := ⟨pos, less, bound t⟩
  have tends : Tendsto (fun t => dist (family t (a t₀)) (family t₀ (a t₀))) (𝓝 t₀) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (parameter (a t₀))
  have upper := tends.const_mul (1 / (1-q))
  rw [mul_zero] at upper
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
      (fun _ => dist_nonneg) (p053_l09 contracts fixed t₀))

-- PDF 53:7–12. When there is a starting point the family of
-- solutions itself is supplied by the preceding theorem.
theorem p053_l07 [CompleteSpace X] [Nonempty X] [TopologicalSpace Ω] {t₀ : Ω}
    (uniform : p052_l49 family) (parameter : ∀ x, ContinuousAt (fun t => family t x) t₀) :
    ∃ a : Ω → X, (∀ t, definition_9_7_1 (family t) (a t)) ∧ ContinuousAt a t₀ := by
  have solutions (t : Ω) : ∃ x, definition_9_7_1 (family t) x := by
    obtain ⟨q, pos, less, bound⟩ := uniform
    obtain ⟨x, fixed, _⟩ := theorem_9_7_corrected
      (show p051_l26 (family t) q from ⟨pos, less, bound t⟩)
    exact ⟨x, fixed⟩
  choose a fixed using solutions
  exact ⟨a, fixed, proposition_9_7 uniform parameter fixed⟩

end Stability

abbrev FixedPointOfMapping := @definition_9_7_1
abbrev ContractionWithCoefficient := @p051_l26
abbrev ContractionMapping := @definition_9_7_2
abbrev EmptyContractionHasNoFixedPoint := theorem_9_7_obstruction
abbrev IterationRecursion := @p051_l35
abbrev SuccessiveIterationDistances := @p052_l03
abbrev GeometricTailEstimate := @p052_l09
abbrev IterationsAreCauchy := @p052_l15
abbrev IterationsConverge := @p052_l17
abbrev ContractingMapContinuous := @p052_l21
abbrev IterationLimitIsFixed := @p052_l23
abbrev ContractingFixedPointUnique := @p052_l29
abbrev PicardIterationError := @p052_l34
abbrev PicardBanachFixedPoint := @theorem_9_7_corrected
abbrev UniformlyContractingFamily := @p052_l49
abbrev FixedPointVariationBound := @p053_l09
abbrev StabilityOfFixedPoints := @proposition_9_7
abbrev ContinuousFamilyOfSolutions := @p053_l07

end
end Zorich.MathematicalAnalysis2.Chapter09
