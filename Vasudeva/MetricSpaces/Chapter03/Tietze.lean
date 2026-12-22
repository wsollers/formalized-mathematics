import Vasudeva.MetricSpaces.Chapter03.FunctionSeries
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Metric Filter Topology
variable {X : Type*} [MetricSpace X] {A : Set X} {f : X → ℝ} {M m : ℝ}

-- 137:44-56 The two outer level sets are closed, inhabited and disjoint.
theorem p137_l44 (closed : IsClosed A) (regular : ContinuousOn f A) (positive : 0 < M)
    (lower : IsGLB (f '' A) (-M)) (upper : IsLUB (f '' A) M) :
    let L := {x ∈ A | f x ≤ -(M/3)}
    let R := {x ∈ A | M/3 ≤ f x}
    IsClosed L ∧ IsClosed R ∧ L.Nonempty ∧ R.Nonempty ∧ Disjoint L R := by
  intro L R
  refine ⟨closed.isClosed_le regular continuousOn_const,
    closed.isClosed_le continuousOn_const regular, ?_, ?_, ?_⟩
  · by_contra missing
    have bound : -(M/3) ≤ -M := lower.2 (by
      rintro _ ⟨x, member, rfl⟩
      exact le_of_not_ge fun low => missing ⟨x, member, low⟩)
    linarith
  · by_contra missing
    have bound : M ≤ M/3 := upper.2 (by
      rintro _ ⟨x, member, rfl⟩
      exact le_of_not_ge fun high => missing ⟨x, member, high⟩)
    linarith
  · exact disjoint_left.mpr fun _ left right => by linarith [left.2, right.2]
abbrev OuterLevelsSeparated := @p137_l44

-- 137:31-138:16 Distance interpolation gives a third-sized correction strict outside the domain.
theorem proposition_3_6_14 (closed : IsClosed A) (regular : ContinuousOn f A) (positive : 0 < M)
    (lower : IsGLB (f '' A) (-M)) (upper : IsLUB (f '' A) M) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, |g x| ≤ M/3) ∧
      (∀ x ∉ A, |g x| < M/3) ∧ ∀ x ∈ A, |f x - g x| ≤ 2*M/3 := by
  let L := {x ∈ A | f x ≤ -(M/3)}
  let R := {x ∈ A | M/3 ≤ f x}
  obtain ⟨left, right, first, second, apart⟩ := p137_l44 closed regular positive lower upper
  have denom : ∀ x, 0 < infDist x L + infDist x R := p123_l28 left right apart first second
  let g := fun x => M/3 * ((infDist x L - infDist x R)/(infDist x L + infDist x R))
  have norm (x : X) : |g x| = M/3 * (|infDist x L - infDist x R| /
      (infDist x L + infDist x R)) := by
    unfold g
    rw [abs_mul, abs_of_pos (by positivity : 0 < M/3), abs_div, abs_of_pos (denom x)]
  have bound (x : X) : |g x| ≤ M/3 := by
    rw [norm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (denom x)).mpr
      (abs_le.mpr (by constructor <;> linarith [show 0 ≤ infDist x L from infDist_nonneg,
        show 0 ≤ infDist x R from infDist_nonneg])))
  have regularDistance := fun S : Set X => (example_3_4_2_ii S).2.continuous
  refine ⟨g, continuous_const.mul (((regularDistance L).sub (regularDistance R)).div
    ((regularDistance L).add (regularDistance R)) fun x => (denom x).ne'), bound, ?_, ?_⟩
  · intro x outside
    have posL : 0 < infDist x L := lt_of_le_of_ne infDist_nonneg
      (fun eq => outside (((left.mem_iff_infDist_zero first).mpr eq.symm).1))
    have posR : 0 < infDist x R := lt_of_le_of_ne infDist_nonneg
      (fun eq => outside (((right.mem_iff_infDist_zero second).mpr eq.symm).1))
    rw [norm]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (denom x)).mpr
      (abs_lt.mpr (by constructor <;> linarith)))
  intro x member
  have low := lower.1 (mem_image_of_mem f member)
  have high := upper.1 (mem_image_of_mem f member)
  have nonzero := (denom x).ne'
  by_cases small : f x ≤ -(M/3)
  · have zero := infDist_zero_of_mem (show x ∈ L from ⟨member, small⟩)
    have value : g x = -(M/3) := by
      unfold g
      rw [← mul_div_assoc, div_eq_iff nonzero, zero]
      ring
    rw [value, abs_le]; constructor <;> linarith
  by_cases large : M/3 ≤ f x
  · have zero := infDist_zero_of_mem (show x ∈ R from ⟨member, large⟩)
    have value : g x = M/3 := by
      unfold g
      rw [← mul_div_assoc, div_eq_iff nonzero, zero]
      ring
    rw [value, abs_le]; constructor <;> linarith
  rw [abs_le]; constructor <;> linarith [abs_le.mp (bound x)]
abbrev OneThirdCorrection := @proposition_3_6_14

lemma extensionWithExtrema (closed : IsClosed A) (regular : ContinuousOn f A)
    (lower : IsGLB (f '' A) m) (upper : IsLUB (f '' A) M) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f A ∧ (∀ x, g x ∈ Icc m M) ∧
      (m < M → ∀ x ∉ A, g x ∈ Ioo m M) := by
  have inhabited : A.Nonempty := by
    by_contra missing
    have impossible : m + 1 ≤ m := lower.2 (by
      rintro _ ⟨x, member, _⟩; exact (missing ⟨x, member⟩).elim)
    linarith
  let original : C(A, ℝ) := ⟨A.restrict f, continuousOn_iff_continuous_restrict.mp regular⟩
  have bounds (x : A) : original x ∈ Icc m M :=
    ⟨lower.1 (mem_image_of_mem _ x.property), upper.1 (mem_image_of_mem _ x.property)⟩
  obtain ⟨h, within, agrees⟩ := original.exists_restrict_eq_forall_mem_of_closed bounds
    ⟨_, bounds ⟨inhabited.choose, inhabited.choose_spec⟩⟩ closed
  let g := fun x => (h x + infDist x A * ((m+M)/2))/(1+infDist x A)
  have positive (x : X) : 0 < 1 + infDist x A := add_pos_of_pos_of_nonneg one_pos infDist_nonneg
  have distance := (example_3_4_2_ii A).2.continuous
  refine ⟨g, (h.continuous.add (distance.mul continuous_const)).div
    (continuous_const.add distance) (fun x => (positive x).ne'), ?_, ?_, ?_⟩
  · intro x member
    have same : h x = f x := DFunLike.congr_fun agrees ⟨x,member⟩
    simp [g, infDist_zero_of_mem member, same]
  · intro x
    have comparison := mul_le_mul_of_nonneg_left ((within x).1.trans (within x).2)
      (show 0 ≤ infDist x A from infDist_nonneg)
    exact ⟨(le_div_iff₀ (positive x)).mpr (by linarith [(within x).1]),
      (div_le_iff₀ (positive x)).mpr (by linarith [(within x).2])⟩
  · intro gap x outside
    have nonzero : 0 < infDist x A := lt_of_le_of_ne infDist_nonneg
      (fun eq => outside ((closed.mem_iff_infDist_zero inhabited).mpr eq.symm))
    have comparison := mul_lt_mul_of_pos_left gap nonzero
    exact ⟨(lt_div_iff₀ (positive x)).mpr (by linarith [(within x).1]),
      (div_lt_iff₀ (positive x)).mpr (by linarith [(within x).2])⟩

-- 138:17-139:42 A bounded extension may take strictly interior values off the closed set.
theorem theorem_3_6_15 (closed : IsClosed A) (regular : ContinuousOn f A)
    (below : BddBelow (f '' A)) (above : BddAbove (f '' A)) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f A ∧
      ∀ m M, IsGLB (f '' A) m → IsLUB (f '' A) M →
        (∀ x, g x ∈ Icc m M) ∧ (m < M → ∀ x ∉ A, g x ∈ Ioo m M) := by
  rcases A.eq_empty_or_nonempty with rfl | inhabited
  · refine ⟨fun _ => 0, continuous_const, by simp, fun m M lower _ => ?_⟩
    have impossible : m + 1 ≤ m := lower.2 (by simp [lowerBounds])
    linarith
  have least := isGLB_csInf (inhabited.image f) below
  have greatest := isLUB_csSup (inhabited.image f) above
  obtain ⟨g, continuous, agrees, bounds⟩ := extensionWithExtrema closed regular least greatest
  refine ⟨g, continuous, agrees, fun m M lower upper => ?_⟩
  rw [le_antisymm (least.2 lower.1) (lower.2 least.1),
    le_antisymm (upper.2 greatest.1) (greatest.2 upper.1)]
  exact bounds
abbrev StrictTietze := @theorem_3_6_15

-- 138:60-139:42 A geometric decomposition of a symmetric extension realizes all residual estimates.
theorem equation_3_15 (closed : IsClosed A) (regular : ContinuousOn f A) (positive : 0 < M)
    (lower : IsGLB (f '' A) (-M)) (upper : IsLUB (f '' A) M) :
    ∃ terms : ℕ → X → ℝ, (∀ n, Continuous (terms n)) ∧
    (∀ n x, |terms n x| ≤ (2/3 : ℝ)^n * M/3) ∧
    (∀ n x, x ∉ A → |terms n x| < (2/3 : ℝ)^n * M/3) ∧
    (∀ n x, x ∈ A → |f x - partialSum terms n x| ≤ (2/3 : ℝ)^(n+1)*M) ∧
    definition_3_6_9 terms (fun x => ∑' n, terms n x) := by
  obtain ⟨g, continuous, agrees, controls⟩ :=
    theorem_3_6_15 closed regular ⟨_, lower.1⟩ ⟨_, upper.1⟩
  obtain ⟨bounded, strict⟩ := controls _ _ lower upper
  let terms := fun n : ℕ => fun x => (2/3 : ℝ)^n * g x / 3
  have size (n : ℕ) (x : X) : |terms n x| = (2/3 : ℝ)^n * |g x| / 3 := by
    simp [terms, abs_div, abs_mul, abs_pow]
  have bound (n : ℕ) (x : X) : |terms n x| ≤ (2/3 : ℝ)^n * M / 3 := by
    rw [size]; gcongr; exact abs_le.mpr (bounded x)
  refine ⟨terms, fun n => by unfold terms; fun_prop, bound, ?_, ?_, ?_⟩
  · intro n x outside
    rw [size]; gcongr; exact abs_lt.mpr (strict (by linarith) x outside)
  · intro n x inside
    have identity : f x - partialSum terms n x = (2/3 : ℝ)^(n+1)*g x := by
      rw [← agrees inside]
      unfold partialSum terms
      rw [← Finset.sum_div, ← Finset.sum_mul, geom_sum_eq (by norm_num : (2/3 : ℝ) ≠ 1)]
      ring
    rw [identity, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2/3 : ℝ)^(n+1))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (bounded x)) (by positivity)
  · exact (theorem_3_6_12 (((summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num)).mul_right M).div_const 3) bound).1
abbrev GeometricTietzeResidual := @equation_3_15

-- 139:44-51 The arctangent transform stays inside its open range and inverts continuously.
theorem remark_3_6_16 (closed : IsClosed A) (regular : ContinuousOn f A) :
    ∃ h : C(X, ℝ), (∀ x, h x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) ∧
      Continuous (fun x => Real.tan (h x)) ∧ EqOn (fun x => Real.tan (h x)) f A := by
  let original : C(A, ℝ) := ⟨A.restrict f, continuousOn_iff_continuous_restrict.mp regular⟩
  let squeezed : C(A, ℝ) := ⟨fun x => Real.arctan (original x), Real.continuous_arctan.comp original.continuous⟩
  have bounds (x : A) : squeezed x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by simpa [squeezed] using Real.neg_pi_div_two_lt_arctan (original x), Real.arctan_lt_pi_div_two _⟩
  obtain ⟨h, within, agrees⟩ := squeezed.exists_restrict_eq_forall_mem_of_closed bounds
    (nonempty_Ioo.mpr (by linarith [Real.pi_pos])) closed
  refine ⟨h, within, continuous_iff_continuousAt.mpr fun x =>
    (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo (within x)).ne').comp'
      h.continuous.continuousAt, ?_⟩
  intro x member
  have same : h x = Real.arctan (f x) := DFunLike.congr_fun agrees ⟨x, member⟩
  change Real.tan (h x) = f x
  rw [same, Real.tan_arctan]
abbrev UnboundedTietze := @remark_3_6_16

end Vasudeva.MetricSpaces.Chapter03
