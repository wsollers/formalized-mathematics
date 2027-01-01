import Vasudeva.MetricSpaces.Chapter02.TentSeries
import Vasudeva.MetricSpaces.Chapter01.Differentiable
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter
open scoped Topology

def p099_l02 (σ : ℝ) (f : UnitCurve) (x : segment) (L : ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, (x : ℝ) + σ*h ∈ segment →
    |(Chapter01.extendCurve f (x + σ*h) - f x) / (σ*h) - L| < ε
abbrev FiniteSideLimit := p099_l02

theorem p099_l02_counterexample (f : UnitCurve) (L : ℝ) :
    FiniteSideLimit 1 f ⟨1, by simp [segment]⟩ L := by
  intro ε positive
  refine ⟨1, one_pos, ?_⟩
  rintro h ⟨large, _⟩ ⟨_, cap⟩
  change (1 : ℝ) + 1*h ≤ 1 at cap
  linarith
abbrev VacuousEndpointDerivative := p099_l02_counterexample

theorem p099_l02_corrected :
    {f : UnitCurve | ∃ x : segment, ∃ L, FiniteSideLimit 1 f x L} = univ := by
  exact eq_univ_of_forall fun f => ⟨_, 0, p099_l02_counterexample f 0⟩
abbrev UnrestrictedRightLimitClass := p099_l02_corrected

def sideWitnesses (σ : ℝ) (n : ℕ) := {p : UnitCurve × segment |
  ∀ h ∈ Ioo 0 (stepRadius n), (p.2 : ℝ) + σ*h ∈ segment ∧
    |Chapter01.extendCurve p.1 (p.2 + σ*h) - p.1 p.2| ≤ ((n : ℝ)+1)*h}
def p099_l11 (σ : ℝ) (n : ℕ) := Prod.fst '' sideWitnesses σ n
abbrev BoundedSlopeClass := p099_l11

theorem p099_l12 (n : ℕ) (f : UnitCurve) :
    f ∈ BoundedSlopeClass 1 n ↔ ∃ x : segment, x.val ≤ 1 - stepRadius n ∧
      ∀ h ∈ Ioo 0 (stepRadius n),
        |(Chapter01.extendCurve f (x.val+h) - f x)/h| ≤ (n : ℝ)+1 := by
  constructor
  · rintro ⟨⟨_, x⟩, bounds, rfl⟩
    refine ⟨x, ?_, fun h inside => ?_⟩
    · by_contra! beyond
      obtain ⟨h, larger, small⟩ := exists_between (show 1 - x.val < stepRadius n by linarith)
      have positive : 0 < h := by linarith [x.property.2]
      have cap : x.val + 1*h ≤ 1 := (bounds h ⟨positive, small⟩).1.2
      linarith
    · rw [abs_div, abs_of_pos inside.1, div_le_iff₀ inside.1]
      simpa using (bounds h inside).2
  · rintro ⟨x, before, slopes⟩
    refine ⟨(f,x), fun h inside => ?_, rfl⟩
    have estimate := slopes h inside
    rw [abs_div, abs_of_pos inside.1, div_le_iff₀ inside.1] at estimate
    change x.val + 1*h ∈ segment ∧ _
    exact ⟨⟨by linarith [inside.1, x.property.1], by linarith [inside.2]⟩, by simpa using estimate⟩
abbrev RightWitnessRange := p099_l12

theorem p099_l17 (σ : ℝ) : Monotone (BoundedSlopeClass σ) := by
  rintro m n earlier _ ⟨⟨f,x⟩, bounds, rfl⟩
  refine ⟨(f,x), fun h inside => ?_, rfl⟩
  have comparison : stepRadius n ≤ stepRadius m :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨belongs, bound⟩ := bounds h ⟨inside.1, inside.2.trans_le comparison⟩
  exact ⟨belongs, bound.trans (mul_le_mul_of_nonneg_right (by gcongr) inside.1.le)⟩
abbrev IncreasingSlopeClasses := p099_l17

def sideDifferentiable (σ : ℝ) := {f : UnitCurve | ∃ x : segment,
  (∃ r > 0, ∀ h ∈ Ioo 0 r, (x : ℝ) + σ*h ∈ segment) ∧ ∃ L, FiniteSideLimit σ f x L}
theorem p099_l18 {σ : ℝ} (direction : |σ| = 1) :
    sideDifferentiable σ ⊆ ⋃ n, BoundedSlopeClass σ n := by
  rintro f ⟨x, ⟨r, positive, admissible⟩, L, limit⟩
  obtain ⟨δ, large, near⟩ := limit 1 one_pos
  obtain ⟨n, small⟩ := smallRadius (lt_min (lt_min positive large)
    (show (0 : ℝ) < 1/(|L|+1) by positivity))
  have bound : |L|+1 < (n : ℝ)+1 := by
    have compare := (lt_min_iff.mp small).2
    unfold stepRadius at compare
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at compare
    linarith
  obtain ⟨first, second⟩ := lt_min_iff.mp (lt_min_iff.mp small).1
  refine mem_iUnion.mpr ⟨n, (f,x), ?_, rfl⟩
  intro h inside
  have belongs := admissible h ⟨inside.1, inside.2.trans first⟩
  refine ⟨belongs, ?_⟩
  have close := near h ⟨inside.1, inside.2.trans second⟩ belongs
  have estimate := dist_triangle ((Chapter01.extendCurve f (x+σ*h) - f x)/(σ*h)) L 0
  rw [dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.dist_eq, abs_div, abs_mul, direction, one_mul, abs_of_pos inside.1] at estimate
  exact (div_le_iff₀ inside.1).mp (by linarith)
abbrev FiniteSlopesCovered := @p099_l18

theorem equation_2_2 (a b c d e f : ℝ) :
    |a-f| ≤ |a-b| + |b-c| + |c-d| + |d-e| + |e-f| := by
  simp only [← Real.dist_eq]
  linarith [dist_triangle a b c, dist_triangle a c d, dist_triangle a d e,
    dist_triangle a e f]
abbrev FiveTermIncrementBound := equation_2_2

theorem p099_l28_i (σ : ℝ) (n : ℕ) : IsClosed (BoundedSlopeClass σ n) := by
  apply isClosedMap_fst_of_compactSpace
  let condition := fun h : ℝ => {p : UnitCurve × segment |
    (p.2 : ℝ) + σ*h ∈ segment ∧
      |Chapter01.extendCurve p.1 (p.2 + σ*h) - p.1 p.2| ≤ ((n : ℝ)+1)*h}
  have equal : sideWitnesses σ n = ⋂ h ∈ Ioo 0 (stepRadius n), condition h := by
    ext; simp [sideWitnesses, condition]
  rw [equal]
  apply isClosed_biInter
  intro h _
  have continuous : Continuous (fun p : UnitCurve × segment => (p.2 : ℝ) + σ*h) := by fun_prop
  exact (isClosed_Icc.preimage continuous).inter
    (isClosed_le ((continuous_fst.eval (continuous_projIcc.comp continuous)).sub
      (continuous_fst.eval continuous_snd)).abs continuous_const)
abbrev ClosedSlopeClasses := p099_l28_i

private lemma probes (u : ℝ) {P : ℝ} (positive : 0 < P) :
    ∃ a ∈ Ioo 0 (2*P), ∃ b ∈ Ioo 0 (2*P),
      Tent ((u+a)/P) = 0 ∧ Tent ((u+b)/P) = 1/2 := by
  let j := ⌊u/P⌋ + 1
  let a := (j : ℝ)*P - u
  have below : u/P < (j : ℝ) := by simpa [j] using Int.lt_floor_add_one (u/P)
  have above : (j : ℝ) ≤ u/P + 1 := by simp [j, Int.floor_le]
  have large : 0 < a := sub_pos.mpr ((div_lt_iff₀ positive).mp below)
  have small : a ≤ P := by
    have comparison := (le_div_iff₀ positive).mp (show (j : ℝ)-1 ≤ u/P by linarith)
    unfold a; linarith
  refine ⟨a, ⟨large, by linarith⟩, a+P/2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [show (u+a)/P = (j : ℝ) by unfold a; field_simp; ring]
    simp [Tent, example_2_4_8_tent]
  · rw [show (u+(a+P/2))/P = 1/2 + (j : ℝ) by unfold a; field_simp; ring, shiftTent]
    exact (figure_2_7 _).1 ⟨by norm_num, le_rfl⟩

-- Errata Vasudeva-018: the proof does not use a rectangle.
theorem p100_l17 {σ : ℝ} (direction : |σ| = 1) (n : ℕ) :
    Dense (BoundedSlopeClass σ n)ᶜ := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε positive
  have controlled := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, large, close⟩ := Metric.uniformContinuous_iff.mp controlled (ε/16) (by positivity)
  let M := (n : ℝ)+1
  have slope : 0 < M := by unfold M; positivity
  let P := min (min δ (stepRadius n)) (ε/(16*M)) / 2
  have period : 0 < P := half_pos (lt_min (lt_min large (radiusPositive n)) (by positivity))
  have size : 2*P ≤ min (min δ (stepRadius n)) (ε/(16*M)) := by unfold P; linarith
  let g : UnitCurve := ⟨fun x => f x + ε * Tent (σ*x.val/P),
    f.continuous.add (continuous_const.mul (p101_l01.1.comp
      (show Continuous (fun x : segment => σ*x.val/P) by fun_prop)))⟩
  refine ⟨g, ?_, (ContinuousMap.dist_lt_iff positive).mpr fun x => ?_⟩
  · rintro ⟨⟨_, x⟩, bounds, rfl⟩
    have sign : σ*σ = 1 := by nlinarith [sq_abs σ]
    have estimate (h : ℝ) (inside : h ∈ Ioo 0 (2*P)) :
        |ε*Tent ((σ*x.val+h)/P) - ε*Tent (σ*x.val/P)| < ε/8 := by
      have smaller := inside.2.trans_le size
      have within := lt_min_iff.mp (lt_min_iff.mp smaller).1
      obtain ⟨member, bound⟩ := bounds h ⟨inside.1, within.2⟩
      let y : segment := ⟨x.val+σ*h, member⟩
      have near : dist y x < δ := by
        change dist (x.val+σ*h) x.val < δ
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, direction, one_mul, abs_of_pos inside.1]
        exact within.1
      have small := close near
      rw [Real.dist_eq, abs_lt] at small
      have restricted : |g y - g x| ≤ M*h := by
        change |g (projIcc 0 1 zero_le_one (x.val+σ*h)) - g x| ≤ M*h at bound
        rw [projIcc_of_mem _ member] at bound
        exact bound
      have shift : σ*y.val = σ*x.val + h := by
        change σ*(x.val+σ*h) = _; rw [mul_add, ← mul_assoc, sign, one_mul]
      change |f y + ε*Tent (σ*y.val/P) - (f x + ε*Tent (σ*x.val/P))| ≤ M*h at restricted
      rw [shift, abs_le] at restricted
      have short := (lt_div_iff₀ (by positivity : 0 < 16*M)).mp (lt_min_iff.mp smaller).2
      rw [abs_lt]
      constructor <;> linarith [small.1, small.2, restricted.1, restricted.2]
    obtain ⟨a, first, b, second, low, high⟩ := probes (σ*x.val) period
    have left := estimate a first
    have right := estimate b second
    rw [low, abs_lt] at left
    rw [high, abs_lt] at right
    linarith [left.1, right.2]
  · change dist (f x) (f x + ε*Tent (σ*x.val/P)) < ε
    rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos positive,
      abs_of_nonneg (p101_l01.2 _).1]
    nlinarith [(p101_l01.2 (σ*x.val/P)).2]
abbrev DenseSteepPerturbations := @p100_l17

theorem p100_l24_counterexample :
    let f : ℝ → ℝ := id
    let vertical : ℝ × ℝ := (0, 1)
    let edge : ℝ × ℝ := (1-0, (f 1 - 1/2) - (f 0 - 1/2))
    edge.1 * vertical.1 + edge.2 * vertical.2 ≠ 0 := by norm_num
abbrev SlantedStripNotRectangle := p100_l24_counterexample

theorem p099_l28_ii {σ : ℝ} (direction : |σ| = 1) (n : ℕ) :
    interior (BoundedSlopeClass σ n) = ∅ ∧ IsNowhereDense (BoundedSlopeClass σ n) :=
  let empty := interior_eq_empty_iff_dense_compl.mpr (p100_l17 direction n)
  ⟨empty, (p099_l28_i σ n).isNowhereDense_iff.mpr empty⟩
abbrev ThinSlopeClasses := @p099_l28_ii

-- The one-sided derivative needs room in its direction because of Errata Vasudeva-017.
theorem p099_l20 {σ : ℝ} (direction : |σ| = 1) :
    IsMeagre (sideDifferentiable σ) ∧ SecondCategory (sideDifferentiable σ)ᶜ := by
  have small := (isMeagre_iUnion fun n => (p099_l28_ii direction n).2.isMeagre).mono
    (p099_l18 direction)
  exact ⟨small, remark_2_4_2_vii (union_compl_self _) small (theorem_2_4_3 UnitCurve)⟩
abbrev RareFiniteSideDerivatives := @p099_l20

theorem p098_l55 :
    let someSide := sideDifferentiable 1 ∪ sideDifferentiable (-1)
    IsMeagre someSide ∧ SecondCategory someSideᶜ ∧ someSideᶜ.Nonempty := by
  intro someSide
  have small : IsMeagre someSide :=
    (p099_l20 (σ := 1) (by norm_num)).1.union (p099_l20 (σ := -1) (by norm_num)).1
  have large := remark_2_4_2_vii (union_compl_self _) small (theorem_2_4_3 UnitCurve)
  exact ⟨small, large, nonempty_of_not_isMeagre large⟩
abbrev GenericCurvesLackBothSideDerivatives := p098_l55
end Vasudeva.MetricSpaces.Chapter02
