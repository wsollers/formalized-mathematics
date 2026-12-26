import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.PiecewiseIntegral
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Topology

/-- On a dyadic subdivision, the endpoint bounds for an increasing
function have area gap equal to one cell width times the total rise. -/
private lemma monotoneStepBounds {f : ℝ → ℝ} (increasing : Monotone f)
    (n : ℕ) {a b : ℝ} (ordered : a ≤ b) :
    Chapter01.Riemann.Enclosure f a b ((1/2 : ℝ)^n * (b-a) * (f b - f a)) := by
  induction n generalizing a b with
  | zero =>
    refine ⟨fun _ => f a, fun _ => f b, _, _, .flat ordered (fun _ _ => rfl),
      .flat ordered (fun _ _ => rfl), fun _ ht => ⟨increasing ht.1, increasing ht.2⟩, ?_⟩
    ring
  | succ n previous =>
    let c := (a + b) / 2
    have left : a ≤ c := by unfold c; linarith
    have right : c ≤ b := by unfold c; linarith
    have combined := Chapter01.Riemann.Enclosure.join (previous left) (previous right)
    convert combined using 1
    unfold c
    ring

/-- Apply the Guide's step-function criterion to a monotone function. -/
lemma monotoneRiemannIntegrable {f : ℝ → ℝ} (increasing : Monotone f)
    {a b : ℝ} (ordered : a ≤ b) : Chapter01.Riemann.Integrable f a b := by
  intro ε positive
  have tends := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (b-a)).mul_const (f b - f a)
  simp only [zero_mul] at tends
  obtain ⟨n, small⟩ := (tends.eventually (gt_mem_nhds positive)).exists
  obtain ⟨l, u, x, y, low, high, bound, gap⟩ := monotoneStepBounds increasing n ordered
  exact ⟨l, u, x, y, low, high, bound, gap.trans_lt small⟩

def stepTerm (q : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  if q n ≤ x then (1:ℝ)/2/2^n else 0

def p176_l41 (q : ℕ → ℝ) (x : ℝ) := ∑' n, stepTerm q x n
abbrev JumpSeries := p176_l41

lemma stepSum (q : ℕ → ℝ) (x : ℝ) : Summable (stepTerm q x) := by
  apply Summable.of_nonneg_of_le _ _ (summable_geometric_two' 1)
  · intro i; unfold stepTerm; split <;> positivity
  intro i; unfold stepTerm; split
  · exact le_rfl
  positivity

/-- Supplied solution of Exercise 7.2.10(a), p. 176. Allow arbitrary
thresholds. In particular every rational in (0, 1] occurs when q
enumerates the rationals in [0, 1]. At each such threshold the
corresponding term separates the value from every value to its left. -/
theorem exercise_7_2_10_a (q : ℕ → ℝ) :
    Monotone (JumpSeries q) ∧ (∀ x, JumpSeries q x ∈ Icc (0:ℝ) 1) ∧
      Chapter01.Riemann.Integrable (JumpSeries q) 0 1 ∧
      IntervalIntegrable (JumpSeries q) MeasureTheory.volume 0 1 ∧
      ∀ n, q n ∈ Ioc (0:ℝ) 1 → ¬ContinuousWithinAt (JumpSeries q) (Icc 0 1) (q n) := by
  have term_le (x y : ℝ) (h : x ≤ y) (i : ℕ) : stepTerm q x i ≤ stepTerm q y i := by
    unfold stepTerm
    by_cases j : q i ≤ x
    · simp [j,j.trans h]
    rw [if_neg j]; split <;> positivity
  have increasing : Monotone (JumpSeries q) :=
    fun x y h => (stepSum q x).tsum_le_tsum (term_le x y h) (stepSum q y)
  refine ⟨increasing, fun x => ⟨tsum_nonneg (fun i => by unfold stepTerm; split <;> positivity),?_⟩,
    monotoneRiemannIntegrable increasing zero_le_one,
    increasing.intervalIntegrable, fun n hn continuous => ?_⟩
  · refine ((stepSum q x).tsum_le_tsum ?_ (summable_geometric_two' 1)).trans_eq
      (tsum_geometric_two' 1)
    intro i; unfold stepTerm; split
    · exact le_rfl
    positivity
  let weight : ℝ := 1/2/2^n
  have positive : 0 < weight := by unfold weight; positivity
  have fromLeft : 𝓝[<] (q n) ≤ 𝓝[Icc 0 1] (q n) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hn.1]
    exact nhdsWithin_mono _ fun _ hw => ⟨hw.1.le,hw.2.le.trans hn.2⟩
  obtain ⟨x, hx, close⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hn.1)).and
    ((continuous.tendsto.mono_left fromLeft).eventually
      (lt_mem_nhds (sub_lt_self (JumpSeries q (q n)) positive)))).exists
  have difference := (stepSum q (q n)).sub (stepSum q x)
  have lower := difference.le_tsum n (fun i _ => sub_nonneg.mpr (term_le x (q n) hx.2.le i))
  rw [(stepSum q (q n)).tsum_sub (stepSum q x)] at lower
  have gap : weight ≤ JumpSeries q (q n) - JumpSeries q x := by
    simpa [stepTerm,hx.2.not_ge,JumpSeries,p176_l41, weight] using lower
  linarith only [gap, close]
abbrev GeometricJumpDiscontinuities := exercise_7_2_10_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
