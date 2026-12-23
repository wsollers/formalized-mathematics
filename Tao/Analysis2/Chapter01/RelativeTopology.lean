import Tao.Analysis2.Chapter01.OpenClosed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! §1.3. Relative topology (PDF 28–29). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set
open scoped Classical

variable {X : Type*} {d : X → X → ℝ}

theorem p028_l05 : ¬ OpenIn RealDistance {1} ∧ OpenIn discreteDistance {(1 : ℝ)} := by
  refine ⟨fun h => ?_, ((remark_1_2_14 example_1_1_4).2.2.2 _).1⟩
  obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a example_1_1_4 _).2.mp h 1 rfl
  have hmem : (1 + r / 2 : ℝ) ∈ OpenBall RealDistance 1 r := by
    change |1 + r / 2 - 1| < r
    rw [abs_lt]
    constructor <;> linarith
  have heq : 1 + r / 2 = 1 := hb hmem
  linarith

abbrev SingletonDependsOnMetric := p028_l05

def definition_1_3_3_open (d : X → X → ℝ) (Y E : Set X) : Prop :=
  E ⊆ Y ∧ OpenIn (fun x y : Y => d x y) (Subtype.val ⁻¹' E)
abbrev RelativelyOpen := @definition_1_3_3_open

def definition_1_3_3_closed (d : X → X → ℝ) (Y E : Set X) : Prop :=
  E ⊆ Y ∧ ClosedIn (fun x y : Y => d x y) (Subtype.val ⁻¹' E)
abbrev RelativelyClosed := @definition_1_3_3_closed

theorem p029_l34 (d : X → X → ℝ) (Y : Set X) (x : Y) (r : ℝ) :
    Subtype.val '' OpenBall (fun a b : Y => d a b) x r = OpenBall d x.val r ∩ Y := by
  ext y
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨h, a.property⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨y, hy⟩, h, rfl⟩

abbrev RelativeBall := @p029_l34

theorem proposition_1_3_4_a (hd : MetricLaws d) (Y E : Set X) :
    RelativelyOpen d Y E ↔ ∃ V : Set X, OpenIn d V ∧ E = V ∩ Y := by
  have hY := example_1_1_5 hd Y
  constructor
  · rintro ⟨hEY, h⟩
    have hball := (proposition_1_2_15_a hY _).2.mp h
    have hex : ∀ x : E, ∃ r : ℝ, 0 < r ∧ OpenBall d x.val r ∩ Y ⊆ E := by
      intro x
      let a : Y := ⟨x.val, hEY x.property⟩
      obtain ⟨r, hr, hb⟩ := hball a x.property
      exact ⟨r, hr, fun y hy => hb (show (⟨y, hy.2⟩ : Y) ∈
        OpenBall (fun a b : Y => d a b) a r from hy.1)⟩
    choose r hr hb using hex
    let V := ⋃ x : E, OpenBall d x.val (r x)
    have hV : OpenIn d V := (proposition_1_2_15_g hd).1 _
      (fun x => (proposition_1_2_15_c hd x.val (r x) (hr x)).1)
    refine ⟨V, hV, Subset.antisymm ?_ ?_⟩
    · intro x hx
      exact ⟨mem_iUnion.mpr ⟨⟨x, hx⟩, (remark_1_2_4 hd x).2.1 _ (hr ⟨x, hx⟩)⟩, hEY hx⟩
    · rintro y ⟨hy, hYy⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      exact hb x ⟨hx, hYy⟩
  · rintro ⟨V, hV, rfl⟩
    refine ⟨inter_subset_right, (proposition_1_2_15_a hY _).2.mpr ?_⟩
    intro x hx
    obtain ⟨r, hr, hb⟩ := (proposition_1_2_15_a hd V).2.mp hV x.val hx.1
    exact ⟨r, hr, fun y hy => ⟨hb hy, y.property⟩⟩

abbrev RelativeOpenIntersection := @proposition_1_3_4_a

theorem proposition_1_3_4_b (hd : MetricLaws d) (Y E : Set X) :
    RelativelyClosed d Y E ↔ ∃ K : Set X, ClosedIn d K ∧ E = K ∩ Y := by
  have hY := example_1_1_5 hd Y
  constructor
  · rintro ⟨hEY, h⟩
    have ho : RelativelyOpen d Y (Y \ E) := by
      refine ⟨sdiff_subset, ?_⟩
      have heq : (Subtype.val ⁻¹' (Y \ E) : Set Y) = (Subtype.val ⁻¹' E)ᶜ := by
        ext y
        exact and_iff_right y.property
      rw [heq, proposition_1_2_15_e hY, compl_compl]
      exact h
    obtain ⟨V, hV, heq⟩ := (proposition_1_3_4_a hd _ _).mp ho
    refine ⟨Vᶜ, (proposition_1_2_15_e hd V).mp hV, ?_⟩
    ext x
    have he := Set.ext_iff.mp heq x
    have hi : x ∈ E → x ∈ Y := fun h => hEY h
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff] at he ⊢
    tauto
  · rintro ⟨K, hK, rfl⟩
    have ho : OpenIn d Kᶜ := (proposition_1_2_15_e hd _).mpr (by rwa [compl_compl])
    have hc := ((proposition_1_3_4_a hd Y _).mpr ⟨Kᶜ, ho, rfl⟩).2
    rw [proposition_1_2_15_e hY] at hc
    refine ⟨inter_subset_right, ?_⟩
    have heq : (Subtype.val ⁻¹' (K ∩ Y) : Set Y) =
        (Subtype.val ⁻¹' (Kᶜ ∩ Y))ᶜ := by
      ext y
      simp
    rw [heq]
    exact hc

abbrev RelativeClosedIntersection := @proposition_1_3_4_b
abbrev exercise_1_3_1 := @proposition_1_3_4_b
abbrev VerifyRelativeClosed := @exercise_1_3_1

def horizontalAxis : Set (Coordinates 2) := {p | p 1 = 0}
def axisSegment : Set (Coordinates 2) := {p | -1 < p 0 ∧ p 0 < 1 ∧ p 1 = 0}

def onAxis (x : ℝ) : horizontalAxis := ⟨![x, 0], rfl⟩

theorem p028_l12 : Function.Bijective onAxis ∧
    ∀ x y : ℝ, euclideanDistance (onAxis x).val (onAxis y).val = RealDistance x y := by
  constructor
  · constructor
    · intro x y heq
      exact congrArg (fun p : horizontalAxis => p.val 0) heq
    · intro p
      refine ⟨p.val 0, Subtype.ext (funext fun i => ?_)⟩
      fin_cases i
      · rfl
      · exact (show p.val 1 = 0 from p.property).symm
  · intro x y
    simp [euclideanDistance, Fin.sum_univ_two, onAxis, Real.sqrt_sq_eq_abs,
      RealDistance, p016_l14]

abbrev AxisIsometry := p028_l12

theorem example_1_3_1 :
    (0 : Coordinates 2) ∈ axisSegment ∧
    (0 : Coordinates 2) ∉ InteriorOf euclideanDistance axisSegment ∧
    ¬ OpenIn euclideanDistance axisSegment ∧
    RelativelyOpen euclideanDistance horizontalAxis axisSegment ∧
    OpenBall euclideanDistance 0 1 ∩ horizontalAxis = axisSegment := by
  have h0 : (0 : Coordinates 2) ∈ axisSegment := by simp [axisSegment]
  have hi : (0 : Coordinates 2) ∉ InteriorOf euclideanDistance axisSegment := by
    rintro ⟨r, hr, h⟩
    have hm : ![0, r / 2] ∈ OpenBall euclideanDistance 0 r := by
      change euclideanDistance ![0, r / 2] 0 < r
      simpa [euclideanDistance, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hr)]
        using half_lt_self hr
    have he : r / 2 = 0 := (h hm).2.2
    linarith
  have heq : OpenBall euclideanDistance 0 1 ∩ horizontalAxis = axisSegment := by
    rw [example_1_2_2.1]
    ext p
    simp only [horizontalAxis, axisSegment, mem_inter_iff, mem_setOf_eq]
    by_cases hp : p 1 = 0
    · simp [hp, sq_lt_one_iff_abs_lt_one, abs_lt]
    · simp [hp]
  refine ⟨h0, hi, fun ho => hi ?_, (proposition_1_3_4_a (example_1_1_6 _) _ _).mpr
    ⟨_, (proposition_1_2_15_c (example_1_1_6 _) 0 1 zero_lt_one).1, heq.symm⟩, heq⟩
  exact (proposition_1_2_15_a (example_1_1_6 _) _).2.mp ho _ h0

abbrev SegmentOpenOnlyOnAxis := example_1_3_1

theorem example_1_3_2 :
    (1 : ℝ) ∈ ClosureOf RealDistance (Ico 0 1) ∧
    (1 : ℝ) ∉ Ico 0 1 ∧ (1 : ℝ) ∉ Ioo (-1) 1 ∧
    ¬ ClosedIn RealDistance (Ico 0 1) ∧ RelativelyClosed RealDistance (Ioo (-1) 1) (Ico 0 1) := by
  have hm : (1 : ℝ) ∈ ClosureOf RealDistance (Ico 0 1) := by
    change (1 : ℝ) ∈ ClosureOf dist (Ico 0 1)
    rw [closureBridge, closure_Ico (by norm_num)]
    norm_num
  refine ⟨hm, by norm_num, by norm_num, fun hc => ?_,
    (proposition_1_3_4_b example_1_1_4 _ _).mpr ⟨Ici 0, (closedBridge _).mpr isClosed_Ici, ?_⟩⟩
  · have := (proposition_1_2_15_b example_1_1_4 _).1.mp hc hm
    norm_num at this
  · ext x
    change (0 ≤ x ∧ x < 1) ↔ 0 ≤ x ∧ -1 < x ∧ x < 1
    exact ⟨fun h => ⟨h.1, by linarith [h.1], h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

abbrev HalfOpenRelativelyClosed := example_1_3_2

end
end Tao.Analysis2.Chapter01
