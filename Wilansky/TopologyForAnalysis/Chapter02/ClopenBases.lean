import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology TopologicalSpace
variable {X : Type*}

theorem clopenLocalTest [TopologicalSpace X] :
    ZeroDimensional X ↔ ∀ x : X, ∀ U, x ∈ U → IsOpen U → ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  constructor
  · rintro ⟨B,basis,clopen⟩ x U inside opened
    obtain ⟨V,member,contains,included⟩ := basis.exists_subset_of_mem_open inside opened
    exact ⟨V,clopen V member,contains,included⟩
  · intro localTest
    exact ⟨{V | IsClopen V},isTopologicalBasis_of_isOpen_of_nhds
      (fun _ clopen => clopen.2) localTest,fun _ member => member⟩

theorem problem_2_6_104_a (X : Type*) : @ZeroDimensional X ⊥ := by
  letI : TopologicalSpace X := ⊥
  exact clopenLocalTest.2 fun x U inside _ => ⟨U,⟨⟨trivial⟩,trivial⟩,inside,Subset.rfl⟩
abbrev DiscreteClopenBase := problem_2_6_104_a

theorem problem_2_6_104_b (X : Type*) : @ZeroDimensional X ⊤ := by
  letI : TopologicalSpace X := ⊤
  apply clopenLocalTest.2
  intro x U inside opened
  have whole := ((TopologicalSpace.isOpen_top_iff _).1 opened).resolve_left
    (show U.Nonempty from ⟨x,inside⟩).ne_empty
  exact ⟨univ,isClopen_univ,trivial,by rw [whole]⟩
abbrev IndiscreteClopenBase := problem_2_6_104_b

private theorem missingCuts [TopologicalSpace X] {f : X → ℝ} (continuous : Continuous f)
    (cuts : ∀ a b : ℝ, a < b → ∃ c, a < c ∧ c < b ∧ ∀ x, f x ≠ c)
    (x : X) {r : ℝ} (positive : 0 < r) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ ∀ y ∈ V, |f y - f x| < r := by
  obtain ⟨a,lower,left,noLeft⟩ := cuts (f x-r) (f x) (by linarith)
  obtain ⟨b,right,upper,noRight⟩ := cuts (f x) (f x+r) (by linarith)
  have equal : f ⁻¹' Ioo a b = f ⁻¹' Icc a b := by
    ext y
    exact ⟨fun inside => ⟨inside.1.le,inside.2.le⟩,
      fun inside => ⟨lt_of_le_of_ne inside.1 (noLeft y).symm,lt_of_le_of_ne inside.2 (noRight y)⟩⟩
  refine ⟨f ⁻¹' Ioo a b,⟨by rw [equal]; exact isClosed_Icc.preimage continuous,
    isOpen_Ioo.preimage continuous⟩,⟨left,right⟩,?_⟩
  intro y inside
  exact abs_lt.2 ⟨by linarith [inside.1],by linarith [inside.2]⟩

theorem problem_2_6_105 : ZeroDimensional ℚ := by
  apply clopenLocalTest.2
  intro x U inside opened
  obtain ⟨r,positive,included⟩ := Metric.isOpen_iff.1 opened x inside
  obtain ⟨V,clopen,contains,small⟩ := missingCuts Rat.continuous_coe_real (by
    intro a b order
    obtain ⟨c,irrational,left,right⟩ := exists_irrational_btwn order
    exact ⟨c,left,right,fun q => (irrational.ne_rat q).symm⟩) x positive
  exact ⟨V,clopen,contains,fun y member => included (small y member)⟩
abbrev RationalClopenBase := problem_2_6_105

theorem problem_2_6_106 (X : Type*) : @ZeroDimensional X .cofinite ↔ Finite X := by
  constructor
  · intro zero
    by_contra infinite
    letI : Infinite X := ⟨infinite⟩
    letI : TopologicalSpace X := .cofinite
    obtain ⟨x,y,different⟩ := exists_pair_ne X
    have opened : IsOpen ({y}ᶜ : Set X) := (example_2_1_3 _).2 (.inr (by simp))
    obtain ⟨V,clopen,inside,included⟩ := clopenLocalTest.1 zero x _ different opened
    have proper : V ≠ univ := fun full => included (show y ∈ V by rw [full]; trivial) rfl
    have small := ((example_2_1_9 _).1 clopen.1).resolve_left proper
    exact small.infinite_compl (clopen.2 ⟨x,inside⟩)
  · intro finite
    rw [p030_l42 X]
    exact problem_2_6_104_a _
abbrev CofiniteClopenBaseCriterion := problem_2_6_106

def problem_2_6_109_def [TopologicalSpace X] (B : Set (Set X)) :=
  (∀ U ∈ B, IsOpen U ∧ U.Nonempty) ∧ ∀ U, IsOpen U → U.Nonempty → ∃ V ∈ B, V ⊆ U
abbrev Pseudobase := @problem_2_6_109_def

theorem problem_2_6_109 : ∃ B : Set (Set ℝ), Pseudobase B ∧ ¬ IsTopologicalBasis B := by
  let B := {U : Set ℝ | IsOpen U ∧ U.Nonempty ∧ 0 ∉ U}
  refine ⟨B,⟨fun _ member => ⟨member.1,member.2.1⟩,?_⟩,?_⟩
  · rintro U opened ⟨x,inside⟩
    have nonempty : (U \ {0}).Nonempty := by
      by_cases zero : x = 0
      · subst x
        obtain ⟨r,positive,included⟩ := (example_2_1_7 _).1 opened 0 inside
        exact ⟨r/2,included ⟨by linarith,by linarith⟩,(half_pos positive).ne'⟩
      · exact ⟨x,inside,zero⟩
    exact ⟨_,⟨opened.sdiff isClosed_singleton,nonempty,fun member => member.2 rfl⟩,sdiff_subset⟩
  · intro basis
    obtain ⟨U,member,inside⟩ := (show (0:ℝ) ∈ ⋃₀ B by rw [basis.sUnion_eq]; trivial)
    exact member.2.2 inside
abbrev AvoidingZeroPseudobase := problem_2_6_109

private theorem coordinateCriterion {P : Set (ℝ × ℝ)} {f g : P → ℝ}
    (first : Continuous f) (second : Continuous g) (avoidsFirst : ∀ p, Irrational (f p))
    (avoidsSecond : ∀ p, Irrational (g p))
    (controls : ∀ x y r, |f y - f x| < r → |g y - g x| < r → dist y x < r) :
    ZeroDimensional P := by
  have cuts (h : P → ℝ) (avoids : ∀ p, Irrational (h p)) (a b : ℝ) (order : a < b) :
      ∃ c, a < c ∧ c < b ∧ ∀ p, h p ≠ c := by
    obtain ⟨q,left,right⟩ := exists_rat_btwn order
    exact ⟨q,left,right,fun p => (avoids p).ne_rat q⟩
  apply clopenLocalTest.2
  intro x U inside opened
  obtain ⟨r,positive,included⟩ := Metric.isOpen_iff.1 opened x inside
  obtain ⟨A,clopenA,inA,left⟩ := missingCuts first (cuts f avoidsFirst) x positive
  obtain ⟨B,clopenB,inB,right⟩ := missingCuts second (cuts g avoidsSecond) x positive
  exact ⟨_,clopenA.inter clopenB,⟨inA,inB⟩,fun y member =>
    included (controls x y r (left y member.1) (right y member.2))⟩

theorem problem_2_6_201_a :
    ZeroDimensional {p : ℝ × ℝ | Irrational p.1 ∧ Irrational p.2} := by
  apply coordinateCriterion continuous_subtype_val.fst continuous_subtype_val.snd
    (fun p => p.property.1) (fun p => p.property.2)
  exact fun _ _ _ left right => max_lt left right
abbrev IrrationalPlaneClopenBase := problem_2_6_201_a

def mixedPlane := {p : ℝ × ℝ | (¬ Irrational p.1 ∧ Irrational p.2) ∨
  (Irrational p.1 ∧ ¬ Irrational p.2)}

theorem problem_2_6_201_b_exclusive : ZeroDimensional mixedPlane := by
  have diagonal (p : mixedPlane) : Irrational (p.val.1+p.val.2) ∧ Irrational (p.val.1-p.val.2) := by
    rcases p.property with ⟨rational,irrational⟩ | ⟨irrational,rational⟩
    · obtain ⟨q,equal⟩ := exists_rat_of_not_irrational rational
      rw [equal]
      exact ⟨irrational.ratCast_add _,irrational.ratCast_sub _⟩
    · obtain ⟨q,equal⟩ := exists_rat_of_not_irrational rational
      rw [equal]
      exact ⟨irrational.add_ratCast _,irrational.sub_ratCast _⟩
  refine coordinateCriterion (continuous_subtype_val.fst.add continuous_subtype_val.snd)
    (continuous_subtype_val.fst.sub continuous_subtype_val.snd)
    (fun p => (diagonal p).1) (fun p => (diagonal p).2) ?_
  intro x y r left right
  change max |y.val.1 - x.val.1| |y.val.2 - x.val.2| < r
  simp only [Pi.add_apply, Pi.sub_apply, abs_lt] at left right
  rw [max_lt_iff,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith
abbrev ExactlyOneRationalClopenBase := problem_2_6_201_b_exclusive

theorem problem_2_6_202 : ¬ ZeroDimensional ℝ := by
  intro zero
  obtain ⟨V,clopen,inside,included⟩ :=
    clopenLocalTest.1 zero 0 (Iio 1) (mem_Iio.mpr zero_lt_one) isOpen_Iio
  exact lt_irrefl (1:ℝ) (included (show (1:ℝ) ∈ V by rw [clopen.eq_univ ⟨_,inside⟩]; trivial))
abbrev RealLineNotZeroDimensional := problem_2_6_202

theorem problem_2_6_201_b_counterexample :
    ¬ ZeroDimensional {p : ℝ × ℝ | ¬ Irrational p.1 ∨ ¬ Irrational p.2} := by
  let P := {p : ℝ × ℝ | ¬ Irrational p.1 ∨ ¬ Irrational p.2}
  let axis : ℝ → P := fun t => ⟨(t,0),.inr not_irrational_zero⟩
  have continuous : Continuous axis :=
    (continuous_id.prodMk continuous_const).subtype_mk (fun _ => .inr not_irrational_zero)
  intro zero
  apply problem_2_6_202
  apply clopenLocalTest.2
  intro x U inside opened
  obtain ⟨V,clopen,contains,included⟩ := clopenLocalTest.1 zero (axis x)
    ((fun p : P => p.val.1) ⁻¹' U) inside (opened.preimage continuous_subtype_val.fst)
  exact ⟨_,clopen.preimage continuous,contains,fun _ member => included member⟩
abbrev InclusiveRationalGridContainsLine := problem_2_6_201_b_counterexample

end Wilansky.TopologyForAnalysis.Chapter02
