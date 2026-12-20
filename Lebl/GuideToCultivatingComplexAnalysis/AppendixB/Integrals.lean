import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Uniform
import Lebl.BasicAnalysis1.Chapter06.Concentration
import Lebl.BasicAnalysis1.Chapter06.PointwiseLimits
import Lebl.BasicAnalysis1.Chapter05.Steps
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Lebl.BasicAnalysis1 Chapter02 Chapter05 Chapter06 Set Filter MeasureTheory
open scoped Topology

abbrev p270_l04 := p235_l69
abbrev PointwiseLimitCanChangeArea := p270_l04
abbrev p270_l06 := p198_l81
abbrev CharacteristicFunction := p270_l06

def narrow (n : ℕ) (x : ℝ) := idx n * ElementaryStep (Ioo 0 (reciprocal n)) x

theorem example_B_1_11 :
    (∀ n, Has (narrow n) 0 1 1) ∧ PW narrow (fun _ => 0) (Icc 0 1) ∧
    Has (fun _ => 0) 0 1 0 := by
  refine ⟨fun n => ?_, fun x hx => ?_, by simpa using example_5_1_11 zero_le_one 0⟩
  · have s : Shape (Ioo 0 (reciprocal n)) 0 (reciprocal n) :=
      ⟨(recPos n).le, Subset.rfl, Ioo_subset_Icc_self⟩
    obtain ⟨h,e⟩ := exercise_5_2_12 zero_le_one s
    have w := h.scale (idx n)
    rw [e,overlap,min_eq_right (recUnit n).2,max_self,sub_zero,
      max_eq_right (recPos n).le,recMul] at w
    exact w
  refine tendsto_const_nhds.congr' ?_
  rcases hx.1.eq_or_lt with h|h
  · subst x; simp [narrow,ElementaryStep,p198_l81]
  filter_upwards [example_2_1_4.eventually (gt_mem_nhds h)] with n hn
  have j : x ∉ Ioo 0 (reciprocal n) := fun i => hn.not_ge i.2.le
  simp only [narrow,ElementaryStep,p198_l81,indicator_of_notMem j,mul_zero]
abbrev OpenIntervalPulses := example_B_1_11

abbrev theorem_B_1_12 := @theorem_6_2_4
abbrev UniformRiemannInterchange := @theorem_B_1_12

variable {a b c v : ℝ} {f g : ℝ → ℝ}

-- Values at the cuts are arbitrary. The index v records the integral
-- of the step function, not a tag chosen in each closed cell.
inductive Step (g : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | flat {a b k} (e : a ≤ b) (h : ∀ x ∈ Ioo a b, g x = k) : Step g a b (k*(b-a))
  | join {a b c u v} (l : Step g a b u) (r : Step g b c v) : Step g a c (u+v)

theorem Step.has (h : Step g a b v) : Has g a b v := by
  induction h with
  | flat e k => exact Chapter05.flat e _ k
  | join _ _ l r => exact l.join r

private theorem Step.congr (h : Step g a b v) (e : EqOn f g (Ioo a b)) : Step f a b v := by
  induction h with
  | flat p k => exact .flat p fun x i => (e i).trans (k x i)
  | join p q l r =>
    exact .join (l (e.mono (Ioo_subset_Ioo le_rfl q.has.1.1)))
      (r (e.mono (Ioo_subset_Ioo p.has.1.1 le_rfl)))

def envelope (r : ℝ → ℝ → Prop) (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {v | ∃ g, Step g a b v ∧ ∀ x ∈ Icc a b, r (g x) (f x)}

def p270_l21 (f : ℝ → ℝ) (a b : ℝ) :=
  (sInf (envelope (· ≥ ·) f a b), sSup (envelope (· ≤ ·) f a b))
abbrev UpperAndLowerStepIntegrals := p270_l21

private theorem realize (r : ℝ → ℝ → Prop) (refl : ∀ x, r x x) (w : ℝ → ℝ → ℝ)
    (p : Part a b) (h : ∀ x y, a ≤ x → x < y → y ≤ b →
      ∀ t ∈ Icc x y, r (w x y) (f t)) : p.sum w ∈ envelope r f a b := by
  induction p with
  | point x =>
    refine ⟨f, ?_,fun t _ => refl _⟩
    simpa [Part.sum] using (Step.flat (g := f) (k := 0) (le_refl x) (by simp))
  | @cell x y e => exact ⟨fun _ => w x y,.flat e.le (fun _ _ => rfl),h x y le_rfl e le_rfl⟩
  | @join x y z p q l m =>
    obtain ⟨u,hu,ku⟩ := l fun a b i j k => h a b i j (k.trans q.le)
    obtain ⟨v,hv,kv⟩ := m fun a b i j k => h a b (p.le.trans i) j k
    refine ⟨fun t => if t ≤ y then u t else v t,
      .join (hu.congr fun t ht => if_pos ht.2.le) (hv.congr fun t ht => if_neg ht.1.not_ge),
      fun t ht => ?_⟩
    dsimp only
    split
    · exact ku t ⟨ht.1,by assumption⟩
    · exact kv t ⟨by linarith,ht.2⟩

theorem p270_l51 (e : a ≤ b) (h : Bd f a b) :
    p270_l21 f a b = (upper f a b,lower f a b) ∧
    ((p270_l21 f a b).1 = (p270_l21 f a b).2 → Has f a b (p270_l21 f a b).1) := by
  have l (p : Part a b) : p.L f ∈ envelope (· ≤ ·) f a b :=
    realize _ le_refl _ p fun _ _ i _ j x hx => ((h.sub i j).localBounds x hx).1
  have u (p : Part a b) : p.U f ∈ envelope (· ≥ ·) f a b :=
    realize (· ≥ ·) (fun _ => le_rfl) (hi f) p fun _ _ i _ j x hx => ((h.sub i j).localBounds x hx).2
  have lb : upper f a b ∈ lowerBounds (envelope (· ≥ ·) f a b) := by
    rintro _ ⟨g,k,w⟩
    exact (proposition_5_2_6 e h k.has.1.2.1 w).2.1.trans_eq
      ((p185_l36 k.has.1).2.symm.trans k.has.2)
  have ub : lower f a b ∈ upperBounds (envelope (· ≤ ·) f a b) := by
    rintro _ ⟨g,k,w⟩
    exact (((k.has.2.symm.trans (area_of_le e)).le).trans
      (proposition_5_2_6 e k.has.1.2.1 h w).1)
  have p : p270_l21 f a b = (upper f a b,lower f a b) := by
    apply Prod.ext
    · refine le_antisymm (le_csInf ⟨_,single e,rfl⟩ ?_) (le_csInf ⟨_,u (single e)⟩ lb)
      rintro _ ⟨p,rfl⟩; exact csInf_le ⟨_,lb⟩ (u p)
    refine le_antisymm (csSup_le ⟨_,l (single e)⟩ ub) (csSup_le ⟨_,single e,rfl⟩ ?_)
    rintro _ ⟨p,rfl⟩; exact le_csSup ⟨_,ub⟩ (l p)
  refine ⟨p,?_⟩
  rw [p]
  exact fun k => ⟨⟨e,h,k.symm⟩,(area_of_le e).trans k.symm⟩
abbrev DarbouxEnvelopeCriterion := @p270_l51

abbrev p270_l64 := @p237_l39
abbrev UniformRiemannLimitBounded := @p270_l64
abbrev p271_l21 := @proposition_5_2_5
abbrev OppositeDarbouxSumInequalities := @p271_l21

theorem remark_B_1_13 {F : ℕ → ℝ → ℝ} {B : ℝ}
    (m : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Icc a b)))
    (t : PW F f (Icc a b)) (h : ∀ n, ∀ x ∈ Icc a b, |F n x| ≤ B) :
    Tendsto (fun n => ∫ x in Icc a b, F n x) atTop (𝓝 (∫ x in Icc a b, f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B) m
    (integrableOn_const measure_Icc_lt_top.ne) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa [Real.norm_eq_abs] using h n x hx
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact t x hx
abbrev LebesgueBoundedConvergence := @remark_B_1_13
abbrev p271_l102 := example_6_2_6
abbrev PointwiseRiemannLimitNeedNotBeIntegrable := p271_l102
abbrev exercise_B_1_12 := exercise_6_2_4
abbrev GaussianIntegralsVanishAwayFromZero := exercise_B_1_12
abbrev exercise_B_1_13_a := exercise_6_2_12_a
abbrev IncreasingUnboundedAreas := exercise_B_1_13_a
abbrev exercise_B_1_13_b := exercise_6_2_12_b
abbrev NegativeFirstAlternatingAreas := exercise_B_1_13_b

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
