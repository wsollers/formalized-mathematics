import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Example 13.82 and the equivalence of (25) and (26). A field is extended
arbitrarily off D. All equations require the graph to lie in D; equality of
solutions is only on their interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter11
open Chapter08 (OrientedRiemannIntegral)
open scoped Topology

variable {D : Set (Rn 2)} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {S : Set ℝ}
  {a b x₀ y₀ : ℝ}

def p892_l22 (D : Set (Rn 2)) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ)
    (S : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  x₀ ∈ S ∧ φ x₀ = y₀ ∧ (∀ t ∈ S, !₂[t, φ t] ∈ D) ∧
    ∀ t ∈ S, HasDerivWithinAt φ (f t (φ t)) S t

abbrev PicardSolutionOn := p892_l22

theorem p892_l27 :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ∀ x : ℝ,
      HasDerivAt φ (x ^ 2 * Real.sin (x * φ x) + φ x * Real.exp (x * φ x)) x := by
  refine ⟨fun _ => 0, rfl, fun x => ?_⟩
  simpa using (hasDerivAt_const x (0 : ℝ))

abbrev ZeroSolvesTheSineExponentialEquation := p892_l27

theorem p892_l27_unique (h₀ : (0 : ℝ) ∈ Ioo a b) (hφ : φ 0 = 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt φ
      (x ^ 2 * Real.sin (x * φ x) + φ x * Real.exp (x * φ x)) x) :
    EqOn φ (fun _ => 0) (Ioo a b) := by
  let v (t y : ℝ) := t ^ 2 * Real.sin (t * y) + y * Real.exp (t * y)
  have hv : ContDiff ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2) := by
    have h₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) := contDiff_fst
    have h₂ : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.2) := contDiff_snd
    exact ((h₁.pow 2).mul (h₁.mul h₂).sin).add (h₂.mul (h₁.mul h₂).exp)
  intro x hx
  obtain ⟨u, hua, hu⟩ := exists_between (lt_min h₀.1 hx.1)
  obtain ⟨w, hw, hwb⟩ := exists_between (max_lt h₀.2 hx.2)
  have hs : Icc u w ⊆ Ioo a b := fun _ ht => ⟨hua.trans_le ht.1, ht.2.trans_lt hwb⟩
  have hc : ContinuousOn φ (Icc u w) := fun t ht => (hd t (hs ht)).continuousAt.continuousWithinAt
  -- The joint field need not be globally Lipschitz. Bound it only on
  -- the union of the two compact graphs being compared.
  let S := ((fun t => (t, φ t)) '' Icc u w) ∪ ((fun t => (t, (0 : ℝ))) '' Icc u w)
  have hc₀ : Continuous (fun t : ℝ => (t, (0 : ℝ))) := continuous_id.prodMk continuous_const
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hc)).union (isCompact_Icc.image hc₀)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hv.locallyLipschitz.locallyLipschitzOn
  have hl (t : ℝ) : LipschitzOnWith L (v t) {y | (t, y) ∈ S} := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    simpa only [dist_prod_same_left] using hL.dist_le_mul (t, y) hy (t, z) hz
  have he : EqOn φ (fun _ => 0) (Icc u w) := by
    refine ODE_solution_unique_of_mem_Icc (v := v) (s := fun t => {y | (t, y) ∈ S})
      (K := L) (fun t _ => hl t) (t₀ := 0) ⟨(lt_min_iff.mp hu).1, (max_lt_iff.mp hw).1⟩
      hc (fun t ht => hd t (hs (Ioo_subset_Icc_self ht)))
      (fun t ht => Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩) continuousOn_const
      (fun t _ => ?_) (fun t ht => Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) hφ
    simpa [v] using (hasDerivAt_const t (0 : ℝ))
  exact he ⟨(lt_min_iff.mp hu).2.le, (max_lt_iff.mp hw).2.le⟩

abbrev OnlyZeroSolvesTheSineExponentialInitialValueProblem := @p892_l27_unique

theorem p892_l31 (ha : a < 0) (hb : 0 < b) :
    ¬ ∃ φ, PicardSolutionOn univ (fun t _ => if t = 0 then 1 else 0) 0 0 (Ioo a b) φ := by
  rintro ⟨φ, _, _, _, hd⟩
  let g (t : ℝ) : ℝ := if t = 0 then 1 else 0
  obtain ⟨u, hu, hub⟩ := exists_between hb
  have hs : Icc 0 u ⊆ Ioo a b := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hub⟩
  have hd' : ∀ t ∈ Icc 0 u, HasDerivWithinAt φ (g t) (Icc 0 u) t :=
    fun t ht => (hd t (hs ht)).mono hs
  obtain ⟨t, ht, he⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hu.le hd'
    (m := 1 / 2) (by norm_num [g]) (by norm_num [g, hu.ne'])
  norm_num [g, ht.1.ne'] at he

abbrev DiscontinuousFieldWithoutALocalSolution := @p892_l31

def p892_l36 (D : Set (Rn 2)) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ)
    (S : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  x₀ ∈ S ∧ ContinuousOn φ S ∧ (∀ t ∈ S, !₂[t, φ t] ∈ D) ∧
    ∀ x ∈ S, OrientedRiemannIntegral (fun t => f t (φ t)) x₀ x (φ x - y₀)

abbrev PicardIntegralOn := p892_l36

abbrev p893_l04 (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) := ODE.picard f x₀ y₀
abbrev PicardOperator := p893_l04

namespace Picard

theorem coordinates : Continuous (fun z : ℝ × ℝ => (!₂[z.1, z.2] : Rn 2)) := by
  have hp : Continuous (fun z : ℝ × ℝ => ![z.1, z.2]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hp

abbrev ContinuousEuclideanPair := coordinates

theorem along (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hφ : ContinuousOn φ S) (hD : ∀ t ∈ S, !₂[t, φ t] ∈ D) :
    ContinuousOn (fun t => f t (φ t)) S := by
  have hg : ContinuousOn (fun t => (!₂[t, φ t] : Rn 2)) S :=
    coordinates.comp_continuousOn (continuousOn_id.prodMk hφ)
  exact hf.comp hg (fun t ht => hD t ht)

abbrev ContinuousFieldAlongAdmissibleCurve := @along

theorem oriented {g : ℝ → ℝ} (hc : ContinuousOn g (uIcc a b)) {v : ℝ} :
    OrientedRiemannIntegral g a b v ↔ v = ∫ t in a..b, g t := by
  unfold OrientedRiemannIntegral Chapter08.p492_l15
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h]
    rw [uIcc_of_le h.le] at hc
    have hi := Chapter08.continuous_hasRiemannIntegral h hc
    exact ⟨fun hv => Chapter08.exercise_8_2_2 hv hi, fun hv => hv.symm ▸ hi⟩
  · subst b
    simp
  · rw [if_neg h.not_gt, if_pos h]
    rw [uIcc_of_ge h.le] at hc
    have hi := Chapter08.continuous_hasRiemannIntegral h hc
    rw [intervalIntegral.integral_symm a b] at hi
    exact ⟨fun hv => neg_injective (Chapter08.exercise_8_2_2 hv hi), fun hv => hv.symm ▸ hi⟩

abbrev OrientedTaggedValueForContinuousIntegrands := @oriented

end Picard

theorem p893_l09 (hs : S.OrdConnected) (hx : x₀ ∈ S)
    (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (hφ : ContinuousOn φ S) (hD : ∀ t ∈ S, !₂[t, φ t] ∈ D) :
    PicardIntegralOn D f x₀ y₀ S φ ↔ EqOn φ (PicardOperator f x₀ y₀ φ) S := by
  have hc := Picard.along hf hφ hD
  constructor
  · intro h x hx'
    have he := (Picard.oriented (hc.mono (hs.uIcc_subset hx hx'))).mp (h.2.2.2 x hx')
    exact (sub_eq_iff_eq_add'.mp he)
  · intro h
    refine ⟨hx, hφ, hD, fun x hx' => ?_⟩
    apply (Picard.oriented (hc.mono (hs.uIcc_subset hx hx'))).mpr
    exact sub_eq_iff_eq_add'.mpr (h hx')

abbrev IntegralEquationAsAPicardFixedPoint := @p893_l09

private theorem integral_of_solution (hs : S.OrdConnected)
    (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D)
    (h : PicardSolutionOn D f x₀ y₀ S φ) : PicardIntegralOn D f x₀ y₀ S φ := by
  obtain ⟨hx, h₀, hD, hd⟩ := h
  have hφ : ContinuousOn φ S := fun t ht => (hd t ht).continuousWithinAt
  have hc := Picard.along hf hφ hD
  refine ⟨hx, hφ, hD, fun x hx' => ?_⟩
  have hu := hs.uIcc_subset hx hx'
  apply (Picard.oriented (hc.mono hu)).mpr
  rw [← h₀]
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (hφ.mono hu) ?_
    (hc.mono hu).intervalIntegrable).symm
  intro t ht
  exact (((hd t (hu (Ioo_subset_Icc_self ht))).mono hu).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt

theorem example_13_82 (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D) :
    PicardSolutionOn D f x₀ y₀ (Ioo a b) φ ↔ PicardIntegralOn D f x₀ y₀ (Ioo a b) φ := by
  refine ⟨integral_of_solution ordConnected_Ioo hf, fun h => ?_⟩
  have hx := h.1
  have hφ := h.2.1
  have hD := h.2.2.1
  have he := (p893_l09 ordConnected_Ioo hx hf hφ hD).mp h
  have hc := Picard.along hf hφ hD
  refine ⟨hx, (he hx).trans ODE.picard_apply₀, hD, fun x hx' => ?_⟩
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.mono (ordConnected_Ioo.uIcc_subset hx hx')).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx')
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx'))
  exact (hd.const_add y₀).hasDerivWithinAt.congr_of_mem (fun _ ht => he ht) hx'

abbrev DifferentialEquationAsAnIntegralEquation := @example_13_82

theorem p901_l17 (hf : ContinuousOn (fun z : Rn 2 => f (z 0) (z 1)) D) :
    PicardSolutionOn D f x₀ y₀ (Icc a b) φ ↔ PicardIntegralOn D f x₀ y₀ (Icc a b) φ := by
  refine ⟨integral_of_solution ordConnected_Icc hf, fun h => ?_⟩
  have hx := h.1
  have hφ := h.2.1
  have hD := h.2.2.1
  have he := (p893_l09 ordConnected_Icc hx hf hφ hD).mp h
  have hc := Picard.along hf hφ hD
  refine ⟨hx, (he hx).trans ODE.picard_apply₀, hD, fun x hx' => ?_⟩
  haveI : Fact (x ∈ Icc a b) := ⟨hx'⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
    (hc.mono (uIcc_subset_Icc hx hx')).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx')
  exact (hd.const_add y₀).congr_of_mem (fun _ ht => he ht) hx'

abbrev PicardEquivalenceIncludingBothEndpoints := @p901_l17

end Bruckner.ElementaryRealAnalysis.Chapter13
