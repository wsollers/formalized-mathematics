import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityOscillation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-! §12.2, PDF 720–723. The two variables of the rectangle are coordinate
increments, even in higher dimensions. The product of deleted neighborhoods
excludes both axes, but places no restriction on the aspect ratio. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

variable {n : ℕ} {f g : Rn n → ℝ} {x : Rn n} {i j : Fin n}

private theorem partialValue (h : ∃ a, HasPartialAt f i x a) :
    HasPartialAt f i x (Partial f i x) := by
  obtain ⟨a, ha⟩ := h
  rwa [p713_l18 ha]

private theorem stepDerivative {s : ℝ}
    (h : ∃ a, HasPartialAt f i (x + s • Axis i) a) :
    HasDerivAt (fun r : ℝ => f (x + r • Axis i)) (Partial f i (x + s • Axis i)) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [add_smul, ← add_assoc]
  exact hasLineDerivAt_iff_isLittleO_nhds_zero.mp (partialValue h)

private theorem incrementMVT (u v : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0)
    (hd : ∀ s ∈ uIcc 0 h, HasDerivAt u (v s) s) :
    ∃ s ∈ uIoo 0 h, u h - u 0 = v s * h := by
  rcases lt_or_gt_of_ne hh with hn | hp
  · rw [uIcc_of_ge hn.le] at hd
    rw [uIoo_of_ge hn.le]
    obtain ⟨s, hs, hv⟩ := exists_hasDerivAt_eq_slope u v hn
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
    have he := (eq_div_iff (sub_ne_zero.mpr hn.ne')).mp hv
    refine ⟨s, hs, ?_⟩
    calc
      u h - u 0 = -(u 0 - u h) := by ring
      _ = v s * h := by rw [← he]; ring
  · rw [uIcc_of_le hp.le] at hd
    rw [uIoo_of_le hp.le]
    obtain ⟨s, hs, hv⟩ := exists_hasDerivAt_eq_slope u v hp
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht))
    refine ⟨s, hs, ?_⟩
    simpa only [sub_zero] using ((eq_div_iff (sub_ne_zero.mpr hp.ne')).mp hv).symm

abbrev p721_l24 (f : Rn n → ℝ) (i j : Fin n) (x : Rn n) (h k : ℝ) : ℝ :=
  (f (x + h • Axis i + k • Axis j) - f (x + h • Axis i)) - (f (x + k • Axis j) - f x)

abbrev MixedRectangleIncrement := @p721_l24

theorem p721_l05 (f : Rn n → ℝ) (i j : Fin n) (x : Rn n) (h k : ℝ) :
    ((f (x + h • Axis i + k • Axis j) - f (x + k • Axis j)) / h -
      (f (x + h • Axis i) - f x) / h) / k = MixedRectangleIncrement f i j x h k / (h * k) ∧
    ((f (x + h • Axis i + k • Axis j) - f (x + h • Axis i)) / k -
      (f (x + k • Axis j) - f x) / k) / h = MixedRectangleIncrement f i j x h k / (h * k) := by
  simp only [MixedRectangleIncrement, p721_l24, div_eq_mul_inv, mul_inv_rev]
  constructor <;> ring

abbrev BothOrdersGiveTheSameRectangleQuotient := @p721_l05

/-- Apply also with `i,j` and `h,k` exchanged for (9). -/
theorem p721_l22 {b : ℝ} (hd : HasSecondPartialAt f i j x b) :
    (∀ᶠ k : ℝ in 𝓝[≠] 0,
      Tendsto (fun h : ℝ => MixedRectangleIncrement f i j x h k / (h * k)) (𝓝[≠] 0)
        (𝓝 ((Partial f i (x + k • Axis j) - Partial f i x) / k))) ∧
    Tendsto (fun k : ℝ => (Partial f i (x + k • Axis j) - Partial f i x) / k)
      (𝓝[≠] 0) (𝓝 b) := by
  refine ⟨?_, p713_l12.mp hd.2⟩
  have hline : Tendsto (fun k : ℝ => x + k • Axis j) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun k : ℝ => x + k • Axis j) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  filter_upwards [hline.eventually hd.1] with k hk
  have ht := p713_l12.mp (partialValue hk)
  have hb := p713_l12.mp (partialValue hd.1.self_of_nhds)
  refine ((ht.sub hb).div_const k).congr ?_
  intro h
  rw [add_right_comm x (k • Axis j) (h • Axis i)]
  exact (p721_l05 f i j x h k).1

abbrev IteratedRectangleLimitGivesTheOrderedPartial := @p721_l22

theorem p721_l27 {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0)
    (hi : ∀ s ∈ uIcc 0 h, ∀ t ∈ uIcc 0 k, ∃ a, HasPartialAt f i (x + s • Axis i + t • Axis j) a)
    (hij : ∀ s ∈ uIcc 0 h, ∀ t ∈ uIcc 0 k,
      ∃ a, HasPartialAt (Partial f i) j (x + s • Axis i + t • Axis j) a) :
    ∃ s ∈ uIoo 0 h, ∃ t ∈ uIoo 0 k,
      MixedRectangleIncrement f i j x h k =
        (Partial f i (x + s • Axis i + k • Axis j) - Partial f i (x + s • Axis i)) * h ∧
      MixedRectangleIncrement f i j x h k =
        Partial (Partial f i) j (x + s • Axis i + t • Axis j) * h * k := by
  let u := fun r : ℝ => f (x + k • Axis j + r • Axis i) - f (x + r • Axis i)
  let v := fun r : ℝ => Partial f i (x + k • Axis j + r • Axis i) - Partial f i (x + r • Axis i)
  have hd : ∀ r ∈ uIcc 0 h, HasDerivAt u (v r) r := by
    intro r hr
    have ht : ∃ a, HasPartialAt f i (x + k • Axis j + r • Axis i) a := by
      rw [add_right_comm]
      exact hi r hr k right_mem_uIcc
    have hb : ∃ a, HasPartialAt f i (x + r • Axis i) a := by
      simpa only [zero_smul, add_zero] using hi r hr 0 left_mem_uIcc
    exact (stepDerivative ht).sub (stepDerivative hb)
  obtain ⟨s, hs, he⟩ := incrementMVT u v hh hd
  obtain ⟨t, ht, he'⟩ := incrementMVT
    (fun r : ℝ => Partial f i (x + s • Axis i + r • Axis j))
    (fun r : ℝ => Partial (Partial f i) j (x + s • Axis i + r • Axis j)) hk
    (fun r hr => stepDerivative (hij s (uIoo_subset_uIcc_self hs) r hr))
  simp only [u, v, zero_smul, add_zero] at he
  rw [add_right_comm x (k • Axis j) (h • Axis i), add_right_comm x (k • Axis j) (s • Axis i)] at he
  simp only [zero_smul, add_zero] at he'
  refine ⟨s, hs, t, ht, he, ?_⟩
  exact he.trans (by rw [he']; ring)

abbrev TwoMeanValueStepsInsideTheRectangle := @p721_l27

theorem p721_l33 (f : Rn n → ℝ) (i j : Fin n) (x : Rn n) (h k : ℝ) :
    MixedRectangleIncrement f i j x h k = MixedRectangleIncrement f j i x k h := by
  simp only [MixedRectangleIncrement, p721_l24]
  rw [add_right_comm x (h • Axis i) (k • Axis j)]
  ring

abbrev SwappingAxesPreservesTheFourCornerIncrement := @p721_l33

theorem p721_l35 {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0)
    (hj : ∀ s ∈ uIcc 0 h, ∀ t ∈ uIcc 0 k, ∃ a, HasPartialAt f j (x + s • Axis i + t • Axis j) a)
    (hji : ∀ s ∈ uIcc 0 h, ∀ t ∈ uIcc 0 k,
      ∃ a, HasPartialAt (Partial f j) i (x + s • Axis i + t • Axis j) a) :
    ∃ s ∈ uIoo 0 h, ∃ t ∈ uIoo 0 k, MixedRectangleIncrement f i j x h k =
      Partial (Partial f j) i (x + s • Axis i + t • Axis j) * k * h := by
  obtain ⟨t, ht, s, hs, _, he⟩ := p721_l27 (f := f) (x := x) (i := j) (j := i) hk hh
    (fun t ht s hs => by rw [add_right_comm]; exact hj s hs t ht)
    (fun t ht s hs => by rw [add_right_comm]; exact hji s hs t ht)
  refine ⟨s, hs, t, ht, ?_⟩
  rw [p721_l33, he, add_right_comm x (t • Axis j) (s • Axis i)]

abbrev ReverseOrderMeanValuePointInTheSameRectangle := @p721_l35

private theorem planeTendsto (x : Rn n) (i j : Fin n) :
    Tendsto (fun p : ℝ × ℝ => x + p.1 • Axis i + p.2 • Axis j) (𝓝 (0, 0)) (𝓝 x) := by
  have hc : Continuous (fun p : ℝ × ℝ => x + p.1 • Axis i + p.2 • Axis j) := by fun_prop
  simpa using hc.tendsto (0, 0)

private theorem smallRectangles {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), P p) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ s ∈ uIcc 0 p.1, ∀ t ∈ uIcc 0 p.2, P (s, t) := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hP
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
  intro p hp s hs t ht
  apply he
  simp only [Prod.dist_eq, Real.dist_eq] at hp ⊢
  exact (max_le_max (abs_sub_left_of_mem_uIcc hs) (abs_sub_left_of_mem_uIcc ht)).trans_lt hp

/-- Only the restriction of the mixed partial to this coordinate plane
needs a limit at the center. No pure second derivatives enter. -/
theorem p721_l38 (hi : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f i z a)
    (hij : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f i) j z a)
    (hc : Tendsto (fun p : ℝ × ℝ => Partial (Partial f i) j (x + p.1 • Axis i + p.2 • Axis j))
      (𝓝 (0, 0)) (𝓝 (Partial (Partial f i) j x))) :
    Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j x p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (Partial (Partial f i) j x)) := by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro S hS
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      Partial (Partial f i) j (x + p.1 • Axis i + p.2 • Axis j) ∈ S := hc hS
  have hr := smallRectangles (((planeTendsto x i j).eventually (hi.and hij)).and hv)
  have hle : (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) ≤ 𝓝 (0, 0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hn : ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hr.filter_mono hle, hn.prod_inl (𝓝[≠] (0 : ℝ)),
    hn.prod_inr (𝓝[≠] (0 : ℝ))] with p hp ph pk
  obtain ⟨s, hs, t, ht, _, he⟩ := p721_l27 (f := f) (x := x) (i := i) (j := j) ph pk
    (fun r hr q hq => (hp r hr q hq).1.1) (fun r hr q hq => (hp r hr q hq).1.2)
  rw [he, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero ph pk)]
  exact (hp s (uIoo_subset_uIcc_self hs) t (uIoo_subset_uIcc_self ht)).2

abbrev RectangularMeanValuesConvergeToTheMixedPartial := @p721_l38

private theorem bothRectangleLimits
    (hi : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f i z a)
    (hj : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f j z a)
    (hij : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f i) j z a)
    (hji : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f j) i z a)
    (cij : Tendsto (fun p : ℝ × ℝ => Partial (Partial f i) j (x + p.1 • Axis i + p.2 • Axis j))
      (𝓝 (0, 0)) (𝓝 (Partial (Partial f i) j x)))
    (cji : Tendsto (fun p : ℝ × ℝ => Partial (Partial f j) i (x + p.1 • Axis j + p.2 • Axis i))
      (𝓝 (0, 0)) (𝓝 (Partial (Partial f j) i x))) :
    Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j x p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (Partial (Partial f i) j x)) ∧
    Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j x p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (Partial (Partial f j) i x)) := by
  refine ⟨p721_l38 hi hij cij, ?_⟩
  have hs : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) := tendsto_prod_swap
  refine ((p721_l38 hj hji cji).comp hs).congr ?_
  intro p
  change MixedRectangleIncrement f j i x p.2 p.1 / (p.2 * p.1) = _
  rw [p721_l33, mul_comm p.2 p.1]

theorem p722_l06
    (hi : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f i z a)
    (hj : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f j z a)
    (hij : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f i) j z a)
    (hji : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f j) i z a)
    (cij : ContinuousAt (Partial (Partial f i) j) x)
    (cji : ContinuousAt (Partial (Partial f j) i) x) :
    Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j x p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (Partial (Partial f i) j x)) ∧
    Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j x p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (Partial (Partial f j) i x)) :=
  bothRectangleLimits hi hj hij hji (cij.tendsto.comp (planeTendsto x i j))
    (cji.tendsto.comp (planeTendsto x j i))

abbrev TheJointRectangleLimitHasBothMixedValues := @p722_l06

theorem p723_l05 (x : Rn n) (i j l : Fin n) (hl : l ≠ i) (hl' : l ≠ j) (h k : ℝ) :
    (x + h • Axis i + k • Axis j) l = x l := by
  simp only [p713_l08, if_neg hl, if_neg hl']

abbrev CoordinateRectanglesFixAllOtherVariables := @p723_l05

theorem theorem_12_7
    (hi : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f i z a)
    (hj : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f j z a)
    (hij : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f i) j z a)
    (hji : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f j) i z a)
    (cij : ContinuousAt (Partial (Partial f i) j) x)
    (cji : ContinuousAt (Partial (Partial f j) i) x) :
    Partial (Partial f i) j x = Partial (Partial f j) i x := by
  obtain ⟨h₁, h₂⟩ := p722_l06 hi hj hij hji cij cji
  exact tendsto_nhds_unique h₁ h₂

abbrev EqualityOfMixedPartialsInEuclideanSpace := @theorem_12_7

theorem theorem_12_5 {f : Rn 2 → ℝ} {x : Rn 2}
    (h₁ : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f 0 z a)
    (h₂ : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt f 1 z a)
    (h₁₂ : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f 0) 1 z a)
    (h₂₁ : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (Partial f 1) 0 z a)
    (c₁₂ : ContinuousAt (Partial (Partial f 0) 1) x)
    (c₂₁ : ContinuousAt (Partial (Partial f 1) 0) x) :
    Partial (Partial f 0) 1 x = Partial (Partial f 1) 0 x :=
  theorem_12_7 h₁ h₂ h₁₂ h₂₁ c₁₂ c₂₁

abbrev EqualityOfPlanarMixedPartials := @theorem_12_5

/-- Equality does not force continuity: lift a one-variable derivative
discontinuous at zero to the two mixed partials of the same function. -/
theorem p722_l13 :
    ∃ F : Rn 2 → ℝ,
      (∀ z, ∃ d, HasSecondPartialAt F 0 1 z d ∧ HasSecondPartialAt F 1 0 z d) ∧
      Partial (Partial F 0) 1 0 = Partial (Partial F 1) 0 0 ∧
      ¬ ContinuousAt (Partial (Partial F 0) 1) 0 ∧
      ¬ ContinuousAt (Partial (Partial F 1) 0) 0 := by
  obtain ⟨u, hu, hn⟩ := Chapter07.exercise_7_2_21
  let F := fun z : Rn 2 => u (z 0) * z 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hline (z : Rn 2) : HasDerivAt (fun t : ℝ => u (z 0 + t)) (deriv u (z 0)) 0 := by
    apply HasDerivAt.comp_const_add (f := u) (z 0) 0
    simpa only [add_zero] using (hu (z 0)).hasDerivAt
  have h₁ (z : Rn 2) : HasPartialAt F 0 z (deriv u (z 0) * z 1) := by
    simpa only [HasPartialAt, p713_l10, HasLineDerivAt, F, p713_l08,
      if_true, if_pos (rfl : (0 : Fin 2) = 0), if_neg hne] using
      (hline z).mul_const (z 1)
  have hy (v : ℝ → ℝ) (z : Rn 2) :
      HasPartialAt (fun w : Rn 2 => v (w 0) * w 1) 1 z (v (z 0)) := by
    simpa only [HasPartialAt, p713_l10, HasLineDerivAt, p713_l08,
      if_true, if_pos (rfl : (1 : Fin 2) = 1), if_neg hne.symm, mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).const_add (z 1)).const_mul (v (z 0))
  have e₁ : Partial F 0 = fun z => deriv u (z 0) * z 1 := funext fun z => p713_l18 (h₁ z)
  have e₂ : Partial F 1 = fun z => u (z 0) := funext fun z => p713_l18 (hy u z)
  have h₁₂ (z : Rn 2) : HasPartialAt (Partial F 0) 1 z (deriv u (z 0)) := by
    rw [e₁]
    exact hy (deriv u) z
  have h₂₁ (z : Rn 2) : HasPartialAt (Partial F 1) 0 z (deriv u (z 0)) := by
    rw [e₂]
    simpa only [HasPartialAt, p713_l10, HasLineDerivAt, p713_l08,
      if_true, if_pos (rfl : (0 : Fin 2) = 0)] using hline z
  have hbad : ¬ ContinuousAt (fun z : Rn 2 => deriv u (z 0)) 0 := by
    intro hc
    have hl : Tendsto (fun t : ℝ => (0 : Rn 2) + t • Axis 0) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => (0 : Rn 2) + t • Axis 0) := by fun_prop
      simpa using h.tendsto 0
    have hl' := hc.tendsto.comp hl
    simp only [Function.comp_def, p713_l08, if_true, if_pos (rfl : (0 : Fin 2) = 0), PiLp.zero_apply] at hl'
    apply hn
    simpa only [ContinuousAt, zero_add] using hl'
  refine ⟨F, fun z => ⟨deriv u (z 0), ⟨Eventually.of_forall fun y => ⟨_, h₁ y⟩, h₁₂ z⟩,
    ⟨Eventually.of_forall fun y => ⟨_, hy u y⟩, h₂₁ z⟩⟩, ?_⟩
  have e₁₂ : Partial (Partial F 0) 1 = fun z => deriv u (z 0) := funext fun z => p713_l18 (h₁₂ z)
  have e₂₁ : Partial (Partial F 1) 0 = fun z => deriv u (z 0) := funext fun z => p713_l18 (h₂₁ z)
  rw [e₁₂, e₂₁]
  exact ⟨rfl, hbad, hbad⟩

abbrev ContinuityIsNotNecessaryForEqualMixedPartials := p722_l13

/-- Center continuity of the next partial gives a *bound* nearby. A mean
value step in `j` and continuity along `i` then give plane continuity at
each nearby point, without assuming continuity there of the next partial. -/
private theorem planeRegularNear
    (hi : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt g i z a)
    (hj : ∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt g j z a)
    (hc : ContinuousAt (Partial g j) x) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun p : ℝ × ℝ => g (y + p.1 • Axis i + p.2 • Axis j))
      (𝓝 (0, 0)) (𝓝 (g y)) := by
  let B := |Partial g j x| + 1
  have hb : ∀ᶠ z in 𝓝 x, |Partial g j z| ≤ B :=
    (hc.tendsto.abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  filter_upwards [hi, (hj.and hb).eventually_nhds] with y hy hnear
  have hd : HasDerivAt (fun r : ℝ => g (y + r • Axis i)) (Partial g i y) 0 := partialValue hy
  have hs : Tendsto (fun p : ℝ × ℝ => g (y + p.1 • Axis i)) (𝓝 (0, 0)) (𝓝 (g y)) := by
    have hf : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto _
    simpa only [Function.comp_def, zero_smul, add_zero] using hd.continuousAt.tendsto.comp hf
  have hk : Tendsto (fun p : ℝ × ℝ => B * |p.2|) (𝓝 (0, 0)) (𝓝 0) := by
    have hc' : Continuous (fun p : ℝ × ℝ => B * |p.2|) := by fun_prop
    simpa using hc'.tendsto (0, 0)
  rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
  have hbound : Tendsto (fun p : ℝ × ℝ => B * |p.2| + dist (g (y + p.1 • Axis i)) (g y))
      (𝓝 (0, 0)) (𝓝 0) := by simpa only [zero_add] using hk.add hs
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [smallRectangles ((planeTendsto y i j).eventually hnear)] with p hp
  refine (dist_triangle _ (g (y + p.1 • Axis i)) _).trans (add_le_add ?_ le_rfl)
  by_cases h : p.2 = 0
  · simp [h]
  obtain ⟨t, ht, he⟩ := incrementMVT
    (fun r : ℝ => g (y + p.1 • Axis i + r • Axis j))
    (fun r : ℝ => Partial g j (y + p.1 • Axis i + r • Axis j)) h
    (fun r hr => stepDerivative (hp p.1 right_mem_uIcc r hr).1)
  simp only [zero_smul, add_zero] at he
  rw [Real.dist_eq, he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hp p.1 right_mem_uIcc t (uIoo_subset_uIcc_self ht)).2
    (abs_nonneg _)

private theorem foldPartialCongr (l : List (Fin n)) (he : f =ᶠ[𝓝 x] g) :
    l.foldl Partial f =ᶠ[𝓝 x] l.foldl Partial g := by
  induction l generalizing f g with
  | nil => exact he
  | cons i l ih =>
    apply ih (f := Partial f i) (g := Partial g i)
    exact he.eventuallyEq_nhds.mono fun _ h => h.lineDeriv_eq (𝕜 := ℝ) (v := Axis i)

/-- Words are read in time order. Each nonempty word of length at most
`w.length` denotes a partial that exists near `x` and is continuous at `x`. -/
theorem p722_l31 {w v : List (Fin n)} (hp : w.Perm v)
    (h : ∀ l : List (Fin n), l.length < w.length → ∀ i : Fin n,
      (∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (l.foldl Partial f) i z a) ∧
      ContinuousAt (Partial (l.foldl Partial f) i) x) :
    w.foldl Partial f x = v.foldl Partial f x := by
  induction hp generalizing f with
  | nil => rfl
  | cons i _ ih =>
    exact ih (f := Partial f i) (fun l hl j => h (i :: l) (Nat.succ_lt_succ hl) j)
  | swap j i l =>
    have hi := (h [] (by simp) i).1
    have hj := (h [] (by simp) j).1
    have hij := h [i] (by simp <;> omega) j
    have hji := h [j] (by simp <;> omega) i
    cases l with
    | nil => exact theorem_12_7 hi hj hij.1 hji.1 hij.2 hji.2
    | cons k l =>
      have h₃ := h [i, j] (by simp <;> omega)
      have h₃' := h [j, i] (by simp <;> omega)
      have cij := planeRegularNear (h₃ i).1 (h₃ j).1 (h₃ j).2
      have cji := planeRegularNear (h₃' j).1 (h₃' i).1 (h₃' i).2
      have he : Partial (Partial f i) j =ᶠ[𝓝 x] Partial (Partial f j) i := by
        filter_upwards [hi.eventually_nhds, hj.eventually_nhds, hij.1.eventually_nhds,
          hji.1.eventually_nhds, cij, cji] with y h₁ h₂ h₁₂ h₂₁ c₁₂ c₂₁
        obtain ⟨hl, hr⟩ := bothRectangleLimits h₁ h₂ h₁₂ h₂₁ c₁₂ c₂₁
        exact tendsto_nhds_unique hl hr
      exact (foldPartialCongr (k :: l) he).eq_of_nhds
  | trans p _ ih₁ ih₂ =>
    exact (ih₁ h).trans (ih₂ (fun l hl i => h l (by rw [p.length_eq]; exact hl) i))

abbrev HigherPartialsAreInvariantUnderPermutingTheIndices := @p722_l31

theorem p722_l33 {f : Rn 2 → ℝ} {x : Rn 2}
    (h : ∀ l : List (Fin 2), l.length < 3 → ∀ i : Fin 2,
      (∀ᶠ z in 𝓝 x, ∃ a, HasPartialAt (l.foldl Partial f) i z a) ∧
      ContinuousAt (Partial (l.foldl Partial f) i) x) :
    Partial (Partial (Partial f 1) 1) 0 x = Partial (Partial (Partial f 1) 0) 1 x ∧
    Partial (Partial (Partial f 1) 0) 1 x = Partial (Partial (Partial f 0) 1) 1 x := by
  exact ⟨p722_l31 (f := f) (x := x) (List.Perm.cons 1 (List.Perm.swap 0 1 [])) h,
    p722_l31 (f := f) (x := x) (List.Perm.swap 0 1 [1]) h⟩

abbrev ThreeOrdersOfTwoVerticalAndOneHorizontalPartialAgree := @p722_l33

/-- Count ordered differentiation instructions, not distinct values.
Exactly the diagonal triples are pure rather than mixed. -/
theorem exercise_12_2_8 :
    Fintype.card {p : Fin 2 × Fin 2 × Fin 2 // ¬ (p.1 = p.2.1 ∧ p.1 = p.2.2)} = 6 ∧
    ∀ m : ℕ, Fintype.card {p : Fin m × Fin m × Fin m // ¬ (p.1 = p.2.1 ∧ p.1 = p.2.2)} =
      m ^ 3 - m := by
  suffices h : ∀ m : ℕ, Fintype.card
      {p : Fin m × Fin m × Fin m // ¬ (p.1 = p.2.1 ∧ p.1 = p.2.2)} = m ^ 3 - m from
    ⟨h 2, h⟩
  intro m
  let e : {p : Fin m × Fin m × Fin m // p.1 = p.2.1 ∧ p.1 = p.2.2} ≃ Fin m :=
    { toFun := fun p => p.val.1
      invFun := fun i => ⟨(i, i, i), rfl, rfl⟩
      left_inv := by
        rintro ⟨⟨i, j, k⟩, hij, hik⟩
        change i = j at hij
        change i = k at hik
        subst j
        subst k
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl (fun p : Fin m × Fin m × Fin m => p.1 = p.2.1 ∧ p.1 = p.2.2),
    Fintype.card_congr e]
  simp [pow_succ, mul_assoc]

abbrev NumberOfMixedThirdPartialIndices := exercise_12_2_8

end Bruckner.ElementaryRealAnalysis.Chapter12
