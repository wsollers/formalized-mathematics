import Bruckner.ElementaryRealAnalysis.Chapter12.Gradient
import Bruckner.ElementaryRealAnalysis.Chapter11.ContinuityCounterexamples
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §12.4.4, one-dimensional directions, Note 279 and counterexamples.
In the absence of differentiability the vector of existing partials, not
Mathlib's default gradient value, is the candidate for steepest ascent. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter
open scoped Topology

theorem note_279 (v : Rn 1) : ‖v‖ = 1 ↔ v = Axis 0 ∨ v = -Axis 0 := by
  have coord (w : Rn 1) : v = w ↔ v 0 = w 0 := by
    refine ⟨fun e => by rw [e], fun e => ?_⟩
    ext i
    fin_cases i
    exact e
  rw [note_275, Fin.sum_univ_one, sq_eq_one_iff, coord, coord]
  simp [Axis, p713_l04, EuclideanSpace.single]

abbrev OnlyTwoUnitDirectionsOnTheLine := note_279

variable {f : Rn 1 → ℝ} {x u : Rn 1} {a : ℝ}

theorem p741_l23 :
    HasPartialAt f 0 x a ↔ HasDerivAt (fun t : ℝ => f !₂[t]) a (x 0) := by
  have h (t : ℝ) : x + t • Axis 0 = !₂[x 0 + t] := by
    ext i
    fin_cases i
    change ((x + t • Axis (0 : Fin 1)) : Rn 1) 0 = _
    rw [p713_l08, if_pos rfl] <;> rfl
  have hx : f x = f !₂[x 0] := by
    apply congrArg f
    ext i
    fin_cases i
    rfl
  rw [p713_l12, hasDerivAt_iff_tendsto_slope_zero]
  simp only [h, hx, div_eq_inv_mul, smul_eq_mul]

abbrev SolePartialIsTheOrdinaryDerivative := @p741_l23

theorem exercise_12_4_9 :
    HasDirectionalAt f u x a ↔
      (u = Axis 0 ∧ HasDerivAt (fun t : ℝ => f !₂[t]) a (x 0)) ∨
      (u = -Axis 0 ∧ HasDerivAt (fun t : ℝ => f !₂[t]) (-a) (x 0)) := by
  constructor
  · intro h
    rcases (note_279 u).mp h.1 with hu | hu
    · subst u
      exact Or.inl ⟨rfl, p741_l23.mp (p717_l19.mpr h)⟩
    · subst u
      refine Or.inr ⟨rfl, p741_l23.mp (p717_l19.mpr ?_)⟩
      simpa only [neg_neg] using p717_l24 h
  · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩)
    · exact p717_l19.mp (p741_l23.mpr hd)
    · simpa only [neg_neg] using p717_l24 (p717_l19.mp (p741_l23.mpr hd))

abbrev OrdinaryDerivativeAndItsNegativeOnTheLine := @exercise_12_4_9

theorem exercise_12_4_10 (hf : DifferentiableAt ℝ f x) (hg : gradient f x ≠ 0) :
    HasDirectionalAt f (NormedSpace.normalize (gradient f x)) x |Partial f 0 x| ∧
    IsGreatest {b : ℝ | ∃ w, HasDirectionalAt f w x b} |Partial f 0 x| ∧
    ((0 < Partial f 0 x ∧ NormedSpace.normalize (gradient f x) = Axis 0) ∨
     (Partial f 0 x < 0 ∧ NormedSpace.normalize (gradient f x) = -Axis 0)) := by
  have he : gradient f x = Partial f 0 x • Axis 0 := by
    ext i
    fin_cases i
    rw [p667_l09, p740_l44_coordinates hf]
    simp [Axis, p713_l04, EuclideanSpace.single]
  have hu : ‖Axis (0 : Fin 1)‖ = 1 := (note_279 _).mpr (Or.inl rfl)
  have hn : ‖gradient f x‖ = |Partial f 0 x| := by
    rw [he, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hm := p741_l14 hf hg
  rw [hn] at hm
  refine ⟨hm.1, hm.2, ?_⟩
  rcases lt_trichotomy 0 (Partial f 0 x) with h | h | h
  · left
    exact ⟨h, by rw [he, NormedSpace.normalize_smul_of_pos h,
      NormedSpace.normalize_eq_self_of_norm_eq_one hu]⟩
  · exact (hg (by rw [he, ← h, zero_smul])).elim
  · right
    exact ⟨h, by rw [he, NormedSpace.normalize_smul_of_neg h,
      NormedSpace.normalize_eq_self_of_norm_eq_one hu]⟩

abbrev GreatestIncreaseFollowsTheSignOfTheDerivative := @exercise_12_4_10

theorem exercise_12_4_11 :
    ‖(!₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] : Rn 2)‖ = 1 ∧
    ¬ ∃ a, HasDirectionalAt (fun z : Rn 2 => Real.sqrt |z 0 * z 1|)
      !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] 0 a := by
  let c := Real.sqrt 2 / 2
  have hc : 0 < c := by unfold c; positivity
  constructor
  · rw [note_275, Fin.sum_univ_two]
    change (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rintro ⟨a, _, hd⟩
    have hl : HasDerivAt (fun t : ℝ => Real.sqrt |(t * c) * (t * c)|) a 0 := by
      simp only [HasLineDerivAt, zero_add] at hd
      exact hd
    have he : (fun t : ℝ => Real.sqrt |(t * c) * (t * c)|) = (fun t => |t| * c) := by
      funext t
      rw [abs_of_nonneg (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs, abs_mul, abs_of_pos hc]
    rw [he] at hl
    apply not_differentiableAt_abs_zero
    simpa only [mul_div_cancel_right₀ _ hc.ne'] using hl.differentiableAt.div_const c

abbrev SquareRootProductHasNoDiagonalDerivative := exercise_12_4_11

theorem p739_l21 :
    (∀ i, HasPartialAt (fun z : Rn 2 => Real.sqrt |z 0 * z 1|) i 0 0) ∧
    ¬ DifferentiableAt ℝ (fun z : Rn 2 => Real.sqrt |z 0 * z 1|) 0 := by
  constructor
  · intro i
    apply p713_l12.mpr
    fin_cases i <;> simpa [p667_l09, Axis, p713_l04, EuclideanSpace.single] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
  · intro hf
    exact exercise_12_4_11.2 ⟨_, theorem_12_18 hf exercise_12_4_11.1⟩

abbrev VanishingPartialsDoNotRemoveTheDiagonalCusp := p739_l21

theorem p741_l19 :
    ∃ g : Rn 2 → ℝ, ContinuousAt g 0 ∧
      (∀ v : Rn 2, ‖v‖ = 1 → ∃ a, HasDirectionalAt g v 0 a) ∧
      HasPartialAt g 0 0 1 ∧ HasPartialAt g 1 0 1 ∧
      (!₂[Partial g 0 0, Partial g 1 0] : Rn 2) ≠ 0 ∧
      HasDirectionalAt g (NormedSpace.normalize (!₂[Partial g 0 0, Partial g 1 0] : Rn 2)) 0 0 ∧
      HasDirectionalAt g (Axis 0) 0 1 ∧
      ¬ IsGreatest {b : ℝ | ∃ w, HasDirectionalAt g w 0 b} 0 := by
  let g : Rn 2 → ℝ := fun z => if z 0 = z 1 then 0 else z 0 + z 1
  have h₀ : g 0 = 0 := by simp [g]
  have hd (v : Rn 2) (hv : ‖v‖ = 1) : HasDirectionalAt g v 0 (g v) := by
    refine exercise_12_2_6.mpr ⟨hv, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_)⟩
    intro t ht
    have ht₀ : t ≠ 0 := ht
    dsimp only
    rw [h₀, sub_zero, zero_add]
    by_cases he : v 0 = v 1
    · simp [g, p667_l09, he]
    · have hn : t * v 0 ≠ t * v 1 := fun h => he (mul_left_cancel₀ ht₀ h)
      simp only [g, p667_l09, if_neg hn, if_neg he, ← mul_add, mul_div_cancel_left₀ _ ht₀]
  have hp (i : Fin 2) : HasPartialAt g i 0 1 := by
    have hn : ‖Axis i‖ = 1 := by simp [Axis, p713_l04, EuclideanSpace.single]
    have he : g (Axis i) = 1 := by fin_cases i <;> simp [g, Axis, p713_l04, EuclideanSpace.single]
    have hi := hd (Axis i) hn
    rw [he] at hi
    exact p717_l19.mpr hi
  have hn : (!₂[1, 1] : Rn 2) ≠ 0 := fun h =>
    one_ne_zero (α := ℝ) (congrArg (fun z : Rn 2 => z 0) h)
  have hx := p717_l19.mp (hp 0)
  refine ⟨g, ?_, fun v hv => ⟨_, hd v hv⟩, hp 0, hp 1, ?_, ?_, hx, ?_⟩
  · have hc (i : Fin 2) : Continuous (fun z : Rn 2 => z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have ht : Tendsto (fun z : Rn 2 => |z 0 + z 1|) (𝓝 0) (𝓝 0) := by
      simpa using ((hc 0).add (hc 1)).abs.tendsto 0
    have hb (z : Rn 2) : |g z| ≤ |z 0 + z 1| := by
      unfold g
      split
      · simpa using abs_nonneg (z 0 + z 1)
      · exact le_rfl
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [h₀]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
      (fun z => (abs_le.mp (hb z)).1) (fun z => (abs_le.mp (hb z)).2)
  · rwa [p713_l18 (hp 0), p713_l18 (hp 1)]
  · rw [p713_l18 (hp 0), p713_l18 (hp 1)]
    have he : g (NormedSpace.normalize (!₂[1, 1] : Rn 2)) = 0 := if_pos rfl
    have h := hd _ (NormedSpace.norm_normalize hn)
    rwa [he] at h
  · intro hmax
    have hle : (1 : ℝ) ≤ 0 := hmax.2 ⟨_, hx⟩
    exact not_le.mpr zero_lt_one hle

abbrev NonzeroPartialsNeedNotPointToGreatestIncrease := p741_l19

theorem exercise_12_4_13 :
    let g := fun z : Rn 2 => z 0 ^ 2 * z 1 / (z 0 ^ 4 + z 1 ^ 2)
    g 0 = 0 ∧ ¬ ContinuousAt g 0 ∧ ¬ DifferentiableAt ℝ g 0 ∧
      ∀ v : Rn 2, ‖v‖ = 1 →
        HasDirectionalAt g v 0 (if v 1 = 0 then 0 else v 0 ^ 2 / v 1) := by
  intro g
  have h₀ : g 0 = 0 := by simp [g]
  have hc : ¬ ContinuousAt g 0 := by
    intro h
    have he : ParabolicRatio = fun z => 2 * g z := by
      funext z
      unfold ParabolicRatio exercise_11_7_12_map g
      rw [mul_assoc, mul_div_assoc]
    apply exercise_11_7_12_b.1
    rw [he]
    exact continuousAt_const.mul h
  refine ⟨h₀, hc, fun h => hc h.continuousAt, ?_⟩
  intro v hv
  refine exercise_12_2_6.mpr ⟨hv, ?_⟩
  simp only [h₀, sub_zero, zero_add]
  let a := v 0
  let b := v 1
  change Tendsto (fun t : ℝ => (t * a) ^ 2 * (t * b) / ((t * a) ^ 4 + (t * b) ^ 2) / t)
    (𝓝[≠] 0) (𝓝 (if b = 0 then 0 else a ^ 2 / b))
  by_cases hb : b = 0
  · simpa only [hb, if_pos rfl, if_true, mul_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))
  rw [if_neg hb]
  have hd : Continuous (fun t : ℝ => t ^ 2 * a ^ 4 + b ^ 2) :=
    ((continuous_id.pow 2).mul continuous_const).add continuous_const
  have hh : ContinuousWithinAt (fun t : ℝ => a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2)) {0}ᶜ 0 :=
    continuousWithinAt_const.div hd.continuousWithinAt (by simpa using pow_ne_zero 2 hb)
  have hl : Tendsto (fun t : ℝ => a ^ 2 * b / (t ^ 2 * a ^ 4 + b ^ 2))
      (𝓝[≠] 0) (𝓝 (a ^ 2 / b)) := by
    have he : a ^ 2 * b / (b ^ 2) = a ^ 2 / b := by
      rw [sq b, mul_div_mul_right _ _ hb]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, he] using hh.tendsto
  refine hl.congr' (eventually_nhdsWithin_of_forall ?_)
  intro t ht
  have ht₀ : t ≠ 0 := ht
  have hp : 0 < t ^ 2 * a ^ 4 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hb)
  have hq : 0 < (t * a) ^ 4 + (t * b) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero ht₀ hb))
  dsimp only
  rw [div_div]
  apply (div_eq_div_iff hp.ne' (mul_ne_zero hq.ne' ht₀)).mpr
  ring

abbrev DiscontinuousParabolicRatioHasAllDirectionalDerivatives := exercise_12_4_13

end Bruckner.ElementaryRealAnalysis.Chapter12
