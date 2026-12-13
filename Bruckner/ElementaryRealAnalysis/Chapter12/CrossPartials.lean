import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.CrossPartialsCriteria
import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp

/-! §12.2.3, Examples 12.4 and 12.6. The first example separates the
two orders of differentiation; the second separates equality of the
mixed partials from their continuity. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

theorem p719_l05 :
    Fintype.card (Fin 2 × Fin 2) = 4 ∧
    (∀ i j : Fin 2, i ≠ j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  refine ⟨p714_l04 2, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

abbrev FourPlanarSecondPartialsAndTwoMixedOrders := p719_l05

theorem p719_l15 {f : Rn 2 → ℝ} {z : Rn 2} {a b : ℝ}
    (h₁₂ : HasSecondPartialAt f 0 1 z a) (h₂₁ : HasSecondPartialAt f 1 0 z b) :
    HasPartialAt (Partial f 0) 1 z a ∧ HasPartialAt (Partial f 1) 0 z b ∧
    (Partial (Partial f 0) 1 z = Partial (Partial f 1) 0 z ↔ a = b) :=
  ⟨h₁₂.2, h₂₁.2, by rw [p714_l54 h₁₂, p714_l54 h₂₁]⟩

abbrev CrossPartialNotationAndEquationFive := @p719_l15

namespace CrossProof

variable {U : ℝ → ℝ → ℝ} {z : Rn 2} {a : ℝ}

theorem horizontal (h : HasDerivAt (fun s => U s (z 1)) a (z 0)) :
    HasPartialAt (fun w => U (w 0) (w 1)) 0 z a := by
  change HasDerivAt (fun s : ℝ => U (((z + s • Axis (0 : Fin 2)) : Rn 2) 0) (((z + s • Axis (0 : Fin 2)) : Rn 2) 1)) a 0
  simp only [p713_l08, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  apply HasDerivAt.comp_const_add (f := fun s => U s (z 1)) (z 0) 0
  simpa only [add_zero] using h

theorem vertical (h : HasDerivAt (fun t => U (z 0) t) a (z 1)) :
    HasPartialAt (fun w => U (w 0) (w 1)) 1 z a := by
  change HasDerivAt (fun t : ℝ => U (((z + t • Axis (1 : Fin 2)) : Rn 2) 0) (((z + t • Axis (1 : Fin 2)) : Rn 2) 1)) a 0
  simp only [p713_l08, if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1)]
  apply HasDerivAt.comp_const_add (f := fun t => U (z 0) t) (z 1) 0
  simpa only [add_zero] using h

theorem xAxis (h : ℝ) : (0 : Rn 2) + h • Axis 0 = !₂[h, 0] := by
  ext i
  rw [p713_l08]
  fin_cases i <;> simp

theorem yAxis (k : ℝ) : (0 : Rn 2) + k • Axis 1 = !₂[0, k] := by
  ext i
  rw [p713_l08]
  fin_cases i <;> simp

def rational (x y : ℝ) := x * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)

private theorem ratioDerivative (x y : ℝ) :
    ∃ a, HasDerivAt (fun s => rational s y) a x ∧ (x = 0 → a = -y) := by
  by_cases hy : y = 0
  · subst y
    refine ⟨0, ?_, by simp⟩
    simpa [rational] using hasDerivAt_const x (0 : ℝ)
  have hn : x ^ 2 + y ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)).ne'
  have h := (Chapter07.example_7_2 x).2
  refine ⟨_, (((hasDerivAt_id' x).mul_const y).fun_mul (h.sub_const (y ^ 2))).fun_div
    (h.add_const (y ^ 2)) hn, ?_⟩
  rintro rfl
  simp only [one_mul, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_sub, zero_add, add_zero,
    sub_zero, mul_zero]
  field_simp <;> ring

theorem ratioFirst (z : Rn 2) :
    (∃ a, HasPartialAt (fun w => rational (w 0) (w 1)) 0 z a ∧ (z 0 = 0 → a = -z 1)) ∧
    (∃ b, HasPartialAt (fun w => rational (w 0) (w 1)) 1 z b ∧ (z 1 = 0 → b = z 0)) := by
  obtain ⟨a, ha, ea⟩ := ratioDerivative (z 0) (z 1)
  obtain ⟨b, hb, eb⟩ := ratioDerivative (z 1) (z 0)
  refine ⟨⟨a, horizontal (U := rational) (z := z) ha, ea⟩, -b, vertical (U := rational) (z := z) ?_,
    fun h => by rw [eb h, neg_neg]⟩
  have he : (fun t => rational (z 0) t) = (fun t => -rational t (z 0)) := by
    funext t
    unfold rational
    rw [add_comm (z 0 ^ 2), ← neg_div]
    congr 1
    ring
  rw [he]
  exact hb.fun_neg

end CrossProof

def example_12_4_function (z : Rn 2) : ℝ := CrossProof.rational (z 0) (z 1)

abbrev RationalCrossPartialExample := example_12_4_function

theorem p719_l52 :
    (∀ y : ℝ, HasPartialAt RationalCrossPartialExample 0 !₂[0, y] (-y)) ∧
    (∀ x : ℝ, HasPartialAt RationalCrossPartialExample 1 !₂[x, 0] x) := by
  constructor
  · intro y
    obtain ⟨a, ha, he⟩ := (CrossProof.ratioFirst !₂[0, y]).1
    rw [he rfl] at ha
    exact ha
  · intro x
    obtain ⟨b, hb, he⟩ := (CrossProof.ratioFirst !₂[x, 0]).2
    rw [he rfl] at hb
    exact hb

abbrev RationalExampleFirstPartialsAlongTheAxes := p719_l52

theorem example_12_4 :
    RationalCrossPartialExample 0 = 0 ∧
    HasPartialAt RationalCrossPartialExample 0 0 0 ∧
    HasPartialAt RationalCrossPartialExample 1 0 0 ∧
    HasSecondPartialAt RationalCrossPartialExample 0 1 0 (-1) ∧
    HasSecondPartialAt RationalCrossPartialExample 1 0 0 1 ∧
    Partial (Partial RationalCrossPartialExample 0) 1 0 ≠
      Partial (Partial RationalCrossPartialExample 1) 0 0 := by
  have h₁₂ : HasSecondPartialAt RationalCrossPartialExample 0 1 0 (-1) := by
    refine ⟨Eventually.of_forall fun w =>
      (CrossProof.ratioFirst w).1.imp fun _ h => h.1, ?_⟩
    change HasDerivAt (fun t : ℝ => Partial RationalCrossPartialExample 0
      ((0 : Rn 2) + t • Axis 1)) (-1) 0
    simp only [CrossProof.yAxis, fun t => p713_l18 (p719_l52.1 t)]
    exact (hasDerivAt_id' (0 : ℝ)).fun_neg
  have h₂₁ : HasSecondPartialAt RationalCrossPartialExample 1 0 0 1 := by
    refine ⟨Eventually.of_forall fun w =>
      (CrossProof.ratioFirst w).2.imp fun _ h => h.1, ?_⟩
    change HasDerivAt (fun t : ℝ => Partial RationalCrossPartialExample 1
      ((0 : Rn 2) + t • Axis 0)) 1 0
    simp only [CrossProof.xAxis, fun t => p713_l18 (p719_l52.2 t)]
    exact hasDerivAt_id' (0 : ℝ)
  have hz : (!₂[0, 0] : Rn 2) = 0 := by simpa using (CrossProof.xAxis 0).symm
  refine ⟨by simp [RationalCrossPartialExample, example_12_4_function, CrossProof.rational],
    by simpa only [hz, neg_zero] using p719_l52.1 0,
    by simpa only [hz] using p719_l52.2 0, h₁₂, h₂₁, ?_⟩
  rw [p714_l54 h₁₂, p714_l54 h₂₁]
  norm_num

abbrev ExistingMixedPartialsCanDifferAtTheOrigin := example_12_4

namespace CrossProof

def quotient (f : Rn 2 → ℝ) (h k : ℝ) : ℝ :=
  MixedRectangleIncrement f 0 1 0 h k / (h * k)

abbrev rationalQuotient := quotient RationalCrossPartialExample

end CrossProof

theorem p720_l23 (f : Rn 2 → ℝ) (h k : ℝ) :
    ((f !₂[h, k] - f !₂[0, k]) / h - (f !₂[h, 0] - f 0) / h) / k =
      CrossProof.quotient f h k ∧
    ((f !₂[h, k] - f !₂[h, 0]) / k - (f !₂[0, k] - f 0) / k) / h =
      CrossProof.quotient f h k := by
  have hp : (!₂[h, 0] : Rn 2) + k • Axis 1 = !₂[h, k] := by
    ext i
    rw [p713_l08]
    fin_cases i <;> simp
  simpa only [CrossProof.xAxis, CrossProof.yAxis, hp, CrossProof.quotient] using
    p721_l05 f 0 1 0 h k

abbrev EqualOriginDifferenceQuotientsSixAndSeven := p720_l23

open CrossProof in
theorem p720_l43 :
    (∀ᶠ k : ℝ in 𝓝[≠] 0, Tendsto (fun h => rationalQuotient h k)
      (𝓝[≠] 0) (𝓝 ((Partial RationalCrossPartialExample 0 (0 + k • Axis 1) -
        Partial RationalCrossPartialExample 0 0) / k))) ∧
    Tendsto (fun k : ℝ => (Partial RationalCrossPartialExample 0 (0 + k • Axis 1) -
      Partial RationalCrossPartialExample 0 0) / k) (𝓝[≠] 0) (𝓝 (-1)) ∧
    (∀ᶠ h : ℝ in 𝓝[≠] 0, Tendsto (rationalQuotient h)
      (𝓝[≠] 0) (𝓝 ((Partial RationalCrossPartialExample 1 (0 + h • Axis 0) -
        Partial RationalCrossPartialExample 1 0) / h))) ∧
    Tendsto (fun h : ℝ => (Partial RationalCrossPartialExample 1 (0 + h • Axis 0) -
      Partial RationalCrossPartialExample 1 0) / h) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨_, _, _, h₁₂, h₂₁, _⟩ := example_12_4
  obtain ⟨hu, hminus⟩ := p721_l22 h₁₂
  obtain ⟨hv, hplus⟩ := p721_l22 h₂₁
  refine ⟨hu, hminus, ?_, hplus⟩
  filter_upwards [hv] with h hh
  refine hh.congr fun k => ?_
  rw [p721_l33, mul_comm k h] <;> rfl

abbrev OppositeOrdersOfIterationGiveMinusOneAndOne := p720_l43

private theorem incompatibleIteratedLimits {F : Filter ℝ} [F.NeBot]
    (q : ℝ → ℝ → ℝ) (u v : ℝ → ℝ)
    (hrows : (∀ᶠ k in F, Tendsto (fun h => q h k) F (𝓝 (u k))) ∧
      Tendsto u F (𝓝 (-1)) ∧ (∀ᶠ h in F, Tendsto (q h) F (𝓝 (v h))) ∧
      Tendsto v F (𝓝 1)) :
    ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => q p.1 p.2) (F ×ˢ F) (𝓝 L) := by
  rintro ⟨L, h⟩
  have hswap : Tendsto (fun p : ℝ × ℝ => q p.2 p.1) (F ×ˢ F) (𝓝 L) :=
    h.comp (tendsto_prod_swap (f := F) (g := F))
  have hu := CrossProof.iterated (q := fun k h => q h k) (u := u) hswap hrows.1
  have hv := CrossProof.iterated (q := q) (u := v) h hrows.2.2.1
  have e₁ := tendsto_nhds_unique hu hrows.2.1
  have e₂ := tendsto_nhds_unique hv hrows.2.2.2
  exact (by norm_num : (-1 : ℝ) ≠ 1) (e₁.symm.trans e₂)

open CrossProof in
theorem p720_l49 :
    ¬ ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => rationalQuotient p.1 p.2)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) :=
  incompatibleIteratedLimits (F := 𝓝[≠] (0 : ℝ)) rationalQuotient _ _ p720_l43

abbrev NoJointLimitEvenWhenBothIncrementsAreNonzero := p720_l49

def example_12_6_function (z : Rn 2) : ℝ := z 1 * Chapter07.QuadraticSineWave (z 0)

abbrev VerticalMultipleOfQuadraticSine := example_12_6_function

theorem p722_l19 :
    Chapter07.QuadraticSineWave 0 = 0 ∧ Differentiable ℝ Chapter07.QuadraticSineWave ∧
    HasDerivAt Chapter07.QuadraticSineWave 0 0 ∧
    ¬ ContinuousAt (deriv Chapter07.QuadraticSineWave) 0 :=
  ⟨Chapter07.p443_l24.1, Chapter07.example_7_17.1, Chapter07.p443_l24.2.2,
    fun hc => (Chapter07.example_7_17.2 0).mp hc rfl⟩

abbrev DifferentiableQuadraticSineHasDiscontinuousDerivative := p722_l19

theorem p722_l20 (z : Rn 2) :
    HasPartialAt VerticalMultipleOfQuadraticSine 0 z (z 1 * deriv Chapter07.QuadraticSineWave (z 0)) ∧
    HasPartialAt VerticalMultipleOfQuadraticSine 1 z (Chapter07.QuadraticSineWave (z 0)) := by
  refine ⟨CrossProof.horizontal (z := z) (U := fun x y => y * Chapter07.QuadraticSineWave x)
    ((p722_l19.2.1 (z 0)).hasDerivAt.const_mul (z 1)), ?_⟩
  exact CrossProof.vertical (z := z) (U := fun x y => y * Chapter07.QuadraticSineWave x)
    (by
      simpa only [one_mul] using (hasDerivAt_id' (z 1)).mul_const (Chapter07.QuadraticSineWave (z 0)))

abbrev FirstPartialsOfTheVerticalMultiple := p722_l20

theorem p722_l23 (z : Rn 2) :
    HasSecondPartialAt VerticalMultipleOfQuadraticSine 0 1 z (deriv Chapter07.QuadraticSineWave (z 0)) ∧
    HasSecondPartialAt VerticalMultipleOfQuadraticSine 1 0 z (deriv Chapter07.QuadraticSineWave (z 0)) := by
  have hx : Partial VerticalMultipleOfQuadraticSine 0 =
      fun w : Rn 2 => w 1 * deriv Chapter07.QuadraticSineWave (w 0) :=
    funext fun w => p713_l18 (p722_l20 w).1
  have hy : Partial VerticalMultipleOfQuadraticSine 1 =
      fun w : Rn 2 => Chapter07.QuadraticSineWave (w 0) :=
    funext fun w => p713_l18 (p722_l20 w).2
  refine ⟨⟨Eventually.of_forall fun w => ⟨_, (p722_l20 w).1⟩, ?_⟩,
    ⟨Eventually.of_forall fun w => ⟨_, (p722_l20 w).2⟩, ?_⟩⟩
  · rw [hx]
    exact CrossProof.vertical (z := z) (U := fun x y => y * deriv Chapter07.QuadraticSineWave x)
      (by
      simpa only [one_mul] using (hasDerivAt_id' (z 1)).mul_const (deriv Chapter07.QuadraticSineWave (z 0)))
  · rw [hy]
    exact CrossProof.horizontal (z := z) (U := fun x _ => Chapter07.QuadraticSineWave x)
      (p722_l19.2.1 (z 0)).hasDerivAt

abbrev BothMixedPartialsAreTheSameOscillatingDerivative := p722_l23

theorem example_12_6 :
    (∀ y : ℝ, VerticalMultipleOfQuadraticSine !₂[0, y] = 0) ∧
    HasSecondPartialAt VerticalMultipleOfQuadraticSine 0 1 0 0 ∧
    HasSecondPartialAt VerticalMultipleOfQuadraticSine 1 0 0 0 ∧
    ¬ ContinuousAt (Partial (Partial VerticalMultipleOfQuadraticSine 0) 1) 0 ∧
    ¬ ContinuousAt (Partial (Partial VerticalMultipleOfQuadraticSine 1) 0) 0 := by
  have hn : ¬ ContinuousAt (fun z : Rn 2 => deriv Chapter07.QuadraticSineWave (z 0)) 0 := by
    intro hc
    have ht : Tendsto (fun t : ℝ => (0 : Rn 2) + t • Axis 0) (𝓝 0) (𝓝 0) := by
      have H : Continuous (fun t : ℝ => (0 : Rn 2) + t • Axis 0) := by fun_prop
      simpa using H.tendsto 0
    apply p722_l19.2.2.2
    change Tendsto (deriv Chapter07.QuadraticSineWave) (𝓝 0)
      (𝓝 (deriv Chapter07.QuadraticSineWave 0))
    simpa only [Function.comp_def, CrossProof.xAxis, Matrix.cons_val_zero, PiLp.zero_apply] using hc.tendsto.comp ht
  have h₁₂ : Partial (Partial VerticalMultipleOfQuadraticSine 0) 1 = fun z => deriv Chapter07.QuadraticSineWave (z 0) := funext fun z => p714_l54 (p722_l23 z).1
  have h₂₁ : Partial (Partial VerticalMultipleOfQuadraticSine 1) 0 = fun z => deriv Chapter07.QuadraticSineWave (z 0) := funext fun z => p714_l54 (p722_l23 z).2
  have hz : deriv Chapter07.QuadraticSineWave ((0 : Rn 2) 0) = 0 := p722_l19.2.2.1.deriv
  refine ⟨?_, by simpa only [hz] using (p722_l23 0).1,
    by simpa only [hz] using (p722_l23 0).2, by rw [h₁₂]; exact hn, by rw [h₂₁]; exact hn⟩
  intro y
  change y * Chapter07.QuadraticSineWave 0 = 0
  rw [p722_l19.1, mul_zero]

abbrev EqualZeroMixedPartialsNeedNotBeContinuous := example_12_6

end Bruckner.ElementaryRealAnalysis.Chapter12
