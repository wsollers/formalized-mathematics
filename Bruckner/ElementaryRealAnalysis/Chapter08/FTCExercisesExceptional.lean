import Bruckner.ElementaryRealAnalysis.Chapter07.DiniOrder
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! §8.7, Exercises 5–6. Countability matters before passing to an a.e.
identity: it lets the two linear tilts force a Lipschitz bound on the
continuous primitive. A null exceptional set alone would not do this. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set MeasureTheory

variable {a b : ℝ} {f F : ℝ → ℝ} {S : Set ℝ}

private theorem monotoneOffCountable (hc : ContinuousOn F (Icc a b)) (hS : S.Countable)
    (h : ∀ x ∈ Ioo a b, x ∉ S → ∃ d > 0, HasDerivAt F d x) :
    MonotoneOn F (Icc a b) := by
  refine (Chapter07.exercise_7_8_6 hc (hS.insert a) ?_).monotoneOn
  intro x hx he
  have hxa : x ≠ a := fun ha => he (mem_insert_iff.mpr (Or.inl ha))
  obtain ⟨d, hd, hD⟩ := h x ⟨hx.1.lt_of_ne hxa.symm, hx.2⟩
    (fun hs => he (mem_insert_of_mem _ hs))
  have heq : Chapter07.UpperRightDini F x = (d : EReal) :=
    (EReal.tendsto_coe.mpr (hasDerivAt_iff_tendsto_slope_left_right.mp hD).2).limsup_eq
  rw [heq]
  exact EReal.coe_pos.mpr hd

private theorem absoluteContinuityOffCountable (hf : RiemannIntegrable f a b)
    (hc : ContinuousOn F (Icc a b)) (hS : S.Countable)
    (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt F (f x) x) :
    AbsolutelyContinuousOnInterval F a b := by
  obtain ⟨I, hI⟩ := hf
  have hab := hI.1
  obtain ⟨M, hM⟩ := ((theorem_8_17 hab).mp ⟨I, hI⟩).1
  let K := M + 1
  have hK : 0 ≤ K := add_nonneg ((abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le)))
    zero_le_one
  have cl : ContinuousOn (fun t => K * t) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn
  have dl (x : ℝ) : HasDerivAt (fun t => K * t) K x := hasDerivAt_const_mul K
  have hp : MonotoneOn (fun t => K * t + F t) (Icc a b) := by
    refine monotoneOffCountable (cl.add hc) hS ?_
    intro x hx he
    refine ⟨K + f x, ?_, (dl x).fun_add (hd x hx he)⟩
    have hl := (abs_le.mp (hM x (Ioo_subset_Icc_self hx))).1
    dsimp only [K]
    linarith
  have hm : MonotoneOn (fun t => K * t - F t) (Icc a b) := by
    refine monotoneOffCountable (cl.sub hc) hS ?_
    intro x hx he
    refine ⟨K - f x, ?_, (dl x).fun_sub (hd x hx he)⟩
    have hu := (abs_le.mp (hM x (Ioo_subset_Icc_self hx))).2
    dsimp only [K]
    linarith
  have bound (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |F y - F x| ≤ K * |y - x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le]
    have h₁ : K * x + F x ≤ K * y + F y := hp hx hy hxy
    have h₂ : K * x - F x ≤ K * y - F y := hm hx hy hxy
    constructor <;> linarith
  have hlip : LipschitzOnWith ⟨K, hK⟩ F (uIcc a b) := by
    rw [uIcc_of_le hab.le, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y x with h | h
    · exact bound y hy x hx h
    · rw [abs_sub_comm (F x), abs_sub_comm x]
      exact bound x hx y hy h
  exact hlip.absolutelyContinuousOnInterval

theorem exercise_8_7_6 (hf : RiemannIntegrable f a b) (hc : ContinuousOn F (Icc a b))
    (hS : S.Countable) (hd : ∀ x ∈ Icc a b, x ∉ S → HasDerivWithinAt F (f x) (Icc a b) x) :
    HasRiemannIntegral f a b (F b - F a) := by
  have hi (x : ℝ) (hx : x ∈ Ioo a b) (he : x ∉ S) : HasDerivAt F (f x) x :=
    (hd x (Ioo_subset_Icc_self hx) he).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have ha := absoluteContinuityOffCountable hf hc hS hi
  apply (riemannIntegral_iff hf).mpr
  refine ha.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae ?_)
  obtain ⟨_, hI⟩ := hf
  rw [uIoc_of_le hI.1.le]
  filter_upwards [(hS.insert b).ae_notMem volume] with x he hx
  have hxb : x ≠ b := fun h => he (mem_insert_iff.mpr (Or.inl h))
  exact (hi x ⟨hx.1, hx.2.lt_of_ne hxb⟩ (fun h => he (mem_insert_of_mem _ h))).deriv

abbrev RiemannFTCWithCountablyManyDerivativeExceptions := @exercise_8_7_6

theorem exercise_8_7_5 (hf : RiemannIntegrable f a b) (hc : ContinuousOn F (Icc a b))
    (hS : S.Finite) (hd : ∀ x ∈ Icc a b, x ∉ S → HasDerivWithinAt F (f x) (Icc a b) x) :
    HasRiemannIntegral f a b (F b - F a) :=
  exercise_8_7_6 hf hc hS.countable hd

abbrev RiemannFTCWithFinitelyManyDerivativeExceptions := @exercise_8_7_5

end Bruckner.ElementaryRealAnalysis.Chapter08
