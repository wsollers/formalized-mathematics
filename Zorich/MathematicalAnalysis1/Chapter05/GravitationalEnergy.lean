import Zorich.MathematicalAnalysis1.Chapter05.RuleProblems
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- (5.1–2) The displacement points from the body acted on to the other body.
def gravitationalForce (G m M : ℝ) (x y : V) : V :=
  (G*m*M / ‖y-x‖^3) • (y-x)

private lemma kineticRate {v : ℝ → V} {a : V} {t : ℝ}
    (m : ℝ) (dv : HasDerivAt v a t) :
    HasDerivAt (fun s => m * ‖v s‖^2 / 2) ⟪m • a,v t⟫ t := by
  rw [real_inner_smul_left,real_inner_comm]
  convert! (dv.norm_sq.const_mul m).div_const 2 using 1
  ring

-- Differentiate r² first. At a noncollision r is positive, so r r′ is
-- the scalar product of the displacement and the relative velocity.
private lemma potentialRate {x y : ℝ → V} {v w : V} {t : ℝ}
    (G m M : ℝ) (dx : HasDerivAt x v t) (dy : HasDerivAt y w t) (ne : x t ≠ y t) :
    HasDerivAt (fun s => -G*m*M / ‖x s-y s‖)
      (-(⟪gravitationalForce G m M (x t) (y t),v⟫ +
        ⟪gravitationalForce G M m (y t) (x t),w⟫)) t := by
  let r := ‖x t-y t‖
  have rp : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let dr := ⟪x t-y t,v-w⟫ / r
  have rate : HasDerivAt (fun s => ‖x s-y s‖) dr t := by
    have h := (dx.sub dy).norm_sq.sqrt (pow_ne_zero 2 rp.ne')
    simpa [Pi.sub_def,Real.sqrt_sq (norm_nonneg _),dr,r,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using h
  have step : r*dr = ⟪x t-y t,v⟫ - ⟪x t-y t,w⟫ := by
    rw [← inner_sub_right]
    exact mul_div_cancel₀ _ rp.ne'
  have cancel := exercise_5_2_7_a G m M r _ _ dr rp step
  have e : ⟪gravitationalForce G m M (x t) (y t),v⟫ +
      ⟪gravitationalForce G M m (y t) (x t),w⟫ =
      -G*m*M*⟪x t-y t,v⟫/r^3 + G*m*M*⟪x t-y t,w⟫/r^3 := by
    unfold gravitationalForce r
    rw [real_inner_smul_left,real_inner_smul_left,norm_sub_rev,
      ← neg_sub (x t) (y t),inner_neg_left]
    ring
  rw [e,show -( -G*m*M*⟪x t-y t,v⟫/r^3 + G*m*M*⟪x t-y t,w⟫/r^3) =
    G*m*M*dr/r^2 by linarith]
  convert! (hasDerivAt_const t (-G*m*M)).div rate rp.ne' using 1
  unfold r
  ring

private lemma energyConstant {I : Set ℝ} (interval : I.OrdConnected)
    (E : ℝ → ℝ) (d : ∀ t ∈ I, HasDerivAt E 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : E s = E t := by
  have step {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (lt : a < b) : E a = E b := by
    have sub := interval.out ha hb
    obtain ⟨u,_,h⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) lt
      (fun x hx => (d x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => d x (sub (Ioo_subset_Icc_self hx)))
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right
      (sub_ne_zero.mpr lt.ne'))).symm
  rcases lt_trichotomy s t with h|h|h
  · exact step hs ht h
  · rw [h]
  exact (step ht hs h).symm

-- 232:35–55 Solution of 7(a). Keep both kinetic terms, including the
-- motion of the attracting body, in the same inertial frame.
theorem exercise_5_2_7_a_motion {I : Set ℝ} (interval : I.OrdConnected)
    (G m M : ℝ) (x y v w a b : ℝ → V)
    (dx : ∀ t ∈ I, HasDerivAt x (v t) t) (dy : ∀ t ∈ I, HasDerivAt y (w t) t)
    (dv : ∀ t ∈ I, HasDerivAt v (a t) t) (dw : ∀ t ∈ I, HasDerivAt w (b t) t)
    (ne : ∀ t ∈ I, x t ≠ y t)
    (fx : ∀ t ∈ I, m • a t = gravitationalForce G m M (x t) (y t))
    (fy : ∀ t ∈ I, M • b t = gravitationalForce G M m (y t) (x t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    let E (u : ℝ) := (m * ‖v u‖^2 / 2 + M * ‖w u‖^2 / 2) + (-G*m*M / ‖x u-y u‖)
    E s = E t := by
  intro E
  refine energyConstant interval E ?_ hs ht
  intro u hu
  have h := ((kineticRate m (dv u hu)).add (kineticRate M (dw u hu))).add
    (potentialRate G m M (dx u hu) (dy u hu) (ne u hu))
  rw [fx u hu,fy u hu,add_neg_cancel] at h
  exact h

abbrev TwoBodyEnergy := @exercise_5_2_7_a_motion

-- In the sum of the work rates, group i acting on j with j acting on i.
-- The potential has one summand for i < j and none for i = j.
private lemma pairWork {n : ℕ} (p : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j with j ≠ i, p i j) =
      ∑ i, ∑ j with i < j, (p i j + p j i) := by
  simp only [Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j with i < j, p j i) = ∑ i, ∑ j with j < i, p i j by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne',h.not_gt]
  · simp [h]
  simp [h,h.ne,h.not_gt]

def systemEnergy {n : ℕ} (G : ℝ) (m : Fin n → ℝ)
    (x v : Fin n → ℝ → V) (t : ℝ) : ℝ :=
  (∑ i, m i * ‖v i t‖^2 / 2) +
    ∑ i, ∑ j with i < j, -G*m i*m j / ‖x i t-x j t‖

-- 232:57 Solution of 7(c). Sum the kinetic rates before cancelling the
-- work of each unordered pair against its single potential rate.
theorem exercise_5_2_7_c {n : ℕ} {I : Set ℝ} (interval : I.OrdConnected)
    (G : ℝ) (m : Fin n → ℝ) (x v a : Fin n → ℝ → V)
    (dx : ∀ i, ∀ t ∈ I, HasDerivAt (x i) (v i t) t)
    (dv : ∀ i, ∀ t ∈ I, HasDerivAt (v i) (a i t) t)
    (ne : ∀ t ∈ I, Function.Injective (fun i => x i t))
    (force : ∀ i, ∀ t ∈ I, m i • a i t =
      ∑ j with j ≠ i, gravitationalForce G (m i) (m j) (x i t) (x j t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    systemEnergy G m x v s = systemEnergy G m x v t := by
  refine energyConstant interval _ ?_ hs ht
  intro u hu
  let P (i j : Fin n) := ⟪gravitationalForce G (m i) (m j) (x i u) (x j u),v i u⟫
  have K : HasDerivAt (fun z => ∑ i, m i * ‖v i z‖^2 / 2)
      (∑ i, ∑ j with j ≠ i, P i j) u := by
    apply HasDerivAt.fun_sum (A := fun i z => m i * ‖v i z‖^2 / 2)
      (A' := fun i => ∑ j with j ≠ i, P i j)
    intro i _
    have h := kineticRate (m i) (dv i u hu)
    rw [force i u hu,sum_inner] at h
    exact h
  have U : HasDerivAt (fun z => ∑ i, ∑ j with i < j, -G*m i*m j / ‖x i z-x j z‖)
      (∑ i, ∑ j with i < j, -(P i j + P j i)) u := by
    apply HasDerivAt.fun_sum (A := fun i z => ∑ j with i < j, -G*m i*m j / ‖x i z-x j z‖)
      (A' := fun i => ∑ j with i < j, -(P i j + P j i))
    intro i _
    apply HasDerivAt.fun_sum (A := fun j z => -G*m i*m j / ‖x i z-x j z‖)
      (A' := fun j => -(P i j + P j i))
    intro j hj
    exact potentialRate G (m i) (m j) (dx i u hu) (dx j u hu)
      ((ne u hu).ne (Finset.mem_filter.mp hj).2.ne)
  have E := K.add U
  rw [pairWork] at E
  simp only [Finset.sum_neg_distrib,add_neg_cancel] at E
  exact E

abbrev ManyBodyEnergy := @exercise_5_2_7_c

end
end Zorich.MathematicalAnalysis1.Chapter05
