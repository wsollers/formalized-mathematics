import Trench.IntroductionToRealAnalysis.Chapter03.Abel

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {p h u v U V f F : ℝ → ℝ} {a L : ℝ}

theorem rayFTC (i : ContinuousOn f (Ici a)) : DerivativesOn (area f a) f (Ici a) := by
  intro x hx
  have e := lt_add_one x
  have j := exercise_5_3_4 (i.mono (show Icc a (x+1) ⊆ Ici a from Icc_subset_Ici_self))
    (left_mem_Icc.mpr (le_trans hx e.le))
  apply (j x ⟨hx,e.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds e)]
    with z hz t using ⟨hz,le_of_lt t⟩

def Solves (p h u U : ℝ → ℝ) :=
  DerivativesOn u U (Ici 0) ∧ DerivativesOn U (fun x => h x-p x*u x) (Ici 0)

def BasisPair (p u U v V : ℝ → ℝ) :=
  Solves p 0 u U ∧ Solves p 0 v V ∧
  (∀ x > 0, 0 < u x ∧ 0 < v x ∧ u x*V x-U x*v x = 1 ∧
    HasDerivAt (fun t => u t/v t) (-(1/v x^2)) x ∧ -(1/v x^2) < 0) ∧
  Tendsto (fun t => u t/v t) atTop (𝓝 0)

def inverseArea (u : ℝ → ℝ) := area (fun t => 1/(u t)^2) 0

theorem inverseFTC (H : Solves p 0 u U) (P : ∀ x ≥ 0, 0 < u x) :
    ContinuousOn (fun t => 1/u t^2) (Ici 0) ∧
    DerivativesOn (inverseArea u) (fun t => 1/u t^2) (Ici 0) := by
  have C : ContinuousOn u (Ici 0) := fun x hx => (H.1 x hx).continuousWithinAt
  have I : ContinuousOn (fun t => 1/u t^2) (Ici 0) :=
    continuousOn_const.div (C.pow 2) (fun x hx => pow_ne_zero _ (P x hx).ne')
  exact ⟨I,rayFTC I⟩

private theorem reduce (H : Solves p 0 u U) (P : ∀ x ≥ 0, 0 < u x) {k : ℝ}
    (D : DerivativesOn F (fun t => k/u t^2) (Ici 0)) :
    Solves p 0 (fun t => u t*F t) (fun t => U t*F t + k/u t) := by
  constructor
  · intro x hx
    have e := P x hx
    exact ((H.1 x hx).mul (D x hx)).congr_deriv (by field_simp)
  intro x hx
  have e := P x hx
  apply (((H.2 x hx).mul (D x hx)).add
    ((hasDerivWithinAt_const x (Ici 0) k).div (H.1 x hx) e.ne')).congr_deriv
  simp only [Pi.zero_apply]; field_simp; ring

theorem exercise_3_4_26_a (H : Solves p 0 u U) (P : ∀ x ≥ 0, 0 < u x) :
    (∀ L, Tendsto (inverseArea u) atTop (𝓝 L) →
      (∀ x ≥ 0, HasTail (fun t => 1/u t^2) x (L-inverseArea u x)) ∧
      Solves p 0 (fun t => u t*(L-inverseArea u t))
        (fun t => U t*(L-inverseArea u t)+(-1)/u t)) ∧
    (Tendsto (inverseArea u) atTop atTop →
      Solves p 0 (fun t => u t*inverseArea u t) (fun t => U t*inverseArea u t+1/u t)) := by
  obtain ⟨C,D⟩ := inverseFTC H P
  have I := local_cont ordConnected_Ici C
  refine ⟨fun L t => ⟨fun x hx => ?_,reduce H P ?_⟩,fun _ => reduce H P D⟩
  · exact ⟨fun y hy => I x hx y (hx.trans hy) hy,
      (exercise_3_4_6 (infEnd 0) I t).1 x hx⟩
  intro x hx
  simpa [neg_div] using (D x hx).const_sub L
abbrev ReciprocalSquareReductionOfOrder := @exercise_3_4_26_a -- 179:39-71

theorem quotient_derivative (H : Solves p 0 u U) (K : Solves p 0 v V)
    {x : ℝ} (e : 0 < x) (l : 0 < v x) (w : u x*V x-U x*v x = 1) :
    HasDerivAt (fun t => u t/v t) (-(1/v x^2)) x ∧ -(1/v x^2) < 0 := by
  have D := (H.1 x e.le).div (K.1 x e.le) l.ne'
  rw [show U x*v x-u x*V x = -1 by linarith,neg_div] at D
  exact ⟨D.hasDerivAt (Ici_mem_nhds e),neg_neg_of_pos (by positivity)⟩

theorem exercise_3_4_26_b (H : Solves p 0 u U) (P : ∀ x ≥ 0, 0 < u x) :
    ∃ f F g G, BasisPair p f F g G := by
  let A := inverseArea u
  obtain ⟨C,D⟩ := inverseFTC H P
  have I := local_cont ordConnected_Ici C
  have W : StrictMonoOn A (Ici 0) := by
    intro x hx y hy e
    have S := (show Icc x y ⊆ Ici x from Icc_subset_Ici_self).trans (Ici_subset_Ici.mpr (mem_Ici.mp hx))
    have B (z : ℝ) (hz : z ∈ Icc x y) : 0 < 1/u z^2 := by
      have t := P _ (S hz)
      positivity
    have l := (exercise_3_3_13 e (I _ hx _ hy e.le) (fun z hz => (B z hz).le)).2
      x (left_mem_Icc.mpr e.le) ((C.mono S) _ (left_mem_Icc.mpr e.le)) (B _ (left_mem_Icc.mpr e.le))
    unfold A inverseArea
    rw [I.split (mem_Ici.mpr le_rfl) hx hy]
    exact lt_add_of_pos_right _ l
  obtain ⟨i,j⟩ := exercise_3_4_26_a H P
  by_cases k : Conv (fun t => 1/u t^2) 0 atTop
  · obtain ⟨L,t⟩ := k
    obtain ⟨_,K⟩ := i L t
    refine ⟨_,_,u,U,K,H,fun x e => ?_,?_⟩
    · have b : A x < L := by
        apply (W e.le (le_trans e.le (lt_add_one x).le) (lt_add_one x)).trans_le
        apply ge_of_tendsto t
        filter_upwards [eventually_gt_atTop (x+1)] with y hy using
          (W (le_trans e.le (lt_add_one x).le) (by linarith : 0 ≤ y) hy).le
      have z := P x e.le
      have w : u x*(L-A x)*U x-(U x*(L-A x)+(-1)/u x)*u x = 1 := by field_simp; ring
      exact ⟨mul_pos z (sub_pos.mpr b),z,w,quotient_derivative K H e z w⟩
    have B := t.const_sub L
    rw [sub_self] at B
    apply B.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [mul_div_cancel_left₀ _ (P x hx).ne']; rfl
  have T := (p168_l10 (infEnd 0) I (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have z := P x hx; positivity)).mp k
  have K := j T
  refine ⟨u,U,_,_,H,K,fun x e => ?_,T.inv_tendsto_atTop.congr' ?_⟩
  · have z := P x e.le
    have b : 0 < A x := by
      have l := W (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) e.le e
      simpa [A,inverseArea,(point _ _).2] using l
    have w : u x*(U x*A x+1/u x)-U x*(u x*A x) = 1 := by field_simp; ring
    exact ⟨z,mul_pos z b,w,quotient_derivative H K e (mul_pos z b) w⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [div_mul_eq_div_div,div_self (P x hx).ne',one_div]; rfl
abbrev PrincipalPositiveBasisWithUnitWronskian := @exercise_3_4_26_b -- 179:72-89

end Trench.IntroductionToRealAnalysis.Chapter03
