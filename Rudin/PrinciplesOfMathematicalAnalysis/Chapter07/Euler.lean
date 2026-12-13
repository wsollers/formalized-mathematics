import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Ascoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open MeasureTheory
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {F : ℝ × X → X} {M δ : ℝ} {c : X} {v : ℝ → X}

local notation "J" => Icc (0:ℝ) 1

def helper_path (c : X) (v : ℝ → X) (t : ℝ) := c + ∫ s in (0:ℝ)..t, v s
noncomputable abbrev EulerPath := @helper_path

theorem helper_slope_integrable (V : StronglyMeasurable v) (B : ∀ t, ‖v t‖ ≤ M)
    (a b : ℝ) : IntervalIntegrable v volume a b :=
  intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    V.aestronglyMeasurable (Eventually.of_forall B))
noncomputable abbrev BoundedSlopeIntegrable := @helper_slope_integrable

theorem exercise_7_25_lipschitz (V : StronglyMeasurable v) (B : ∀ t, ‖v t‖ ≤ M)
    (c : X) (a b : ℝ) : dist (EulerPath c v a) (EulerPath c v b) ≤ M * dist a b := by
  have H := helper_slope_integrable V B
  unfold EulerPath helper_path
  rw [dist_add_left,dist_eq_norm,← intervalIntegral.integral_add_adjacent_intervals
    (H 0 b) (H b a),add_sub_cancel_left,Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => B t)
noncomputable abbrev EulerPathLipschitz := @exercise_7_25_lipschitz

theorem helper_mesh (p : 0 < δ) (k : ℕ) (hx : x ∈ Ioc 0 (k*δ)) :
    ∃ i : ℕ, i < k ∧ x ∈ Ioc (i*δ) ((i+1:ℝ)*δ) := by
  induction k with
  | zero => simp at hx
  | succ k ih =>
    by_cases h : x ≤ k*δ
    · obtain ⟨i,L,T⟩ := ih ⟨hx.1,h⟩
      exact ⟨i,by omega,T⟩
    exact ⟨k,by omega,lt_of_not_ge h,by simpa using hx.2⟩
noncomputable abbrev EulerMeshCover := @helper_mesh

theorem exercise_7_25_construction (B : ∀ t ∈ J, ∀ y, ‖F (t,y)‖ ≤ M) (c : X)
    (p : 0 < δ) (k : ℕ) (K : k*δ ≤ 1) :
    ∃ v : ℝ → X, StronglyMeasurable v ∧ (∀ t, ‖v t‖ ≤ M) ∧ v 0 = F (0,c) ∧
    ∀ i : ℕ, i < k → ∀ t ∈ Ioc (i*δ) ((i+1:ℝ)*δ), v t = F (i*δ,EulerPath c v (i*δ)) := by
  induction k with
  | zero => exact ⟨fun _ => F (0,c),stronglyMeasurable_const,fun _ => B 0 (by simp) c,
      rfl,by simp⟩
  | succ k ih =>
    push_cast at K
    have L : k*δ ≤ 1 := by nlinarith
    obtain ⟨v,V,D,Z,R⟩ := ih L
    let a := k*δ
    have N : 0 ≤ a := by unfold a; positivity
    let w := (Iic a).piecewise v (fun _ => F (a,EulerPath c v a))
    have E (t) (ht : t ≤ a) : w t = v t := piecewise_eq_of_mem _ _ _ (mem_Iic.mpr ht)
    have Q (t) (ht : a < t) : w t = F (a,EulerPath c v a) :=
      piecewise_eq_of_notMem _ _ _ (notMem_Iic.mpr ht)
    have A (t) (l : 0 ≤ t) (h : t ≤ a) : EulerPath c w t = EulerPath c v t := by
      unfold EulerPath helper_path
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le l]
      exact fun x hx => E x (hx.2.trans h)
    refine ⟨w,V.piecewise measurableSet_Iic stronglyMeasurable_const,fun t => ?_,
      (E _ N).trans Z,fun i hi t ht => ?_⟩
    · rcases le_or_gt t a with h|h
      · rw [E _ h]; exact D t
      rw [Q _ h]; exact B a ⟨N,L⟩ _
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|l
    · exact (Q t ht.1).trans (by rw [A a N le_rfl])
    have G : (i+1:ℝ)*δ ≤ a := mul_le_mul_of_nonneg_right (by exact_mod_cast l) p.le
    rw [E t (ht.2.trans G),A _ (by positivity) (by nlinarith),R i l t ht]
noncomputable abbrev EulerPolygonConstruction := @exercise_7_25_construction
def helper_step (n : ℕ) : ℝ := 1/(n+1:ℝ)
noncomputable abbrev EulerStep := @helper_step

theorem helper_step_end (n : ℕ) : ((n+1:ℕ):ℝ)*EulerStep n = 1 := by
  unfold EulerStep helper_step
  push_cast
  field_simp
noncomputable abbrev EulerLastNode := @helper_step_end

def helper_data (F : ℝ × X → X) (c : X) (M : ℝ) (n : ℕ) (v : ℝ → X) : Prop :=
  StronglyMeasurable v ∧ (∀ t, ‖v t‖ ≤ M) ∧ v 0 = F (0,c) ∧
  ∀ i : ℕ, i < n+1 → ∀ t ∈ Ioc (i*EulerStep n) ((i+1:ℝ)*EulerStep n),
    v t = F (i*EulerStep n,EulerPath c v (i*EulerStep n))
noncomputable abbrev EulerData := @helper_data

variable {n : ℕ}

theorem helper_sample (H : EulerData F c M n v) (hx : x ∈ J) :
    ∃ r ∈ J, dist r x ≤ EulerStep n ∧ v x = F (r,EulerPath c v r) := by
  have p : 0 < EulerStep n := by unfold EulerStep helper_step; positivity
  rcases hx.1.eq_or_lt with e|l
  · subst x
    exact ⟨0,hx,by simpa using p.le,by simpa [EulerPath,helper_path] using H.2.2.1⟩
  obtain ⟨i,L,A⟩ := helper_mesh p (n+1) ⟨l,by rw [helper_step_end]; exact hx.2⟩
  refine ⟨i*EulerStep n,⟨by positivity,A.1.le.trans hx.2⟩,?_,H.2.2.2 i L x A⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr A.1.le)]
  nlinarith [A.2]
noncomputable abbrev EulerSample := @helper_sample

theorem exercise_7_25_bound (H : EulerData F c M n v) (hx : x ∈ J) :
    ‖EulerPath c v x‖ ≤ ‖c‖ + M := by
  have A := exercise_7_25_lipschitz H.1 H.2.1 c x 0
  have P := (norm_nonneg _).trans (H.2.1 0)
  have D : dist x 0 ≤ 1 := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; exact hx.2
  have L := A.trans (mul_le_of_le_one_right P D)
  rw [show EulerPath c v 0 = c by simp [EulerPath,helper_path]] at L
  have T := dist_triangle (EulerPath c v x) c 0
  rw [dist_zero_right,dist_zero_right] at T
  linarith
noncomputable abbrev EulerPathBound := @exercise_7_25_bound

theorem exercise_7_25_deriv (H : EulerData F c M n v) {i : ℕ} (l : i < n+1)
    (hx : x ∈ Ioo (i*EulerStep n) ((i+1:ℝ)*EulerStep n)) :
    HasDerivAt (EulerPath c v) (F (i*EulerStep n,EulerPath c v (i*EulerStep n))) x ∧
    ‖deriv (EulerPath c v) x‖ ≤ M := by
  have A := H.2.2.2 i l
  have V : ContinuousAt v x := continuousAt_const.congr (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (A t ⟨ht.1,ht.2.le⟩).symm)
  have D : HasDerivAt (EulerPath c v) (v x) x :=
    (intervalIntegral.integral_hasDerivAt_right (helper_slope_integrable H.1 H.2.1 0 x)
      H.1.aestronglyMeasurable.stronglyMeasurableAtFilter V).const_add c
  exact ⟨by rwa [← A x ⟨hx.1,hx.2.le⟩],by rw [D.deriv]; exact H.2.1 x⟩
noncomputable abbrev EulerInteriorDerivative := @exercise_7_25_deriv
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
