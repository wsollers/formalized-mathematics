import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.EulerLimit
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open MeasureTheory
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {F : ℝ × X → X} {M δ : ℝ} {c : X} {v : ℝ → X}

local notation "J" => Icc (0:ℝ) 1
variable {u : ℕ → ℝ → X} {g : J → X} {k : ℕ → ℕ}

def helper_extend (F : ℝ × X → X) (g : J → X) (t : ℝ) :=
  let s := projIcc (0:ℝ) 1 zero_le_one t
  F (s,g s)
noncomputable abbrev ExtendedRightSide := @helper_extend

theorem helper_extend_eq (F : ℝ × X → X) (g : J → X) (t : J) :
    ExtendedRightSide F g t = F (t,g t) := by
  simp [ExtendedRightSide,helper_extend,projIcc_val]
noncomputable abbrev ExtendedRightSideOnInterval := @helper_extend_eq

theorem helper_extend_cont (C : ContinuousOn F (J ×ˢ (univ : Set X))) (G : Continuous g) :
    Continuous (ExtendedRightSide F g) := by
  have P := continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)
  exact C.comp_continuous ((continuous_subtype_val.comp P).prodMk (G.comp P))
    (fun t => ⟨(projIcc _ _ zero_le_one t).2,mem_univ _⟩)
noncomputable abbrev ContinuousExtendedRightSide := @helper_extend_cont

theorem exercise_7_25_integral (C : ContinuousOn F (J ×ˢ (univ : Set X)))
    (H : ∀ n, EulerData F c M n (u n)) (K : StrictMono k) (G : Continuous g)
    (B : ∀ t, ‖g t‖ ≤ ‖c‖ + M)
    (T : TendstoUniformly (fun n (t : J) => EulerPath c (u (k n)) t) g atTop) (x : J) :
    g x = EulerPath c (ExtendedRightSide F g) x := by
  have A := exercise_7_25_rhs C H B T
  have D := exercise_7_25_residual C H
  have U := helper_extend_cont C G
  apply tendsto_nhds_unique (T.tendsto_at x)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp A _ p,
    K.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp D _ p)] with n hn dn
  change dist (EulerPath c (u (k n)) x) (EulerPath c (ExtendedRightSide F g) x) < ε
  unfold EulerPath helper_path
  rw [dist_add_left,dist_eq_norm,← intervalIntegral.integral_sub
    (helper_slope_integrable (H (k n)).1 (H (k n)).2.1 0 x) (U.intervalIntegrable _ _)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/3+ε/3) ?_)
  · rw [sub_zero,abs_of_nonneg x.2.1]
    exact (mul_le_of_le_one_right (by positivity) x.2.2).trans_lt (by linarith)
  intro t ht
  rw [uIoc_of_le x.2.1] at ht
  have r : t ∈ J := ⟨ht.1.le,ht.2.trans x.2.2⟩
  have L := dn t r
  rw [dist_comm,dist_zero_right,← dist_eq_norm] at L
  rw [← dist_eq_norm,helper_extend_eq F g (⟨t,r⟩ : J)]
  exact (dist_triangle _ _ _).trans (add_le_add L.le (by
    rw [dist_comm]; exact (hn ⟨t,r⟩).le))
noncomputable abbrev EulerIntegralLimit := @exercise_7_25_integral

theorem helper_peano (C : ContinuousOn F (J ×ˢ (univ : Set X)))
    (B : ∀ t ∈ J, ∀ y, ‖F (t,y)‖ ≤ M) (c : X) :
    ∃ f : ℝ → X, f 0 = c ∧ ∀ t ∈ J, HasDerivAt f (F (t,f t)) t := by
  have R (n : ℕ) : ∃ v, EulerData F c M n v :=
    exercise_7_25_construction B c (show 0 < EulerStep n by unfold EulerStep helper_step; positivity)
      (n+1) (helper_step_end n).le
  choose u H using R
  obtain ⟨_,k,g,K,G,L,T⟩ := exercise_7_25_selection H
  let w := ExtendedRightSide F g
  have U : Continuous w := helper_extend_cont C G
  refine ⟨EulerPath c w,by simp [EulerPath,helper_path],fun t ht => ?_⟩
  have D : HasDerivAt (EulerPath c w) (w t) t :=
    (intervalIntegral.integral_hasDerivAt_right (U.intervalIntegrable 0 t)
      U.aestronglyMeasurable.stronglyMeasurableAtFilter U.continuousAt).const_add c
  have E : w t = F (t,EulerPath c w t) :=
    (helper_extend_eq F g ⟨t,ht⟩).trans
      (congrArg (fun y => F (t,y)) (exercise_7_25_integral C H K G L T ⟨t,ht⟩))
  rwa [E] at D
noncomputable abbrev PeanoExistence := @helper_peano

theorem exercise_7_25 {φ : ℝ × ℝ → ℝ} (C : ContinuousOn φ (J ×ˢ (univ : Set ℝ)))
    (B : ∀ t ∈ J, ∀ y, |φ (t,y)| ≤ M) (c : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = c ∧ ∀ t ∈ J, HasDerivAt f (φ (t,f t)) t :=
  helper_peano C B c
noncomputable abbrev ScalarPeano := @exercise_7_25

theorem exercise_7_26 {d : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (C : ContinuousOn φ (J ×ˢ univ))
    (B : ∀ t ∈ J, ∀ y, ‖φ (t,y)‖ ≤ M) (c : EuclideanSpace ℝ (Fin d)) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d), f 0 = c ∧ ∀ t ∈ J, HasDerivAt f (φ (t,f t)) t :=
  helper_peano C B c
noncomputable abbrev VectorPeano := @exercise_7_26
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
