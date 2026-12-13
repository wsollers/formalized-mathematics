import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.EulerLimit
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FiniteExceptions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open MeasureTheory Chapter06
local notation "J" => Icc (0:ℝ) 1
variable {F : ℝ × ℝ → ℝ} {M c : ℝ} {v : ℝ → ℝ} {n : ℕ}

def helper_nodes (n : ℕ) : Finset ℝ :=
  (Finset.range (n+2)).image (fun i : ℕ => (i:ℝ)*EulerStep n)
noncomputable abbrev EulerNodes := @helper_nodes

def exercise_7_25_delta (F : ℝ × ℝ → ℝ) (c : ℝ) (n : ℕ) (v : ℝ → ℝ) (t : ℝ) :=
  if t ∈ EulerNodes n then 0 else v t - F (t,EulerPath c v t)
noncomputable abbrev GridResidual := @exercise_7_25_delta

theorem helper_interior (h : x ∈ J) (e : x ∉ EulerNodes n) :
    ∃ i : ℕ, i < n+1 ∧ x ∈ Ioo (i*EulerStep n) ((i+1:ℝ)*EulerStep n) := by
  have P : 0 < x := h.1.lt_of_ne (by
    rintro rfl
    exact e (Finset.mem_image.mpr ⟨0,by simp,by simp⟩))
  obtain ⟨i,L,A⟩ := helper_mesh (show 0 < EulerStep n by unfold EulerStep helper_step; positivity)
    (n+1) ⟨P,by rw [helper_step_end]; exact h.2⟩
  refine ⟨i,L,A.1,A.2.lt_of_ne fun E => e (Finset.mem_image.mpr
    ⟨i+1,Finset.mem_range.mpr (by omega),by simpa using E.symm⟩)⟩
noncomputable abbrev OffGridInterior := @helper_interior

theorem exercise_7_25_error (H : EulerData F c M n v) (h : x ∈ J) (e : x ∉ EulerNodes n) :
    GridResidual F c n v x = deriv (EulerPath c v) x - F (x,EulerPath c v x) := by
  obtain ⟨i,L,A⟩ := helper_interior h e
  rw [GridResidual,exercise_7_25_delta,if_neg e,(exercise_7_25_deriv H L A).1.deriv,
    H.2.2.2 i L x ⟨A.1,A.2.le⟩]
noncomputable abbrev OffGridResidual := @exercise_7_25_error

theorem exercise_7_25_riemann (C : ContinuousOn F (J ×ˢ univ))
    (B : ∀ t ∈ J, ∀ y, |F (t,y)| ≤ M) (H : EulerData F c M n v) :
    (∀ t ∈ J, |GridResidual F c n v t| ≤ 2*M) ∧
    RiemannIntegrable (GridResidual F c n v) 0 1 := by
  have D (t) (ht : t ∈ J) : |GridResidual F c n v t| ≤ 2*M := by
    unfold GridResidual exercise_7_25_delta
    split
    · have P := (norm_nonneg _).trans (H.2.1 t)
      simpa using (show 0 ≤ 2*M by positivity)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (H.2.1 t) (B t ht _))
  refine ⟨D,theorem_6_10 zero_le_one (monotone_id.monotoneOn _) ⟨2*M,D⟩ (EulerNodes n)
    (fun t ht e => ?_) (fun _ _ _ => continuousWithinAt_id)⟩
  obtain ⟨i,L,A⟩ := helper_interior ht e
  have P := (exercise_7_25_deriv H L A).1.continuousAt
  have V : ContinuousAt v t := continuousAt_const.congr (by
    filter_upwards [Ioo_mem_nhds A.1 A.2] with z hz
    exact (H.2.2.2 i L z ⟨hz.1,hz.2.le⟩).symm)
  have Q : ContinuousWithinAt (fun z => F (z,EulerPath c v z)) J t :=
    (C (t,EulerPath c v t) ⟨ht,mem_univ _⟩).comp
      (f := fun z => (z,EulerPath c v z)) (continuousWithinAt_id.prodMk P.continuousWithinAt)
      (fun z hz => ⟨hz,mem_univ _⟩)
  apply (V.continuousWithinAt.sub Q).congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((EulerNodes n).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show t ∈ (↑(EulerNodes n) : Set ℝ)ᶜ from e))] with z hz
    exact if_neg (show z ∉ EulerNodes n from hz)
  · exact if_neg e
noncomputable abbrev GridResidualRiemann := @exercise_7_25_riemann

theorem exercise_7_25_equation (F : ℝ × ℝ → ℝ) (c : ℝ) (n : ℕ) (v : ℝ → ℝ) (x : ℝ) :
    EulerPath c v x = c + ∫ t in (0:ℝ)..x, F (t,EulerPath c v t) + GridResidual F c n v t := by
  unfold EulerPath helper_path
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(EulerNodes n).finite_toSet.countable.ae_notMem volume] with t ht _
  simp [GridResidual,exercise_7_25_delta,show t ∉ EulerNodes n from ht,EulerPath,helper_path]
noncomputable abbrev PolygonIntegralEquation := @exercise_7_25_equation

theorem exercise_7_25_zero (C : ContinuousOn F (J ×ˢ univ))
    {u : ℕ → ℝ → ℝ} (H : ∀ n, EulerData F c M n (u n)) :
    TendstoUniformlyOn (fun n => GridResidual F c n (u n)) (fun _ => 0) atTop J := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (exercise_7_25_residual C H) ε he] with n hn t ht
  unfold GridResidual exercise_7_25_delta
  split
  · simpa using he
  exact hn t ht
noncomputable abbrev GridResidualUniformLimit := @exercise_7_25_zero
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
