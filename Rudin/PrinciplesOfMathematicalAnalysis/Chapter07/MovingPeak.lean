import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Selection
import Mathlib.Topology.MetricSpace.Equicontinuity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

theorem uniform_boundedness [NormedAddCommGroup Y] {u : ℕ → X → Y} {f : X → Y}
    (H : ∀ n, ∃ M : ℝ, ∀ x, ‖u n x‖ < M) (T : TendstoUniformly u f atTop) :
    UniformlyBoundedSequence u := by
  choose M B using H
  obtain ⟨N,R⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp T 1 zero_lt_one)
  obtain ⟨K,L⟩ := ((finite_Iic N).image M).bddAbove
  refine ⟨K+2,fun n x => ?_⟩
  have Q (i : ℕ) (hi : i ≤ N) := (B i x).trans_le (L (mem_image_of_mem _ hi))
  rcases le_total n N with h|h
  · linarith [Q n h]
  have W := dist_triangle_left (u n x) (u N x) (f x)
  have P : dist (u n x) (u N x) < 2 := by linarith [R n h x,R N le_rfl x]
  rw [dist_eq_norm] at P
  linarith [norm_le_norm_sub_add (u n x) (u N x),Q N le_rfl]
noncomputable abbrev UniformBoundednessDiscussion := @uniform_boundedness

def example_7_21_peak (n : ℕ) (x : ℝ) := x^2/(x^2+(1-n*x)^2)
noncomputable abbrev PeakFunction := @example_7_21_peak

theorem example_7_21 :
    (∀ n x, |PeakFunction n x| ≤ 1) ∧
    PointwiseLimit PeakFunction (fun _ => 0) (Icc 0 1) ∧
    (∀ n : ℕ, 0 < n → PeakFunction n (1/n) = 1) ∧
    ∀ k : ℕ → ℕ, StrictMono k → ¬∃ f, TendstoUniformlyOn
      (fun n => PeakFunction (k n)) f atTop (Icc 0 1) := by
  have P : PointwiseLimit PeakFunction (fun _ => 0) (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|p
    · simp [← e,PeakFunction,example_7_21_peak]
    have T := tendsto_natCast_atTop_atTop.atTop_mul_const p
    have U : Tendsto (fun n : ℕ => (n:ℝ)*x-1) atTop atTop :=
      tendsto_atTop.2 fun b => (T.eventually (eventually_ge_atTop (b+1))).mono fun n hn => by linarith
    have V := U.atTop_mul_atTop₀ U
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => by nlinarith [sq_nonneg x]) V)
  have R (n : ℕ) (hn : 0 < n) : PeakFunction n (1/n) = 1 := by
    unfold PeakFunction example_7_21_peak
    rw [mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),sub_self,zero_pow (by decide : 2 ≠ 0),
      add_zero,div_self (by positivity)]
  refine ⟨fun n x => ?_,P,R,?_⟩
  · unfold PeakFunction example_7_21_peak
    rw [abs_of_nonneg (by positivity : 0 ≤ x^2/(x^2+(1-n*x)^2))]
    by_cases h : x = 0
    · simp [h]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  rintro k h ⟨f,F⟩
  obtain ⟨n,H,p⟩ := ((Metric.tendstoUniformlyOn_iff.mp F 1 zero_lt_one).and
    (h.tendsto_atTop.eventually (eventually_gt_atTop 0))).exists
  have A : 1/(k n:ℝ) ∈ Icc 0 1 := ⟨by positivity,one_div_le_one_div_of_le
    (by norm_num : (0:ℝ)<1) (by exact_mod_cast p) |>.trans (by norm_num)⟩
  have E := tendsto_nhds_unique (F.tendsto_at A) ((P _ A).comp h.tendsto_atTop)
  have L := H _ A
  rw [E,R _ p] at L
  norm_num [Real.dist_eq] at L
noncomputable abbrev MovingPeak := @example_7_21

theorem definition_7_22 [MetricSpace X] [MetricSpace Y] {ι : Type*} {u : ι → X → Y} :
    UniformEquicontinuous u ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y,
      dist x y < δ → ∀ i, dist (u i x) (u i y) < ε :=
  Metric.uniformEquicontinuous_iff
noncomputable abbrev EquicontinuousFamily := @definition_7_22

theorem definition_7_22_single [MetricSpace X] [MetricSpace Y] {ι : Type*} {u : ι → X → Y}
    (H : UniformEquicontinuous u) (i : ι) : UniformContinuous (u i) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  obtain ⟨δ,p,R⟩ := definition_7_22.mp H ε he
  exact ⟨δ,p,fun {x y} h => R x y h i⟩
noncomputable abbrev IndividualUniformContinuity := @definition_7_22_single

theorem definition_7_22_peak :
    ¬UniformEquicontinuous (fun n (t : Icc (0:ℝ) 1) => PeakFunction n t) := by
  intro H
  obtain ⟨δ,p,R⟩ := definition_7_22.mp H 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt p
  let x : Icc (0:ℝ) 1 := ⟨1/((n:ℝ)+1),by
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩⟩
  have T := R x ⟨0,by simp⟩ (by simpa [x,Subtype.dist_eq,Real.dist_eq,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] using hn) (n+1)
  have E : PeakFunction (n+1) x = 1 := by simpa [x] using example_7_21.2.2.1 (n+1) (by omega)
  rw [E] at T
  norm_num [PeakFunction,example_7_21_peak,Real.dist_eq] at T
noncomputable abbrev MovingPeaksNotEquicontinuous := @definition_7_22_peak

theorem theorem_7_23 [Countable X] [NormedAddCommGroup Y] [ProperSpace Y]
    {u : ℕ → X → Y} (H : PointwiseBounded u) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ x, ∃ y, Tendsto (fun n => u (k n) x) atTop (𝓝 y) := by
  simpa using countable_restriction H (countable_univ (α := X))
noncomputable abbrev CountableSelection := @theorem_7_23

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
