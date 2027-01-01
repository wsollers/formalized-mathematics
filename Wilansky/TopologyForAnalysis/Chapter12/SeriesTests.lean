import Wilansky.TopologyForAnalysis.Chapter12.WeakClosure
import Wilansky.TopologyForAnalysis.Chapter12.OpenImages
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Filter Set Topology

theorem problem_12_4_120_counterexample :
    ∃ (A : ℕ → ℕ → ℝ) (a x : ℕ → ℝ) (t b : ℝ),
      (∀ k, Tendsto (fun n => A n k) atTop (𝓝 (a k))) ∧
      (∀ n, Summable fun k => |A n k|) ∧
      Tendsto (fun n => ∑' k, A n k) atTop (𝓝 t) ∧
      BddAbove (range fun n => ∑' k, |A n k|) ∧ Tendsto x atTop (𝓝 b) ∧
      ¬ Tendsto (fun n => ∑' k, A n k * x k) atTop (𝓝 (t*b + ∑' k, a k*x k)) := by
  let row (k : ℕ) : ℝ := if k = 0 then 1 else 0
  have mass : ∑' k, row k = 1 := by simp [row]
  have positive (k : ℕ) : |row k| = row k := abs_of_nonneg (by unfold row; split <;> norm_num)
  refine ⟨fun _ => row,row,fun _ => 1,1,1,fun _ => tendsto_const_nhds,fun _ => ?_,
    by simpa only [mass] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))),
    ?_,tendsto_const_nhds,?_⟩
  · simp only [positive,row]
    exact summable_of_ne_finset_zero (s := {0}) fun k absent => if_neg (by simpa using absent)
  · exact ⟨1,by rintro _ ⟨n,rfl⟩; simp only [positive,mass,le_refl]⟩
  intro limit
  simp only [mul_one,mass] at limit
  have impossible : (1 : ℝ) = 1 + 1 := tendsto_nhds_unique tendsto_const_nhds limit
  norm_num at impossible
abbrev SingleColumnMatrixRefutesUncenteredLimit := problem_12_4_120_counterexample -- 296:39-50

-- The limit is subtracted in the sum over the columns because of Errata Wilansky-079.
theorem problem_12_4_120_corrected (A : ℕ → ℕ → ℝ) (a x : ℕ → ℝ) (t b : ℝ)
    (columns : ∀ k, Tendsto (fun n => A n k) atTop (𝓝 (a k)))
    (rows : ∀ n, Summable fun k => |A n k|)
    (mass : Tendsto (fun n => ∑' k, A n k) atTop (𝓝 t))
    (variation : BddAbove (range fun n => ∑' k, |A n k|))
    (limit : Tendsto x atTop (𝓝 b)) :
    Summable (fun k => |a k|) ∧
    Tendsto (fun n => ∑' k, A n k * x k) atTop (𝓝 (t*b + ∑' k, a k*(x k-b))) := by
  obtain ⟨M,bound⟩ := variation
  have controls (n : ℕ) : ∑' k, |A n k| ≤ M := bound (mem_range_self n)
  have nonnegative := (tsum_nonneg (fun k => abs_nonneg (A 0 k))).trans (controls 0)
  have finiteBound (s : Finset ℕ) : ∑ k ∈ s, |a k| ≤ M := by
    apply le_of_tendsto (tendsto_finsetSum s fun k _ => (columns k).abs)
    exact Eventually.of_forall fun n =>
      ((rows n).sum_le_tsum s (fun _ _ => abs_nonneg _)).trans (controls n)
  have absolute : Summable fun k => |a k| :=
    summable_of_sum_le (fun _ => abs_nonneg _) finiteBound
  have total : ∑' k, |a k| ≤ M := absolute.tsum_le_of_sum_le finiteBound
  obtain ⟨C,upper⟩ := (limit.sub_const b).norm.bddAbove_range
  have centered : Summable fun k => a k * (x k-b) := by
    apply (absolute.mul_right C).of_norm_bounded
    intro k
    rw [norm_mul,Real.norm_eq_abs (a k)]
    exact mul_le_mul_of_nonneg_left (upper (mem_range_self k)) (abs_nonneg _)
  let error (n k : ℕ) := (A n k - a k) * (x k-b)
  have small : Tendsto (fun n => ∑' k, error n k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    let δ := ε / (2*(2*M+1))
    have pos : 0 < δ := by unfold δ; positivity
    obtain ⟨m,tail⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp limit δ pos)
    have headLimit : Tendsto (fun n => ∑ k ∈ Finset.range m, error n k) atTop (𝓝 0) := by
      simpa [error] using tendsto_finsetSum (Finset.range m)
        (fun k _ => ((columns k).sub_const (a k)).mul_const (x k-b))
    filter_upwards [Metric.tendsto_nhds.mp headLimit (ε/2) (half_pos positive)] with n head
    let rest (k : ℕ) := if k < m then 0 else error n k
    let major (k : ℕ) := (|A n k| + |a k|) * δ
    have comparison (k : ℕ) : ‖rest k‖ ≤ major k := by
      unfold rest major
      split
      · rw [norm_zero]; positivity
      next outside =>
        change ‖(A n k - a k) * (x k-b)‖ ≤ _
        rw [norm_mul,Real.norm_eq_abs (A n k-a k)]
        exact mul_le_mul (abs_sub _ _) (by simpa [dist_eq_norm] using
          (tail k (le_of_not_gt outside)).le) (norm_nonneg _) (by positivity)
    have converges : HasSum major (((∑' k, |A n k|) + ∑' k, |a k|) * δ) :=
      ((rows n).hasSum.add absolute.hasSum).mul_right δ
    have remainder := tsum_of_norm_bounded converges comparison
    have identity : (∑' k, error n k) = (∑ k ∈ Finset.range m, error n k) + ∑' k, rest k := by
      let front (k : ℕ) := if k < m then error n k else 0
      have finite : HasSum front (∑ k ∈ Finset.range m, error n k) := by
        have truncated : HasSum front (∑ k ∈ Finset.range m, front k) :=
          hasSum_sum_of_ne_finset_zero (fun k outside => if_neg (mt Finset.mem_range.mpr outside))
        simpa only [show (∑ k ∈ Finset.range m, front k) = ∑ k ∈ Finset.range m, error n k from
          Finset.sum_congr rfl fun k hit => if_pos (Finset.mem_range.mp hit)] using truncated
      have decompose : error n = fun k => front k + rest k := by
        funext k
        simp only [front,rest]
        split <;> simp
      conv_lhs => rw [decompose]
      exact (finite.add (converges.summable.of_norm_bounded comparison).hasSum).tsum_eq
    have margin : (2*M+1)*δ = ε/2 := by
      unfold δ
      have : 0 < 2*M+1 := by positivity
      field_simp
    rw [dist_zero_right] at head
    rw [dist_zero_right,identity]
    apply (norm_add_le _ _).trans_lt
    linarith [mul_le_mul_of_nonneg_right (add_le_add (controls n) total) pos.le]
  refine ⟨absolute,?_⟩
  have expansion (n : ℕ) :
      (∑' k, A n k*x k) = (∑' k, A n k)*b + (∑' k, a k*(x k-b)) + ∑' k, error n k := by
    have ordinary : Summable (A n) :=
      (rows n).of_norm_bounded (fun k => by rw [Real.norm_eq_abs])
    have summable : Summable (error n) := by
      apply (((rows n).add absolute).mul_right C).of_norm_bounded
      intro k
      change ‖(A n k - a k) * (x k-b)‖ ≤ (|A n k| + |a k|) * C
      rw [norm_mul,Real.norm_eq_abs (A n k-a k)]
      exact mul_le_mul (abs_sub _ _) (upper (mem_range_self k)) (norm_nonneg _) (by positivity)
    have decomposition : (fun k => A n k*x k) =
        fun k => A n k*b + a k*(x k-b) + error n k := by
      funext k
      unfold error
      ring
    rw [decomposition]
    exact (((ordinary.hasSum.mul_right b).add centered.hasSum).add summable.hasSum).tsum_eq
  simp_rw [expansion]
  simpa only [add_zero] using
    ((mass.mul_const b).add_const (∑' k, a k*(x k-b))).add small
abbrev CenteredMatrixLimitUnderUniformRowVariation := problem_12_4_120_corrected -- 296:39-50 summable_of_sum_le tsum_of_norm_bounded

theorem problem_12_4_121 (a : ℕ → ℝ)
    (_convergence : ∀ x : ℕ → ℝ, Summable (fun n => |x n|) →
      ∃ b, Tendsto (fun m => ∑ n ∈ Finset.range m, a n*x n) atTop (𝓝 b))
    (x : ℕ → ℝ) (summable : Summable fun n => |x n|) :
    BddAbove (range fun n => |x n|) := by
  refine ⟨∑' n, |x n|,?_⟩
  rintro _ ⟨n,rfl⟩
  simpa using summable.sum_le_tsum {n} (fun _ _ => abs_nonneg _)
abbrev AbsoluteSummabilityBoundsThePrintedSequence := problem_12_4_121 -- 296:52-53

theorem problem_12_4_121_coefficients (a : ℕ → ℝ)
    (convergence : ∀ x : ℕ → ℝ, Summable (fun n => |x n|) →
      ∃ b, Tendsto (fun m => ∑ n ∈ Finset.range m, a n*x n) atTop (𝓝 b)) :
    BddAbove (range fun n => |a n|) := by
  let test (n : ℕ) : StrongDual ℝ (Chapter10.SummableSpace ℕ) :=
    a n • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n
  have pointwise (x : Chapter10.SummableSpace ℕ) : ∃ M, ∀ n, ‖test n x‖ ≤ M := by
    obtain ⟨b,limit⟩ := convergence x ((Chapter10.p218_l09_iff _).mp (lp.memℓp x)).2
    have small : Tendsto (fun n => a n*x n) atTop (𝓝 0) := by
      simpa [Function.comp_def,Finset.sum_range_succ] using
        (limit.comp (tendsto_add_atTop_nat 1)).sub limit
    obtain ⟨M,bound⟩ := small.norm.bddAbove_range
    exact ⟨M,fun n => bound (mem_range_self n)⟩
  obtain ⟨M,bound⟩ := theorem_12_4_4 test pointwise
  refine ⟨M,?_⟩
  rintro _ ⟨n,rfl⟩
  let basis : Chapter10.SummableSpace ℕ := lp.single 1 n 1
  have unit : ‖basis‖ = 1 := by rw [show basis = lp.single 1 n 1 from rfl,
    lp.norm_single zero_lt_one,norm_one]
  have estimate := (test n).le_of_opNorm_le_of_le (bound n) unit.le
  change ‖a n * basis n‖ ≤ M * 1 at estimate
  simpa [basis,lp.single_apply_self,Real.norm_eq_abs] using estimate
abbrev UniformBoundednessAlsoBoundsTheCoefficients := problem_12_4_121_coefficients -- 296:52-53 lp.evalCLM

theorem problem_12_4_122 {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →ₗ[ℝ] F) (onto : Function.Surjective f) : Chapter04.AlmostOpen f := by
  let hom : Multiplicative E →* Multiplicative F := f.toAddMonoidHom.toMultiplicative
  have large : AlmostOpenAtUnit hom := by
    apply problem_12_2_112
    intro U near
    let V : Set E := U
    have nearZero : V ∈ 𝓝 (0 : E) := near
    let scale (n : ℕ) : F ≃ₜ F := Homeomorph.smulOfNeZero ((n : ℝ) + 1) (by positivity)
    have cover : ⋃ n, scale n '' closure (f '' V) = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨x,rfl⟩ := onto y
      have limit : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹ • x) atTop (𝓝 0) := by
        have grows : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
          tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def,zero_smul] using
          (tendsto_inv_atTop_zero.comp grows).smul_const x
      obtain ⟨n,member⟩ := (limit.eventually_mem nearZero).exists
      refine mem_iUnion.mpr ⟨n,_,subset_closure ⟨_,member,rfl⟩,?_⟩
      change ((n : ℝ)+1) • f (((n : ℝ)+1)⁻¹ • x) = f x
      rw [map_smul,smul_inv_smul₀ (by positivity)]
    obtain ⟨n,inside⟩ := nonempty_interior_of_iUnion_of_closed
      (fun n => (scale n).isClosedMap _ isClosed_closure) cover
    rw [← (scale n).image_interior,image_nonempty] at inside
    exact inside
  exact globalAlmostOpen (f := hom) large
abbrev SurjectiveLinearMapsToBanachAreAlmostOpen := @problem_12_4_122 -- 296:54-60

end Wilansky.TopologyForAnalysis.Chapter12
