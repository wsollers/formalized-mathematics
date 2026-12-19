import Trench.IntroductionToRealAnalysis.Chapter08.Products
import Mathlib.Topology.Instances.NNReal.Lemmas

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
open scoped NNReal Uniformity

abbrev Half := C(ℝ≥0,ℝ)
abbrev segment (n : ℕ) := Icc (0:ℝ≥0) n
def restrictTo (f : Half) (n : ℕ) : C(segment n,ℝ) := ⟨_,f.continuous.continuousOn.restrict⟩
def windows (f : Half) (n : ℕ) := restrictTo f (n+1)
def weights (n : ℕ) := (1/2:ℝ)^n
lemma wpos (n : ℕ) : 0 < weights n := by unfold weights; positivity
lemma wsum : Summable weights := summable_geometric_of_lt_one (by norm_num) (by norm_num)
def localDist (f g : Half) := weighted weights (windows f) (windows g)

theorem p544_l56 (f g : Half) (n : ℕ) :
    IsGreatest (range fun x : segment n => |f x|) ‖restrictTo f n‖ ∧
    IsGreatest (range fun x : segment n => |f x-g x|) (dist (restrictTo f n) (restrictTo g n)) := by
  letI : Nonempty (segment n) := ⟨⟨0,le_rfl,by positivity⟩⟩
  rw [dist_eq_norm]
  exact ⟨maxNorm (restrictTo f n),maxNorm (restrictTo f n - restrictTo g n)⟩
abbrev LocalUniformSizes := p544_l56

lemma covers (b : ℝ≥0) : ∃ n : ℕ, b ≤ ((n+1 : ℕ) : ℝ≥0) := by
  obtain ⟨n,h⟩ := exists_nat_gt b
  exact ⟨n,h.le.trans (by exact_mod_cast Nat.le_succ n)⟩

theorem exercise_8_1_18_a : MetricLaws localDist := by
  have h := exercise_8_1_17_a (A := fun i => C(segment (i+1),ℝ)) wpos wsum
  refine ⟨inferInstance,fun _ _ => h.2.1 _ _,?_,fun _ _ => h.2.2.2.1 _ _,
    fun _ _ _ => h.2.2.2.2 _ _ _⟩
  intro f g
  refine (h.2.2.1 (windows f) (windows g)).trans ⟨fun e => ?_,congrArg windows⟩
  ext x
  obtain ⟨n,hn⟩ := covers x
  exact DFunLike.congr_fun (congrFun e n) ⟨x,zero_le _,hn⟩
abbrev GeometricWindowMetric := exercise_8_1_18_a

theorem exercise_8_1_18_b (u : ℕ → Half) (f : Half) :
    Goes localDist u f ↔ ∀ b : ℝ≥0, TendstoUniformlyOn (fun n t => u n t) f atTop (Icc 0 b) := by
  have h := exercise_8_1_17_b (A := fun i => C(segment (i+1),ℝ)) wpos wsum
    (fun n => windows (u n)) (windows f)
  refine h.trans ?_
  constructor
  · intro k b
    obtain ⟨n,hn⟩ := covers b
    have a : TendstoUniformlyOn (fun m t => u m t) f atTop (segment (n+1)) :=
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
        (ContinuousMap.tendsto_iff_tendstoUniformly.mp (k n))
    exact a.mono (Icc_subset_Icc_right hn)
  intro k n
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (k ↑(n+1)))
abbrev UniformConvergenceOnFiniteIntervals := exercise_8_1_18_b

theorem exercise_8_1_18_c : CompleteFor localDist := by
  intro u hu
  have k := (exercise_8_1_17_c (A := fun i => C(segment (i+1),ℝ)) wpos wsum
    (fun m => windows (u m))).mp hu
  have c : CauchySeq u := by
    rw [cauchySeq_iff_tendsto]
    intro V hV
    obtain ⟨K,W,hK,hW,sub⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff V).mp hV
    obtain ⟨b,hb⟩ := hK.bddAbove
    obtain ⟨n,hn⟩ := covers b
    obtain ⟨ε,e,he⟩ := Metric.mem_uniformity_dist.mp hW
    have p := (cauchySeq_iff_tendsto_dist_atTop_0.mp (k n)).eventually (gt_mem_nhds e)
    apply mem_of_superset p
    intro ij hij
    apply sub
    intro x hx
    let z : segment (n+1) := ⟨x,zero_le _,(hb hx).trans hn⟩
    exact he ((ContinuousMap.dist_apply_le_dist (f := windows (u ij.1) n)
      (g := windows (u ij.2) n) z).trans_lt hij)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨f,(exercise_8_1_18_b _ _).mpr fun b =>
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hf _ isCompact_Icc⟩
abbrev HalfLineWindowCompleteness := exercise_8_1_18_c
end Trench.IntroductionToRealAnalysis.Chapter08
