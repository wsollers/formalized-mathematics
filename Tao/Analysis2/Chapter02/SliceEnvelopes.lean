import Tao.Analysis2.Chapter02.Arithmetic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-! Exercise 2.2.9. The centered upper and lower limits (PDF 42–43). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Filter Topology
open scoped Classical

def p043_l14 (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨅ r > (0 : ℝ), ⨆ y : ℝ, ⨆ _ : |y - x| < r, (f y : EReal)
abbrev UpperAt := p043_l14

def p043_l16 (f : ℝ → ℝ) (x : ℝ) : EReal :=
  ⨆ r > (0 : ℝ), ⨅ y : ℝ, ⨅ _ : |y - x| < r, (f y : EReal)
abbrev LowerAt := p043_l16

theorem upperAt_eq (f : ℝ → ℝ) (x : ℝ) :
    UpperAt f x = limsup (fun y => (f y : EReal)) (𝓝 x) := by
  rw [Metric.nhds_basis_ball.limsup_eq_iInf_iSup]
  simp only [UpperAt, p043_l14, Metric.mem_ball, Real.dist_eq]

theorem lowerAt_eq (f : ℝ → ℝ) (x : ℝ) :
    LowerAt f x = liminf (fun y => (f y : EReal)) (𝓝 x) := by
  rw [Metric.nhds_basis_ball.liminf_eq_iSup_iInf]
  simp only [LowerAt, p043_l16, Metric.mem_ball, Real.dist_eq]

variable {a b L : ℝ} {F : Coordinates 2 → ℝ}

theorem planeLimit (h : ContinuousAtIn euclideanDistance RealDistance F ![a,b]) :
    Tendsto (fun p : ℝ × ℝ => F ![p.1,p.2]) (𝓝 a ×ˢ 𝓝 b) (𝓝 (F ![a,b])) := by
  rw [← nhds_prod_eq]
  have hp := (lemma_2_2_1_a (distLaws (ℝ × ℝ)) Prod.fst Prod.snd (a,b)).mp
    ⟨continuousAtBridge.mpr continuous_fst.continuousAt,
      continuousAtBridge.mpr continuous_snd.continuousAt⟩
  exact continuousAtBridge.mp (corollary_2_1_7_a (distLaws (ℝ × ℝ))
    (example_1_1_6 _) example_1_1_4 hp h)

theorem sliceEnvelopes {f : ℝ → ℝ → ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝 a ×ˢ 𝓝 b) (𝓝 L)) :
    Tendsto (fun x => UpperAt (f x) b) (𝓝 a) (𝓝 (L : EReal)) ∧
    Tendsto (fun x => LowerAt (f x) b) (𝓝 a) (𝓝 (L : EReal)) := by
  have joint : Tendsto (fun p : ℝ × ℝ => (f p.1 p.2 : EReal))
      (𝓝 a ×ˢ 𝓝 b) (𝓝 (L : EReal)) := (continuous_coe_real_ereal.tendsto _).comp h
  -- The center belongs to every interval in the printed definitions.
  have ordered (x : ℝ) : LowerAt (f x) b ≤ UpperAt (f x) b := by
    unfold LowerAt p043_l16 UpperAt p043_l14
    have center (r : ℝ) (positive : 0 < r) : |b - b| < r := by simpa using positive
    apply le_trans (b := (f x b : EReal))
    · exact iSup₂_le fun r positive =>
        iInf₂_le (f := fun y (_ : |y - b| < r) => (f x y : EReal)) b (center r positive)
    · exact le_iInf₂ fun r positive =>
        le_iSup₂ (f := fun y (_ : |y - b| < r) => (f x y : EReal)) b (center r positive)
  have below : ∀ c : EReal, c < L → ∀ᶠ x in 𝓝 a, c < LowerAt (f x) b := by
    intro c less
    obtain ⟨m, gap, inside⟩ := exists_between less
    filter_upwards [(joint.eventually (lt_mem_nhds inside)).curry] with x neighborhood
    obtain ⟨radius, positive, bound⟩ := Metric.eventually_nhds_iff.mp neighborhood
    unfold LowerAt p043_l16
    refine gap.trans_le (le_iSup₂_of_le radius positive ?_)
    exact le_iInf₂ fun y near => (bound (y := y) (by rwa [Real.dist_eq])).le
  have above : ∀ c : EReal, L < c → ∀ᶠ x in 𝓝 a, UpperAt (f x) b < c := by
    intro c greater
    obtain ⟨m, inside, gap⟩ := exists_between greater
    filter_upwards [(joint.eventually (gt_mem_nhds inside)).curry] with x neighborhood
    obtain ⟨radius, positive, bound⟩ := Metric.eventually_nhds_iff.mp neighborhood
    unfold UpperAt p043_l14
    refine lt_of_le_of_lt (iInf₂_le_of_le radius positive ?_) gap
    exact iSup₂_le fun y near => (bound (y := y) (by rwa [Real.dist_eq])).le
  exact ⟨tendsto_order.mpr ⟨fun c less => (below c less).mono fun x bound =>
      bound.trans_le (ordered x), above⟩,
    tendsto_order.mpr ⟨below, fun c greater => (above c greater).mono fun x bound =>
      (ordered x).trans_lt bound⟩⟩

theorem exercise_2_2_9 (h : ContinuousAtIn euclideanDistance RealDistance F ![a,b]) :
    Tendsto (fun x => UpperAt (fun y => F ![x,y]) b) (𝓝 a) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun y => UpperAt (fun x => F ![x,y]) a) (𝓝 b) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun x => LowerAt (fun y => F ![x,y]) b) (𝓝 a) (𝓝 (F ![a,b] : EReal)) ∧
    Tendsto (fun y => LowerAt (fun x => F ![x,y]) a) (𝓝 b) (𝓝 (F ![a,b] : EReal)) := by
  have vertical := sliceEnvelopes (f := fun x y => F ![x,y]) (planeLimit h)
  have horizontal := sliceEnvelopes (a := b) (b := a) (L := F ![a,b])
    (f := fun y x => F ![x,y]) ((planeLimit h).comp tendsto_prod_swap)
  exact ⟨vertical.1, horizontal.1, vertical.2, horizontal.2⟩

abbrev IteratedUpperLowerLimits := @exercise_2_2_9

end

end Tao.Analysis2.Chapter02
