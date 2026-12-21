import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Wilansky.TopologyForAnalysis.Chapter12.Duality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology

def finiteTailSpace : Submodule ℝ (Chapter10.SummableSpace ℕ) where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y vanishesX vanishesY
    filter_upwards [vanishesX,vanishesY] with n zeroX zeroY
    simp [zeroX,zeroY]
  smul_mem' := by
    intro a x vanishes
    filter_upwards [vanishes] with n zero
    simp [zero]

private def basisPoint (n : ℕ) : finiteTailSpace :=
  ⟨lp.single 1 n 1,by
    filter_upwards [eventually_gt_atTop n] with k large
    exact lp.single_apply_ne _ _ _ large.ne'⟩

private def coordinateTest (n : ℕ) : StrongDual ℝ finiteTailSpace :=
  let coordinate : finiteTailSpace →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.val n
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  coordinate.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_apply_le_norm one_ne_zero x.val n)

theorem problem_12_4_201_b : ¬ Chapter08.Hemicompact (WeakDual ℝ finiteTailSpace) := by
  rintro ⟨family,countable,valid,dominates⟩
  obtain ⟨first,belongs,_⟩ := dominates ∅ ⟨isClosed_empty,isCompact_empty⟩
  obtain ⟨K,enumerates⟩ := countable.exists_eq_range ⟨first,belongs⟩
  subst family
  have upper (n : ℕ) : ∃ b : ℝ, ∀ f ∈ K n, f (basisPoint n) < b := by
    obtain ⟨M,bound⟩ := ((valid (mem_range_self n)).2.image
      (WeakDual.eval_continuous (𝕜 := ℝ) (basisPoint n))).bddAbove
    exact ⟨M+1,fun f member => (bound (mem_image_of_mem _ member)).trans_lt
      (lt_add_one _)⟩
  choose b bound using upper
  let spike (n : ℕ) := StrongDual.toWeakDual (b n • coordinateTest n)
  have limit : Tendsto spike atTop (𝓝 0) := by
    apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
    intro x
    change Tendsto (fun n => b n * x.val n) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [x.property] with n zero
    rw [zero,mul_zero]
  have compact := limit.isCompact_insert_range
  obtain ⟨_,⟨n,rfl⟩,covers⟩ := dominates _ ⟨compact.isClosed,compact⟩
  have impossible := bound n (spike n) (covers (mem_insert_of_mem _ (mem_range_self n)))
  change b n * (lp.single 1 n (1 : ℝ) : Chapter10.SummableSpace ℕ) n < b n at impossible
  simp [lp.single_apply_self] at impossible
abbrev WeakDualOfFiniteSupportNormedSpaceIsNotHemicompact := problem_12_4_201_b -- 297:13-14 Tendsto.isCompact_insert_range

end Wilansky.TopologyForAnalysis.Chapter12
