import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Circles
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Bornology
open scoped Topology

def level (n : ℕ) : ℝ := 1 + 1/((n:ℝ)+1)
def levels := insert 1 (range level)
def layers := ball (0:ℂ) 3 \ ((fun z : ℂ => ‖z‖) ⁻¹' levels)

lemma levelLimit : Tendsto level atTop (𝓝 1) := by
  unfold level
  simpa using (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma levelDecreases : StrictAnti level := by
  intro n m h
  unfold level
  linarith [one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < n+1)
    (by exact_mod_cast Nat.succ_lt_succ h : (n:ℝ)+1 < (m:ℝ)+1)]

lemma levelBounds {x : ℝ} (h : x ∈ levels) : 1 ≤ x ∧ x < 3 := by
  rcases h with rfl|⟨n,rfl⟩
  · norm_num
  exact ⟨le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/((n:ℝ)+1)),
    (levelDecreases.antitone (Nat.zero_le n)).trans_lt (by norm_num [level])⟩

lemma layersOpen : IsOpen layers :=
  isOpen_ball.sdiff (levelLimit.isCompact_insert_range.isClosed.preimage continuous_norm)

lemma layersClosure : closure layers = closedBall (0:ℂ) 3 := by
  have k : levels.Countable := (countable_range level).insert _
  refine Subset.antisymm ((closure_mono (show layers ⊆ ball (0:ℂ) 3 from sdiff_subset)).trans
    closure_ball_subset_closedBall) ?_
  rw [← closure_ball _ (by norm_num : (3:ℝ) ≠ 0)]
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  by_cases j : ‖z‖ ∈ levels
  · have p := zero_lt_one.trans_le (levelBounds j).1
    let f := fun t : ℝ => (t/‖z‖) • z
    have c : Continuous f := by unfold f; fun_prop
    have e : f ‖z‖ = z := by simp [f,p.ne']
    apply mem_closure_iff_nhds.mpr
    intro W h
    have m : f ⁻¹' (W ∩ ball (0:ℂ) 3) ∈ 𝓝 ‖z‖ :=
      (c.tendsto _).eventually (by rw [e]; exact inter_mem h (isOpen_ball.mem_nhds hz))
    obtain ⟨t,b,r,u,v⟩ := (k.dense_compl ℝ).inter_nhds_nonempty (inter_mem (lt_mem_nhds p) m)
    have q : ‖f t‖ = t := by
      unfold f
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg
        (le_of_lt (show 0 < t from r)) p.le),div_mul_cancel₀ _ p.ne']
    exact ⟨f t,u,v,by simpa only [mem_preimage,q,mem_compl_iff] using b⟩
  exact subset_closure ⟨hz,j⟩

lemma layersBoundary : frontier layers = ⋃ r ∈ insert 3 levels, sphere (0:ℂ) r := by
  rw [frontier,layersOpen.interior_eq,layersClosure]
  ext z
  simp only [layers,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,mem_preimage,
    mem_iUnion,mem_sphere,exists_prop,exists_eq_right,mem_insert_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨_,h.eq_or_lt.imp_right (fun e => by_contra fun n => k ⟨e,n⟩),rfl⟩
  rintro ⟨i,hi,rfl⟩
  rcases hi with e|e
  · simp [e]
  exact ⟨(levelBounds e).2.le,fun j => j.2 e⟩

lemma layersComponents {W : Set ℂ} (h : W ∈ 𝓝 (1:ℂ)) :
    (connectedComponentIn (W \ frontier layers) '' (W \ frontier layers)).Infinite := by
  have k : levels.Countable := (countable_range level).insert _
  choose u m s using fun n => (k.dense_compl ℝ).exists_between
    (levelDecreases (Nat.lt_succ_self n))
  have p (n) : 0 < u n := lt_trans (by unfold level; positivity) (s n).1
  have t : Tendsto u atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (levelLimit.comp (tendsto_add_atTop_nat 1)) levelLimit
    (fun n => (s n).1.le) (fun n => (s n).2.le)
  let S := W \ frontier layers
  let x := fun n => (u n:ℂ)
  have d (n) : ‖x n‖ = u n := by simp [x,abs_of_pos (p n)]
  have T : Tendsto x atTop (𝓝 1) := by simpa [x] using! continuous_ofReal.continuousAt.tendsto.comp t
  obtain ⟨N,H⟩ := eventually_atTop.1 (T.eventually h)
  have X (n) (a : N ≤ n) : x n ∈ S := by
    refine ⟨H n a,?_⟩
    rw [layersBoundary]
    rintro b
    obtain ⟨r,c,y⟩ := mem_iUnion₂.mp b
    have e : u n = r := by simpa [mem_sphere,d] using y
    rcases c with rfl|c
    · exact ((s n).2.trans (levelBounds (mem_insert_of_mem 1
        (mem_range_self n) : level n ∈ levels)).2).ne e
    exact m n (e.symm ▸ c)
  have sep (n j) (a : N ≤ n) (b : N ≤ j) (l : n < j) :
      connectedComponentIn S (x n) ≠ connectedComponentIn S (x j) := by
    intro e
    have y := mem_connectedComponentIn (X n a)
    rw [e] at y
    have w : level (n+1) ∈ Icc ‖x j‖ ‖x n‖ := by
      rw [d,d]
      exact ⟨(s j).2.le.trans (levelDecreases.antitone l),(s n).1.le⟩
    obtain ⟨z,hz,q⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (X j b)) y continuous_norm.continuousOn w
    apply (connectedComponentIn_subset _ _ hz).2
    rw [layersBoundary]
    exact mem_iUnion₂.mpr ⟨level (n+1),mem_insert_of_mem 3 (mem_insert_of_mem 1
      (mem_range_self _)),by simpa [mem_sphere] using q⟩
  apply Set.Infinite.mono (s := range (fun n : ℕ => connectedComponentIn S (x (N+n))))
  · rintro _ ⟨n,rfl⟩; exact mem_image_of_mem _ (X _ (by omega))
  apply infinite_range_of_injective
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (sep (N+i) (N+j) (by omega) (by omega) (by omega) e).elim
  · exact l
  exact (sep (N+j) (N+i) (by omega) (by omega) (by omega) e.symm).elim

theorem exercise_4_7_4 : IsOpen layers ∧ IsBounded layers ∧
    (insert 3 levels).Infinite ∧ (∀ r ∈ insert 3 levels, JordanTrace (sphere 0 r)) ∧
    (∀ r s : ℝ, r ≠ s → Disjoint (sphere (0:ℂ) r) (sphere 0 s)) ∧
    frontier layers = ⋃ r ∈ insert 3 levels, sphere (0:ℂ) r ∧
    (1:ℂ) ∈ frontier layers ∧ ¬ PiecewiseBoundary layers ∧
    ∀ W ∈ 𝓝 (1:ℂ),
      (connectedComponentIn (W \ frontier layers) '' (W \ frontier layers)).Infinite := by
  have x : (1:ℂ) ∈ frontier layers :=
    layersBoundary.symm ▸ mem_iUnion₂.mpr ⟨1,mem_insert_of_mem 3 (mem_insert _ _),by simp [mem_sphere]⟩
  refine ⟨layersOpen,isBounded_ball.subset sdiff_subset,?_,?_,?_,layersBoundary,x,?_,
    fun _ => layersComponents⟩
  · exact (infinite_range_of_injective levelDecreases.injective).mono
      fun _ h => mem_insert_of_mem 3 (mem_insert_of_mem 1 h)
  · rintro r (rfl|e)
    · exact circleJordan (by norm_num)
    exact circleJordan (zero_lt_one.trans_le (levelBounds e).1)
  · exact fun r s n => disjoint_left.mpr fun _ i j =>
      n ((mem_sphere.mp i).symm.trans (mem_sphere.mp j))
  · intro g
    have k := g.2.2.2 x
    rw [layersClosure] at k
    exact (closure_minimal (compl_subset_compl.mpr ball_subset_closedBall)
      isOpen_ball.isClosed_compl k) (by norm_num [mem_ball])
abbrev InfinitelyLayeredDisc := exercise_4_7_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
