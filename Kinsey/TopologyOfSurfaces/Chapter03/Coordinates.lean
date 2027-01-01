import Kinsey.TopologyOfSurfaces.Chapter03.Compactness
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Metric Filter Topology
open scoped lp
noncomputable section

abbrev p050_l27 := {x : ℓ²(ℕ, ℝ) // {i | x i ≠ 0}.Finite}
abbrev FiniteCoordinates := p050_l27

theorem p050_l27_model (x : ℕ → ℝ) :
    {i | x i ≠ 0}.Finite ↔ ∃ y : FiniteCoordinates, ∀ i, y.val i = x i := by
  constructor
  · intro hx
    have h : Memℓp x 2 := (memℓp_zero hx).of_exponent_ge (by norm_num)
    exact ⟨⟨⟨x,h⟩,hx⟩,fun _ => rfl⟩
  · rintro ⟨y,hy⟩
    rw [← funext hy]
    exact y.property
abbrev AllFinitelySupportedSequences := p050_l27_model

def p050_l31 (x y : FiniteCoordinates) := Real.sqrt (∑' i, (x.val i - y.val i) ^ 2)
abbrev CoordinateDistance := p050_l31

theorem exercise_3_17 (x y z : FiniteCoordinates) :
    p050_l31 x y = dist x y ∧ 0 ≤ p050_l31 x y ∧ (p050_l31 x y = 0 ↔ x = y) ∧
    p050_l31 x y = p050_l31 y x ∧ p050_l31 x z ≤ p050_l31 x y + p050_l31 y z := by
  have eq (a b : FiniteCoordinates) : p050_l31 a b = dist a b := by
    change _ = dist a.val b.val
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (a.val - b.val)),
      ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    simp only [p050_l31, real_inner_self_eq_norm_sq, lp.coeFn_sub, Pi.sub_apply,
      Real.norm_eq_abs, sq_abs]
  refine ⟨eq x y,?_⟩
  simp only [eq]
  exact ⟨dist_nonneg,dist_eq_zero,dist_comm x y,dist_triangle x y z⟩
abbrev SquareSumIsMetric := exercise_3_17

def p050_l34 (i : ℕ) : FiniteCoordinates :=
  ⟨lp.single 2 i 1, by
    apply (finite_singleton i).subset
    intro j hj
    by_contra hn
    exact hj (lp.single_apply_ne _ _ _ hn)⟩
abbrev CoordinateVector := p050_l34

def axes := range p050_l34

theorem p051_l02 {i j : ℕ} (h : i ≠ j) : dist (p050_l34 i) (p050_l34 j) = Real.sqrt 2 := by
  change dist (lp.single 2 i (1 : ℝ) : ℓ²(ℕ, ℝ)) (lp.single 2 j 1) = _
  have hz : inner ℝ (lp.single 2 i (1 : ℝ) : ℓ²(ℕ, ℝ)) (lp.single 2 j 1) = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]
  rw [dist_eq_norm, norm_sub_eq_sqrt_iff_real_inner_eq_zero.mpr hz]
  norm_num [lp.norm_single (p := 2) (by norm_num)]
abbrev DistinctAxesEquidistant := @p051_l02

theorem exercise_3_18 : Bornology.IsBounded axes := by
  apply (Metric.isBounded_iff_subset_closedBall (p050_l34 0)).mpr
  refine ⟨Real.sqrt 2, ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [mem_closedBall]
  by_cases hi : i = 0
  · rw [hi, dist_self]
    exact Real.sqrt_nonneg _
  · exact (p051_l02 hi).le
abbrev BoundedCoordinateVectors := exercise_3_18

private lemma unique_near {x : FiniteCoordinates} {i j : ℕ}
    (hi : dist x (p050_l34 i) < 1/2) (hj : dist x (p050_l34 j) < 1/2) : i = j := by
  by_contra hn
  have t := dist_triangle (p050_l34 i) x (p050_l34 j)
  rw [p051_l02 hn, dist_comm _ x] at t
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem exercise_3_19 : IsOpen axesᶜ ∧ IsClosed axes := by
  suffices h : IsClosed axes from ⟨h.isOpen_compl,h⟩
  apply isClosed_of_closure_subset
  intro x hx
  have h := Metric.mem_closure_iff.mp hx
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := h (1/2) (by norm_num)
  refine ⟨i,?_⟩
  by_contra hne
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := h (dist x (p050_l34 i)) (dist_pos.mpr (Ne.symm hne))
  have hij := unique_near hi (hj.trans hi)
  exact hj.ne (by rw [hij])
abbrev ClosedCoordinateVectors := exercise_3_19

-- The subset of coordinate vectors, not the whole space: added because of Errata Kinsey-032.
theorem p051_l27_corrected : ∀ x, ¬ MapClusterPt x atTop p050_l34 := by
  intro x h
  have hf := frequently_atTop'.mp (mapClusterPt_iff_frequently.mp h
    (ball x (1/2)) (ball_mem_nhds _ (by norm_num)))
  obtain ⟨i,_,hi⟩ := hf 0
  obtain ⟨j,hj,hj'⟩ := hf i
  rw [mem_ball,dist_comm] at hi hj'
  exact hj.ne (unique_near hi hj')
abbrev UnitSequenceHasNoCluster := p051_l27_corrected

theorem exercise_3_20 : ¬ IsCompact axes := by
  intro h
  obtain ⟨x,_,hx⟩ := h.exists_mapClusterPt (f := atTop) (u := p050_l34)
    (tendsto_principal.mpr (Eventually.of_forall fun i => mem_range_self i))
  exact p051_l27_corrected x hx
abbrev ClosedBoundedButNotCompact := exercise_3_20

theorem p051_l27_counterexample : ¬ Bornology.IsBounded (univ : Set FiniteCoordinates) := by
  let o : FiniteCoordinates := ⟨0,by simp⟩
  intro h
  obtain ⟨r,hr⟩ := h.subset_ball o
  let y : FiniteCoordinates := ⟨lp.single 2 0 r,by
    refine (finite_singleton 0).subset ?_
    intro j hj
    by_contra hn
    exact hj (lp.single_apply_ne _ _ _ hn)⟩
  have k := mem_ball.mp (hr (mem_univ y))
  change dist (lp.single 2 0 r : ℓ²(ℕ, ℝ)) 0 < r at k
  rw [dist_zero_right,lp.norm_single (by norm_num),Real.norm_eq_abs] at k
  exact k.not_ge (le_abs_self r)
abbrev CoordinateAmbientUnbounded := p051_l27_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter03
