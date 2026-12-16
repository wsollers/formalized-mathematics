import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Rectangle
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Differential

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Chapter05
variable {a b h k : ℝ} {f p q d : ℝ → ℝ → ℝ}

theorem helper_segment_close {x : ℝ} (hx : x ∈ uIcc a (a+h)) :
    dist x a ≤ |h| := by
  simpa [Real.dist_eq, abs_sub_comm a] using Real.dist_left_le_of_mem_uIcc hx
noncomputable abbrev SegmentRadius := @helper_segment_close

theorem theorem_9_41
    (D : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b),
      HasDerivAt (fun t => f t z.2) (p z.1 z.2) z.1 ∧
      HasDerivAt (p z.1) (d z.1 z.2) z.2 ∧ HasDerivAt (f z.1) (q z.1 z.2) z.2)
    (C : ContinuousAt (fun z : ℝ × ℝ => d z.1 z.2) (a,b)) :
    HasDerivAt (fun x => q x b) (d a b) a := by
  rw [preliminaries_9_10, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp
    (D.and (C.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hr)] with h hh hs
  change h ≠ 0 at hh
  have m : |h| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have T := ((preliminaries_9_10 _ _ _).mp (H (show (a+h,b) ∈ Metric.ball (a,b) r by
    simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, m, hr])).1.2.2).sub
    ((preliminaries_9_10 _ _ _).mp D.self_of_nhds.2.2)
  have R := (T.div_const h).dist (tendsto_const_nhds (x := d a b))
  refine lt_of_le_of_lt (le_of_tendsto R ?_) (half_lt_self hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) hr)] with k hk ks
  change k ≠ 0 at hk
  have n : |k| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ks
  have M (x : ℝ) (hx : x ∈ uIcc a (a+h)) (y : ℝ) (hy : y ∈ uIcc b (b+k)) :=
    H (show (x,y) ∈ Metric.ball (a,b) r by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((helper_segment_close hx).trans_lt m) ((helper_segment_close hy).trans_lt n))
  obtain ⟨x,hx,y,hy,E⟩ := theorem_9_40 (f := f) (p := p) (d := d) hh hk
    (fun x hx y hy => ⟨(M x hx y hy).1.1,(M x hx y hy).1.2.1⟩)
  have L : dist (d x y) (d a b) < ε / 2 :=
    (M x (uIoo_subset_uIcc_self hx) y (uIoo_subset_uIcc_self hy)).2
  have F : ((f (a+h) (b+k) - f (a+h) b) / k - (f a (b+k) - f a b) / k) / h =
      d x y := by
    field_simp
    linarith
  exact F.symm ▸ L.le
noncomputable abbrev MixedDerivativeSymmetry := @theorem_9_41

theorem corollary_9_41
    (D : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b),
      HasDerivAt (fun t => f t z.2) (p z.1 z.2) z.1 ∧
      HasDerivAt (p z.1) (d z.1 z.2) z.2 ∧ HasDerivAt (f z.1) (q z.1 z.2) z.2)
    (C : ContinuousAt (fun z : ℝ × ℝ => d z.1 z.2) (a,b))
    {v : ℝ} (h : HasDerivAt (fun x => q x b) v a) : v = d a b :=
  h.unique (theorem_9_41 D C)
noncomputable abbrev ContinuousMixedPartials := @corollary_9_41

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
