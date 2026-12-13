import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Selection
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [MetricSpace X] [CompactSpace X]

theorem theorem_7_24 [MetricSpace Y] {u : ℕ → X → Y} {f : X → Y}
    (C : ∀ n, Continuous (u n)) (T : TendstoUniformly u f atTop) :
    UniformEquicontinuous u := by
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε he
  have p : 0 < ε/3 := by positivity
  obtain ⟨N,H⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp T _ p)
  have V : UniformEquicontinuous (fun i : Fin (N+1) => u i) :=
    uniformEquicontinuous_finite.mpr fun i => CompactSpace.uniformContinuous_of_continuous (C i)
  obtain ⟨δ,q,R⟩ := Metric.uniformEquicontinuous_iff.mp V _ p
  have L := CompactSpace.uniformContinuous_of_continuous
    (T.continuous (Eventually.of_forall C).frequently)
  obtain ⟨η,r,S⟩ := Metric.uniformContinuous_iff.mp L _ p
  refine ⟨min δ η,lt_min q r,fun x y h i => ?_⟩
  rcases le_total i N with l|l
  · exact (R x y (lt_min_iff.mp h).1 ⟨i,Nat.lt_succ_of_le l⟩).trans (by linarith)
  have W := S (lt_min_iff.mp h).2
  linarith [H i l x,H i l y,dist_triangle_left (u i x) (u i y) (f x),
    dist_triangle (f x) (f y) (u i y)]
noncomputable abbrev EquicontinuityFromUniformLimit := @theorem_7_24

variable [NormedAddCommGroup Y]

theorem theorem_7_25_bound {ι : Type*} {u : ι → X → Y}
    (B : ∀ x, ∃ M : ℝ, ∀ i, ‖u i x‖ < M) (E : UniformEquicontinuous u) :
    ∃ M : ℝ, ∀ i x, ‖u i x‖ < M := by
  choose M H using B
  obtain ⟨δ,p,R⟩ := Metric.uniformEquicontinuous_iff.mp E 1 zero_lt_one
  obtain ⟨s,_,F,Q⟩ := finite_cover_balls_of_compact (show IsCompact (univ : Set X) from isCompact_univ) p
  obtain ⟨K,L⟩ := (F.image M).bddAbove
  refine ⟨1+K,fun i x => ?_⟩
  obtain ⟨y,h⟩ := mem_iUnion.mp (Q (mem_univ x))
  obtain ⟨hy,hx⟩ := mem_iUnion.mp h
  have A := R x y hx i
  rw [dist_eq_norm] at A
  exact (norm_le_norm_sub_add _ (u i y)).trans_lt (add_lt_add A ((H y i).trans_le
    (L (mem_image_of_mem _ hy))))
noncomputable abbrev EquicontinuityGivesCommonBound := @theorem_7_25_bound

theorem theorem_7_25 [ProperSpace Y] {u : ℕ → X → Y}
    (B : PointwiseBounded u) (E : UniformEquicontinuous u) :
    UniformlyBoundedSequence u ∧ ∃ (k : ℕ → ℕ) (f : X → Y),
      StrictMono k ∧ TendstoUniformly (fun n => u (k n)) f atTop := by
  obtain ⟨M,H⟩ := theorem_7_25_bound B E
  have C (n : ℕ) : Continuous (u n) := E.equicontinuous.continuous n
  let v := fun n => BoundedContinuousFunction.mkOfCompact (⟨u n,C n⟩ : C(X,Y))
  have R : UniformEquicontinuous (fun f : range v => (f.val : X → Y)) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε he
    obtain ⟨δ,p,A⟩ := Metric.uniformEquicontinuous_iff.mp E ε he
    refine ⟨δ,p,fun x y h f => ?_⟩
    rcases f with ⟨_,n,rfl⟩
    exact A x y h n
  have K := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:Y) M)
    (range v) (by
      rintro _ x ⟨n,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (H n x).le) R.equicontinuous
  obtain ⟨f,_,k,h,T⟩ := K.tendsto_subseq (x := v) (fun n => subset_closure (mem_range_self n))
  exact ⟨⟨M,H⟩,k,f,h,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp T⟩
noncomputable abbrev ArzelaAscoli := @theorem_7_25

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
