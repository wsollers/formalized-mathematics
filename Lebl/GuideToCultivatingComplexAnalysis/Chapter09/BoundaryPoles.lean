import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.MittagLeffler

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Chapter05 Chapter08
open scoped Topology
variable {U : Set ℂ}

theorem p219_l74 (o : IsOpen U) :
    ∃ S ⊆ U, sparse U S ∧ ∀ p ∈ frontier U, ∀ ε > 0, (S ∩ ball p ε).Infinite := by
  classical
  obtain ⟨E,e⟩ := lemma_9_2_5 o
  let r := fun n : ℕ => 1/(n+1:ℝ)
  have l : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (n : ℕ) : ∃ T : Set ℂ, T.Finite ∧ T ⊆ U \ E n ∧
      ∀ p ∈ frontier U ∩ closedBall 0 (n:ℝ), ∃ z ∈ T, dist p z < r n := by
    let C := frontier U ∩ closedBall 0 (n:ℝ)
    have k : IsCompact C := (isCompact_closedBall _ _).inter_left isClosed_frontier
    have a (p : C) : ∃ z ∈ U \ E n, dist p.val z < r n := by
      have t : p.val ∉ E n := fun v => p.property.1.2 (o.interior_eq.symm ▸ e.sub n v)
      obtain ⟨z,⟨j,u⟩,v⟩ := mem_closure_iff_nhds.mp p.property.1.1 _
        (inter_mem ((e.compact n).isClosed.isOpen_compl.mem_nhds t)
          (ball_mem_nhds _ (by unfold r; positivity : 0 < r n)))
      exact ⟨z,⟨v,j⟩,by rw [dist_comm]; exact u⟩
    choose z b m using a
    obtain ⟨A,t⟩ := k.elim_finite_subcover (fun p : C => ball (z p) (r n))
      (fun _ => isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,m ⟨p,hp⟩⟩)
    refine ⟨z '' (A : Set C),A.finite_toSet.image _,image_subset_iff.mpr (fun p _ => b p),?_⟩
    intro p hp
    obtain ⟨q,hq,v⟩ := mem_iUnion₂.mp (t hp)
    exact ⟨_,mem_image_of_mem _ hq,v⟩
  choose T a b c using h
  let S := ⋃ n, T n
  have s : S ⊆ U := iUnion_subset fun n => (b n).trans sdiff_subset
  have J : sparse U S := by
    apply sparseOfCompact o
    intro K t k
    obtain ⟨N,j⟩ := e.capture K t k
    apply ((finite_Iio N).biUnion fun i _ => a i).subset
    rintro z ⟨hz,v⟩
    obtain ⟨i,u⟩ := mem_iUnion.mp v
    exact mem_iUnion₂.mpr ⟨i,lt_of_not_ge fun w => (b i u).2 (e.mono w (j hz)),u⟩
  refine ⟨S,s,J,fun p hp ε hε F => ?_⟩
  obtain ⟨N,j⟩ := e.capture _ (inter_subset_left.trans s) F.isCompact
  obtain ⟨M,w⟩ := exists_nat_gt ‖p‖
  obtain ⟨i,u,v,l'⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop M).and
    (l.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨z,t,d⟩ := c i p ⟨hp,mem_closedBall_zero_iff.mpr (w.le.trans (by exact_mod_cast v))⟩
  exact (b i t).2 (e.mono u (j ⟨mem_iUnion.mpr ⟨i,t⟩,
    by rw [mem_ball,dist_comm]; exact d.trans l'⟩))
abbrev BoundaryNetsEscapingCompacta := @p219_l74

def simpleData (w : ℂ) (h : w ≠ 0) : DataAt := ⟨1,one_pos,fun _ => w,h⟩

lemma simplePolar (p w : ℂ) (h : w ≠ 0) :
    PolarSum (simpleData w h) p = fun z => w/(z-p) := by
  funext z; simp [PolarSum,p217_l16,simpleData]

theorem exercise_9_4_4 (o : IsOpen U) :
    ∃ f S, WithPoles f U S ∧ ∀ p ∈ frontier U, ∀ ε > 0, (S ∩ (ball p ε ∩ U)).Infinite := by
  obtain ⟨S,s,h,v⟩ := p219_l74 o
  obtain ⟨f,a,_⟩ := theorem_9_4_1 o s h (fun _ => simpleData 1 one_ne_zero)
  exact ⟨f,S,a,fun p hp ε e => (v p hp ε e).mono fun _ m => ⟨m.1,m.2,s m.1⟩⟩
abbrev PolesAtEveryBoundaryScale := @exercise_9_4_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
