import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Filter Metric Bornology Chapter03
open scoped Topology

theorem p117_l16 {x y : ℝ → ℝ} {a v : ℝ} (dx : ContDiffAt ℝ 1 x a)
    (dy : ContDiffAt ℝ 1 y a) (d : HasDerivAt x v a) (n : v ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 1 g (x a) ∧ (∀ᶠ t in 𝓝 a, y t = g (x t)) ∧
      ∀ᶠ u in 𝓝 (x a), ∃ t, x t = u ∧ y t = g u := by
  have e := d.hasFDerivAt_equiv n
  let F := dx.toOpenPartialHomeomorph x e one_ne_zero
  have b : a ∈ F.source := dx.mem_toOpenPartialHomeomorph_source e one_ne_zero
  have i : F.symm (x a) = a := F.left_inv b
  have k : ContDiffAt ℝ 1 F.symm (x a) := dx.to_localInverse e one_ne_zero
  refine ⟨y ∘ F.symm,(show ContDiffAt ℝ 1 y (F.symm (x a)) by rw [i]; exact dy).comp _ k,?_,?_⟩
  · filter_upwards [F.open_source.mem_nhds b] with t ht
    exact congrArg y (F.left_inv ht).symm
  · filter_upwards [F.open_target.mem_nhds (F.map_source b)] with u hu
    exact ⟨_,F.right_inv hu,rfl⟩
abbrev RegularCoordinateChart := @p117_l16

theorem p117_l43 {D : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (c : IsPreconnected D) (a : ContinuousOn f D) (b : ContinuousOn g D)
    (h : ∀ t ∈ D, f t ≠ g t) (m : x ∈ D) (l : f x < g x) : ∀ t ∈ D, f t < g t := by
  intro t ht
  by_contra! w
  obtain ⟨u,i,e⟩ := c.intermediate_value m ht (a.sub b)
    (show (0:ℝ) ∈ Icc (f x-g x) (f t-g t) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr w⟩)
  exact h u i (sub_eq_zero.mp e)
abbrev BranchOrderAtCusp := @p117_l43

def p119_l03 (q v : ℂ) (_ : v ≠ 0) := (fun r : ℝ => q + r • v) '' Ici 0
abbrev RayFrom := p119_l03

def TwoSided (K : Set ℂ) :=
  ∀ p ∈ K, ∃ W L R : Set ℂ, IsOpen W ∧ p ∈ W ∧ IsPreconnected L ∧ IsPreconnected R ∧
    W \ K = L ∪ R ∧ W ∩ K ⊆ closure L ∧ W ∩ K ⊆ closure R

variable {K : Set ℂ} {x y : ℂ}

lemma componentFrontier (k : IsClosed K) (h : x ∉ K) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro p hp
  by_contra b
  obtain ⟨r,l,m⟩ := Metric.mem_nhds_iff.mp (k.isOpen_compl.mem_nhds b)
  obtain ⟨z,i,j⟩ := mem_closure_iff_nhds.mp hp.1 _ (ball_mem_nhds _ l)
  apply hp.2
  rw [connectedComponentIn_eq j]
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ l)
    ((convex_ball _ _).isPreconnected.subset_connectedComponentIn i m))

private lemma spread {W S : Set ℂ} (m : S ⊆ W \ K) (c : IsPreconnected S)
    (e : W ∩ K ⊆ closure S) {z : ℂ} (u : z ∈ S) (v : z ∈ connectedComponentIn Kᶜ x) :
    W ∩ K ⊆ closure (connectedComponentIn Kᶜ x) := by
  rw [connectedComponentIn_eq v]
  exact e.trans (closure_mono (c.subset_connectedComponentIn u fun _ h => (m h).2))

theorem p119_l31 (k : IsClosed K) (c : IsConnected K) (s : TwoSided K) (h : x ∉ K) :
    frontier (connectedComponentIn Kᶜ x) = K := by
  let C := connectedComponentIn Kᶜ x
  have n : C ≠ univ := by
    obtain ⟨z,hz⟩ := c.nonempty
    intro e
    exact connectedComponentIn_subset _ _ (show z ∈ C by rw [e]; trivial) hz
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr
    (show C.Nonempty ∧ C ≠ univ from ⟨⟨x,mem_connectedComponentIn h⟩,n⟩)
  refine Subset.antisymm (componentFrontier k h) ?_
  intro t ht
  have r : p ∈ closure C → t ∈ closure C := by
    apply c.isPreconnected.induction₂' (fun u v => u ∈ closure C → v ∈ closure C)
      _ _ (componentFrontier k h hp) ht
    · intro u hu
      obtain ⟨W,L,R,o,a,b,d,e,f,g⟩ := s u hu
      have lift (v : ℂ) (i : v ∈ W) (j : v ∈ closure C) : W ∩ K ⊆ closure C := by
        obtain ⟨z,w,l⟩ := mem_closure_iff_nhds.mp j _ (o.mem_nhds i)
        have m : z ∈ W \ K := ⟨w,connectedComponentIn_subset _ _ l⟩
        rw [e] at m
        exact m.elim (fun x => spread (e.symm ▸ subset_union_left) b f x l)
          (fun y => spread (e.symm ▸ subset_union_right) d g y l)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds a),self_mem_nhdsWithin] with v i j
      exact ⟨fun z => lift u a z ⟨i,j⟩,fun z => lift v i z ⟨a,hu⟩⟩
    · exact fun _ _ _ _ _ _ i j => j ∘ i
  exact ⟨r hp.1,fun j => connectedComponentIn_subset _ _ (interior_subset j) ht⟩
abbrev PropagateComponentFrontier := @p119_l31

theorem p119_l39 (k : IsClosed K) (c : IsConnected K) (s : TwoSided K) :
    ∃ L R : Set ℂ, ∀ z ∉ K, connectedComponentIn Kᶜ z = L ∨ connectedComponentIn Kᶜ z = R := by
  obtain ⟨p,hp⟩ := c.nonempty
  obtain ⟨W,L,R,o,a,b,d,e,_,_⟩ := s p hp
  let extend := fun D : Set ℂ => ⋃ z ∈ D, connectedComponentIn Kᶜ z
  have same {D : Set ℂ} (h : IsPreconnected D) (m : D ⊆ W \ K)
      {z : ℂ} (i : z ∈ D) : connectedComponentIn Kᶜ z = extend D := by
    refine Subset.antisymm (subset_iUnion₂_of_subset z i Subset.rfl) ?_
    apply iUnion₂_subset
    intro x hx
    exact (connectedComponentIn_eq
      (h.subset_connectedComponentIn i (show D ⊆ Kᶜ from fun _ n => (m n).2) hx)).symm.subset
  refine ⟨extend L,extend R,fun z hz => ?_⟩
  have t : p ∈ frontier (connectedComponentIn Kᶜ z) := by rw [p119_l31 k c s hz]; exact hp
  obtain ⟨w,i,j⟩ := mem_closure_iff_nhds.mp t.1 _ (o.mem_nhds a)
  have m : w ∈ W \ K := ⟨i,connectedComponentIn_subset _ _ j⟩
  rw [connectedComponentIn_eq j]
  rw [e] at m
  exact m.imp (same b (e.symm ▸ subset_union_left)) (same d (e.symm ▸ subset_union_right))
abbrev AtMostTwoSides := @p119_l39

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
