import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Hulls
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Filter Metric Bornology Complex Chapter01 Chapter03 Chapter04 Chapter06
open scoped Topology Polynomial
variable {U K : Set ℂ}

def polyDense (U : Set ℂ) :=
  ∀ f, DifferentiableOn ℂ f U → ∃ P : ℕ → ℂ[X], CompactLimit (fun n z => (P n).eval z) f U

theorem p216_l12 (h : polyDense U) : PolyConvex U := by
  intro L l k p hp
  by_contra m
  obtain ⟨P,t⟩ := h (kernel p) ((differentiableOn_id.sub_const p).inv fun _ i =>
    sub_ne_zero.mpr fun e => m (e ▸ i))
  apply avoidHull k (fun j => m (l j)) _ hp
  exact nearLimit (fun n => nearSelf (p209_l23.mpr ⟨P n,rfl⟩)) (t L l k)
abbrev DensityPreventsHoles := @p216_l12

theorem p216_l30 (u : PlaneDomain U) (h : PolyConvex U) : Simply U := by
  refine ⟨u,fun Γ c p hp => ?_⟩
  have b : p ∉ trace Γ := fun j => hp (traceSubset Γ j)
  exact (proposition_4_1_3 c b).2 fun t =>
    hp (h _ (traceSubset Γ) (traceCompact Γ) ((p215_l70 (traceCompact Γ) b).mpr t))
abbrev ConvexityForcesZeroWinding := @p216_l30

theorem corollary_9_3_6 (u : PlaneDomain U) :
    (Simply U ↔ polyDense U) ∧ (polyDense U ↔ PolyConvex U) := by
  have a : Simply U → polyDense U :=
    fun h _ d => p209_l25 u.1 ((theorem_6_3_8 u).mpr h) d
  exact ⟨⟨a,fun h => p216_l30 u (p216_l12 h)⟩,p216_l12,fun h => a (p216_l30 u h)⟩
abbrev PolynomialDomainCriteria := @corollary_9_3_6

theorem exercise_9_3_2 (h : PolyConvex U) (e : ∀ p, ∃ M > 0, sphere p M ⊆ U) :
    U = univ := by
  apply univ_subset_iff.mp
  intro p _
  obtain ⟨r,v,j⟩ := e p
  rw [← frontier_ball p v.ne'] at j
  exact h _ j (by rw [frontier_ball p v.ne']; exact isCompact_sphere ..)
    (frontierHull isBounded_ball (subset_closure (mem_ball_self v)))
abbrev CirclesForceEntirePlane := @exercise_9_3_2

theorem exercise_9_3_3 (o : IsOpen U) (n : U.Nonempty) (b : IsBounded U) :
    ∃ x ∈ frontier U, AccPt x (𝓟 (frontier U)) := by
  have a : (frontier U).Infinite := by
    intro t
    have c := t.countable.isConnected_compl_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide))
    obtain ⟨x,hx⟩ := n
    have s : (frontier U)ᶜ ⊆ U := c.isPreconnected.subset_of_closure_inter_subset o
      ⟨x,fun j => j.2 (o.interior_eq.symm ▸ hx),hx⟩ (fun z hz =>
        by_contra fun i => hz.2 ⟨hz.1,fun m => i (interior_subset m)⟩)
    obtain ⟨R,v⟩ := b.closure.exists_norm_le
    let y : ℂ := ((|R|+1:ℝ):ℂ)
    have j : y ∉ closure U := fun m => by
      have w := v y m
      unfold y at w
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < |R|+1 by positivity)] at w
      linarith [le_abs_self R]
    exact j (subset_closure (s (fun m => j m.1)))
  exact a.exists_accPt_of_subset_isCompact
    (b.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) Subset.rfl
abbrev FrontierHasAccumulation := @exercise_9_3_3

theorem exercise_9_3_5 (u : PlaneDomain U) : Simply U ↔
    ∃ E : ℕ → Set ℂ, (∀ n, IsCompact (E n)) ∧ (∀ n, E n ⊆ U) ∧
      (∀ n, E n ⊆ interior (E (n+1))) ∧ (⋃ n, E n) = U ∧ ∀ n, hull (E n) = E n := by
  constructor
  · intro h
    obtain ⟨E,e⟩ := lemma_9_2_5 u.1
    refine ⟨E,e.compact,e.sub,e.nested,e.cover,fun n => Subset.antisymm ?_ insideHull⟩
    intro p hp
    by_contra j
    have c := (theorem_6_3_8 u).mpr h
    have t := meetsTrans (e.sub n) (e.hits n) (S := {OnePoint.infty})
      (fun x hx => ⟨_,rfl,c.isPreconnected.subset_connectedComponentIn hx Subset.rfl infinityOutside⟩)
    obtain ⟨_,rfl,b⟩ := t _ (finiteOutside.mpr j)
    exact (infinityComponent (e.compact n) j).mp b ((p215_l70 (e.compact n) j).mp hp)
  rintro ⟨E,k,s,e,r,h⟩
  apply p216_l30 u
  intro L l a
  have m : Monotone E := monotone_nat_of_le_succ fun n => (e n).trans interior_subset
  have c : U ⊆ ⋃ n, interior (E n) := by
    rw [← r]; exact iUnion_subset fun n => (e n).trans (subset_iUnion (fun i => interior (E i)) (n+1))
  obtain ⟨n,b⟩ := a.elim_directed_cover _ (fun _ => isOpen_interior) (l.trans c)
    (show Monotone (fun i => interior (E i)) from fun _ _ j => interior_mono (m j)).directed_le
  exact (exercise_9_3_4 (b.trans interior_subset)).trans (by rw [h]; exact s n)
abbrev ExhaustionByFullCompacta := @exercise_9_3_5

theorem exercise_9_3_6 (V : ℕ → Set ℂ) (o : ∀ n, PlaneDomain (V n)) (m : Monotone V)
    (h : ∀ n, PolyConvex (V n)) : PolyConvex (⋃ n, V n) := by
  intro L l k
  obtain ⟨n,s⟩ := k.elim_directed_cover V (fun n => (o n).1) l m.directed_le
  exact (h n _ s k).trans (subset_iUnion _ n)
abbrev NestedConvexDomains := exercise_9_3_6

def affineHullTest := TestHull {g | ∃ a b c : ℝ, g = fun z : ℂ => a*z.re+b*z.im+c}

private def layerJoin (K : Set ℂ) : ℕ → Set ℂ
  | 0 => K
  | n+1 => convexJoin ℝ K (layerJoin K n)

private lemma joinCompact {B : Set ℂ} (k : IsCompact K) (b : IsCompact B) :
    IsCompact (convexJoin ℝ K B) := by
  let f := fun x : ℂ × ℂ × ℝ => x.2.2 • x.1 + (1-x.2.2) • x.2.1
  have a : convexJoin ℝ K B = f '' (K ×ˢ B ×ˢ Icc (0:ℝ) 1) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,s,t,hs,ht,e,rfl⟩
      exact ⟨(x,y,s),⟨hx,hy,hs,by linarith⟩,by simp only [f,show 1-s=t by linarith]⟩
    rintro ⟨⟨x,y,s⟩,⟨hx,hy,hs,ht⟩,rfl⟩
    exact ⟨x,hx,y,hy,s,1-s,hs,sub_nonneg.mpr ht,by ring,rfl⟩
  rw [a]; exact (k.prod (b.prod isCompact_Icc)).image (by unfold f; fun_prop)

private lemma smallHull (n : ℕ) (t : Finset ℂ) (s : ↑t ⊆ K) (h : t.card ≤ n) :
    convexHull ℝ (t : Set ℂ) ⊆ layerJoin K n := by
  classical
  induction n generalizing t with
  | zero => simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    rcases t.eq_empty_or_nonempty with rfl|a
    · simp
    obtain ⟨x,hx⟩ := a
    have k : K ⊆ layerJoin K n := by
      clear ih h
      induction n with
      | zero => exact Subset.rfl
      | succ i j => exact subset_convexJoin_left ⟨x,j (s hx)⟩
    rw [← Finset.insert_erase hx,Finset.coe_insert]
    rcases (t.erase x).eq_empty_or_nonempty with e|e
    · simp only [e,Finset.coe_empty,insert_empty_eq,convexHull_singleton]
      exact singleton_subset_iff.mpr (subset_convexJoin_left ⟨x,k (s hx)⟩ (s hx))
    rw [convexHull_insert (Finset.coe_nonempty.mpr e)]
    exact convexJoin_mono (singleton_subset_iff.mpr (s hx))
      (ih _ (fun _ j => s (Finset.mem_of_mem_erase j)) (by rw [Finset.card_erase_of_mem hx]; omega))

lemma compactConvexHull (k : IsCompact K) : IsCompact (convexHull ℝ K) := by
  have a (n) : IsCompact (layerJoin K n) ∧ layerJoin K n ⊆ convexHull ℝ K := by
    induction n with
    | zero => exact ⟨k,subset_convexHull ..⟩
    | succ n ih => exact ⟨joinCompact k ih.1,convexJoin_subset (subset_convexHull ..) ih.2
        (convex_convexHull ..)⟩
  suffices convexHull ℝ K ⊆ layerJoin K 3 by
    rw [Subset.antisymm this (a 3).2]; exact (a 3).1
  rw [convexHull_eq_union]
  exact iUnion_subset fun t => iUnion_subset fun s => iUnion_subset fun h =>
    smallHull 3 t s (by simpa [Complex.finrank_real_complex] using h.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))

theorem exercise_9_3_7 : Convex ℝ U ↔ ∀ K ⊆ U, IsCompact K → affineHullTest K ⊆ U := by
  constructor
  · intro c K s k z hz
    apply convexHull_min s c
    by_contra n
    obtain ⟨f,u,l,b⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
      (compactConvexHull k).isClosed n
    have e (w : ℂ) : f w = f 1*w.re+f I*w.im+0 := by
      calc f w = f (w.re • (1:ℂ) + w.im • I) := by simp [real_smul]
           _ = _ := by rw [map_add,map_smul,map_smul]; simp [mul_comm]
    exact b.not_ge (hz f ⟨_,_,_,funext e⟩ u fun _ m => (l _ (subset_convexHull ℝ K m)).le)
  intro h x hx y hy a b i j e
  apply h {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) ((finite_singleton y).insert x).isCompact
  rintro _ ⟨c,d,t,rfl⟩ M v
  have A := v x (by simp)
  have B := v y (by simp)
  simp only [real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  linear_combination a*A + b*B + (M-t)*e
abbrev ConvexityByAffineTests := @exercise_9_3_7

theorem exercise_9_3_8 (k : IsCompact K) :
    TestHull {g | ∃ f : ℂ → ℂ, Continuous f ∧ g = fun z => ‖f z‖} K = K := by
  refine Subset.antisymm (fun z hz => ?_) (fun _ h _ _ _ a => a _ h)
  by_contra h
  obtain ⟨r,l,s⟩ := Metric.isOpen_iff.mp k.isClosed.isOpen_compl z h
  let g := fun w => ((max (r-dist w z) 0:ℝ):ℂ)
  have b := hz _ ⟨g,by unfold g; fun_prop,rfl⟩ 0 (fun w hw => by
    have m : r ≤ dist w z := le_of_not_gt fun t => s (mem_ball.mpr t) hw
    simp [g,max_eq_right (sub_nonpos.mpr m)])
  simpa [g,max_eq_left l.le,l.ne'] using b
abbrev ContinuousTestsRecoverCompactSet := @exercise_9_3_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
