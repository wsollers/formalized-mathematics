import Kinsey.TopologyOfSurfaces.Chapter10.CubeComplements
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.PathConnected

/-! Reduced homology in degree zero counts path components. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.Removal
open Set unitInterval Topology Finsupp Chapter09.Small Chapter09.SingularPaths Chapter09.Tuples Mixes
open scoped Classical
noncomputable section
variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {A P M : Set X} {p q : X}

lemma only_corner (w : Simp 0) : w = corner 0 := Subtype.ext (funext fun i => by
  have a := w.2.2
  have b := (corner 0 : Simp 0).2.2
  rw [Fin.sum_univ_one] at a b
  rw [show i = 0 from Fin.ext (by omega)]; exact a.trans b.symm)

/-- A point as a chain. -/
def pt (R : Type*) [CommRing R] (p : X) : Ch R 0 X := single (ContinuousMap.const (Simp 0) p) 1
lemma is_pt (f : C(Simp 0,X)) : single f (1:R) = pt R (f (corner 0)) :=
  congrArg (fun f => single f 1) (ContinuousMap.ext fun w => by rw [only_corner w]; rfl)
lemma pt_on (h : p ∈ A) : pt R p ∈ On R A 0 := one_on fun _ => h
lemma total_pt (p : X) : total (pt R p) = 1 := total_one _

lemma joined_bounds (h : JoinedIn A p q) : pt R q - pt R p ∈ Bounds R A 0 := by
  let γ : C(I,X) := ⟨h.somePath,h.somePath.continuous⟩
  refine ⟨single (γ.comp (mix ![0,1])) 1,one_on fun w => h.somePath_mem _,?_⟩
  rw [bd_one,side,Fin.sum_univ_two]
  have e (i : Fin 2) : single ((γ.comp (mix ![0,1])).comp (pick i)) (1:R) =
      pt R (γ (![0,1] (i.succAbove 0))) := by
    rw [is_pt,ContinuousMap.comp_assoc,← mix_face]
    exact congrArg (fun t => pt R (γ t)) (mix_corner _ _)
  rw [e,e]
  have a : γ (![0,1] ((0:Fin 2).succAbove 0)) = q := h.somePath.target
  have b : γ (![0,1] ((1:Fin 2).succAbove 0)) = p := h.somePath.source
  rw [a,b]
  simp [sub_eq_add_neg]

/-- The total coefficient on the path component of a point. -/
def mark (R : Type*) [CommRing R] (A : Set X) (p : X) : Ch R 0 X →ₗ[R] R :=
  lin fun f => if JoinedIn A p (f (corner 0)) then 1 else 0
lemma mark_pt (A : Set X) (p q : X) : mark R A p (pt R q) = if JoinedIn A p q then 1 else 0 := lin_one _ _
lemma mark_bounds {c : Ch R 0 X} (h : c ∈ Bounds R A 0) : mark R A p c = 0 := by
  obtain ⟨e,he,rfl⟩ := h
  have k := map_mem (mark R A p ∘ₗ bd) (N := ⊥) (fun f hf => ?_) he
  · exact (Submodule.mem_bot R).mp k
  · rw [Submodule.mem_bot,LinearMap.comp_apply,bd_one,side,Fin.sum_univ_two,is_pt,is_pt,map_add,
      map_smul,map_smul,mark_pt,mark_pt]
    have path : IsPathConnected (range f) := by
      have := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨_,(corner (n := 1) 0).2⟩)
      exact isPathConnected_range f.continuous
    have j := (path.joinedIn _ (mem_range_self (pick 0 (corner 0))) _
      (mem_range_self (pick 1 (corner 0)))).mono (range_subset_iff.mpr hf)
    have same : JoinedIn A p ((f.comp (pick 0)) (corner 0)) ↔ JoinedIn A p ((f.comp (pick 1)) (corner 0)) :=
      ⟨fun h => h.trans j,fun h => h.trans j.symm⟩
    rw [if_congr same rfl rfl]
    split_ifs <;> simp

lemma toward (join : ∀ x ∈ A, JoinedIn A p x) {z : Ch R 0 X} (hz : z ∈ On R A 0) :
    z - total z • pt R p ∈ Bounds R A 0 := by
  refine map_mem (LinearMap.id - total.smulRight (pt R p)) (fun f hf => ?_) hz
  rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,total_one,one_smul,is_pt]
  exact joined_bounds (join _ (hf _))
lemma clear_zero (join : ∀ x ∈ A, ∀ y ∈ A, JoinedIn A x y) : Clear R A 0 := by
  intro z hz
  rcases A.eq_empty_or_nonempty with e | ⟨p,hp⟩
  · refine map_mem LinearMap.id (fun f hf => ?_) hz.1
    exact absurd (hf (corner 0)) (by rw [e]; exact notMem_empty _)
  · have k := toward (join p hp) hz.1
    rwa [show total z = 0 from hz.2,zero_smul,sub_zero] at k
lemma pair_cyc (hp : p ∈ A) (hq : q ∈ A) : pt R p - pt R q ∈ Cyc R A 0 :=
  ⟨Submodule.sub_mem _ (pt_on hp) (pt_on hq),by
    change total _ = 0; rw [map_sub,total_pt,total_pt,sub_self]⟩
lemma clear_joined [Nontrivial R] (h : Clear R A 0) (hp : p ∈ A) (hq : q ∈ A) : JoinedIn A p q := by
  have k := mark_bounds (p := p) (h (pair_cyc hp hq))
  rw [map_sub,mark_pt,mark_pt,if_pos (JoinedIn.refl hp)] at k
  by_contra n
  rw [if_neg n,sub_zero] at k
  exact one_ne_zero k

theorem class_joined [Nontrivial R] (h : OneClass R A 0) : ∃ p ∈ A, ∃ q ∈ A, ¬ JoinedIn A p q ∧
    ∀ x ∈ A, JoinedIn A p x ∨ JoinedIn A q x := by
  obtain ⟨g,hg,gen,free⟩ := h
  have two : ∃ p ∈ A, ∃ q ∈ A, ¬ JoinedIn A p q := by
    by_contra none
    push Not at none
    exact one_ne_zero (free 1 (by rw [one_smul]; exact clear_zero none hg))
  obtain ⟨p,hp,q,hq,apart⟩ := two
  refine ⟨p,hp,q,hq,apart,fun x hx => ?_⟩
  by_contra far
  push Not at far
  obtain ⟨m,hm⟩ := gen _ (pair_cyc hp hq)
  obtain ⟨k,hk⟩ := gen _ (pair_cyc hp hx)
  have b := Submodule.sub_mem _ (Submodule.smul_mem _ k hm) (Submodule.smul_mem _ m hk)
  rw [show k • (pt R p - pt R q - m • g) - m • (pt R p - pt R x - k • g) =
    k • (pt R p - pt R q) - m • (pt R p - pt R x) by
      rw [smul_sub,smul_sub m,smul_smul,smul_smul,mul_comm m k]; abel] at b
  have m0 := mark_bounds (p := x) b
  have nq : ¬ JoinedIn A x q := fun j => far.2 j.symm
  have np : ¬ JoinedIn A x p := fun j => far.1 j.symm
  rw [map_sub,map_smul,map_smul,map_sub,map_sub,mark_pt,mark_pt,mark_pt,if_neg nq,if_neg np,
    if_pos (JoinedIn.refl hx)] at m0
  have m0' : m = 0 := by simpa using m0
  rw [m0',zero_smul,sub_zero] at hm
  have last := mark_bounds (p := p) hm
  rw [map_sub,mark_pt,mark_pt,if_neg apart,if_pos (JoinedIn.refl hp),sub_zero] at last
  exact one_ne_zero last

/-- An open set with one free class in degree zero has exactly two components. -/
theorem class_pieces [Nontrivial R] [LocallyPathConnectedSpace X] (hA : IsOpen A) (h : OneClass R A 0) :
    ∃ P M : Set X, A = P ∪ M ∧ Disjoint P M ∧ IsOpen P ∧ IsOpen M ∧
      IsPathConnected P ∧ IsPathConnected M := by
  obtain ⟨p,hp,q,hq,apart,all⟩ := class_joined h
  refine ⟨pathComponentIn A p,pathComponentIn A q,?_,disjoint_left.mpr fun x a b =>
    apart (JoinedIn.trans a (JoinedIn.symm b)),hA.pathComponentIn p,hA.pathComponentIn q,
    isPathConnected_pathComponentIn hp,isPathConnected_pathComponentIn hq⟩
  exact Subset.antisymm all (union_subset pathComponentIn_subset pathComponentIn_subset)

/-- Two disjoint open path-connected sets have one free class in degree zero. -/
theorem pieces_class [Nontrivial R] (hP : IsOpen P) (hM : IsOpen M) (d : Disjoint P M) (hp : p ∈ P) (hq : q ∈ M)
    (cP : Clear R P 0) (cM : Clear R M 0) : OneClass R (P ∪ M) 0 := by
  refine ⟨pt R p - pt R q,pair_cyc (Or.inl hp) (Or.inr hq),fun z hz => ?_,fun m hm => ?_⟩
  · obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (cut_points hz.1)
    have t : total a + total b = 0 := by rw [← map_add,e]; exact hz.2
    have ka := toward (fun x hx => clear_joined cP hp hx) ha
    have kb := toward (fun x hx => clear_joined cM hq hx) hb
    refine ⟨total a,?_⟩
    have s := Submodule.add_mem _ (bounds_mono (B := P ∪ M) subset_union_left ka)
      (bounds_mono subset_union_right kb)
    rwa [eq_neg_of_add_eq_zero_right t,show a - total a • pt R p + (b - -total a • pt R q) =
      z - total a • (pt R p - pt R q) by rw [← e,smul_sub,neg_smul]; abel] at s
  · have k := mark_bounds (p := p) hm
    have apart : ¬ JoinedIn (P ∪ M) p q := by
      intro j
      have c := isPreconnected_range j.somePath.continuous
      have l := c.subset_left_of_subset_union hP hM d (range_subset_iff.mpr j.somePath_mem)
        ⟨p,⟨0,j.somePath.source⟩,hp⟩
      exact disjoint_left.mp d (l ⟨1,j.somePath.target⟩) hq
    rw [map_smul,map_sub,mark_pt,mark_pt,if_neg apart,if_pos (JoinedIn.refl (mem_union_left M hp)),sub_zero,
      smul_eq_mul,mul_one] at k
    exact k

end
end Kinsey.TopologyOfSurfaces.Chapter10.Removal
