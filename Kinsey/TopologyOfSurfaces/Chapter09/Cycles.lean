import Kinsey.TopologyOfSurfaces.Chapter09.SmallChains
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Ring.GeomSum

/-! Reduced homology of subsets of one space, stated with chains: the Mayer–Vietoris
argument, contractible sets, and compact carriers. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.Small
open Finsupp Set unitInterval SingularPaths Tuples
noncomputable section
variable {R : Type*} [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma bd_bd (c : Ch R (n+2) X) : bd (bd c) = 0 := by
  suffices h : bd ∘ₗ bd = (0 : Ch R (n+2) X →ₗ[R] Ch R n X) from LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.comp_apply,← draw_whole,draw_d,draw_d,d_d,map_zero]; rfl
lemma total_bd (c : Ch R 1 X) : total (bd c) = 0 := by
  suffices h : total ∘ₗ bd = (0 : Ch R 1 X →ₗ[R] R) from LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [LinearMap.comp_apply,bd_one,side,Fin.sum_univ_two,map_add,map_smul,map_smul,total_one,total_one]
  simp

/-- Reduced cycles in a set. -/
def Cyc (R : Type*) [CommRing R] (A : Set X) : ∀ n, Submodule R (Ch R n X)
  | 0 => On R A 0 ⊓ LinearMap.ker total
  | n+1 => On R A (n+1) ⊓ LinearMap.ker bd
/-- Boundaries of chains in a set. -/
def Bounds (R : Type*) [CommRing R] (A : Set X) (n : ℕ) : Submodule R (Ch R n X) :=
  (On R A (n+1)).map bd
/-- The reduced homology of the set vanishes in degree `n`. -/
def Clear (R : Type*) [CommRing R] (A : Set X) (n : ℕ) := Cyc R A n ≤ Bounds R A n
/-- The reduced homology of the set in degree `n` is free on one class. -/
def OneClass (R : Type*) [CommRing R] (A : Set X) (n : ℕ) :=
  ∃ g ∈ Cyc R A n, (∀ z ∈ Cyc R A n, ∃ m : R, z - m • g ∈ Bounds R A n) ∧
    ∀ m : R, m • g ∈ Bounds R A n → m = 0

lemma cyc_on {A : Set X} {z : Ch R n X} (h : z ∈ Cyc R A n) : z ∈ On R A n := by
  cases n <;> exact h.1
lemma cyc_bd {A : Set X} {z : Ch R (n+1) X} (h : z ∈ Cyc R A (n+1)) : bd z = 0 := h.2
lemma bounds_mono {A B : Set X} (h : A ⊆ B) : Bounds R A n ≤ Bounds R B n :=
  Submodule.map_mono (on_mono h)
lemma cyc_mono {A B : Set X} (h : A ⊆ B) : Cyc R A n ≤ Cyc R B n := by
  cases n <;> exact inf_le_inf_right _ (on_mono h)
lemma bd_cyc {A : Set X} {e : Ch R (n+1) X} (h : bd e ∈ On R A n) : bd e ∈ Cyc R A n := by
  cases n
  · exact ⟨h,total_bd e⟩
  · exact ⟨h,bd_bd e⟩
lemma bounds_cyc {A : Set X} : Bounds R A n ≤ Cyc R A n := by
  rintro _ ⟨e,he,rfl⟩
  exact bd_cyc (bd_on he)

section Two
variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
include hU hV

/-- A cycle bounding on both sides bounds in the overlap if the two fillings together bound. -/
theorem glue {a b : Ch R (n+1) X} (ha : a ∈ On R U (n+1)) (hb : b ∈ On R V (n+1))
    (_same : bd a = bd b) (h : a - b ∈ Bounds R (U ∪ V) (n+1)) : bd a ∈ Bounds R (U ∩ V) n := by
  obtain ⟨e,he,eq⟩ := h
  have inS : bd e ∈ Split R U V (n+1) := by
    rw [eq,sub_eq_add_neg]
    exact Submodule.add_mem_sup ha (Submodule.neg_mem _ hb)
  obtain ⟨u,hu,w,_,eq'⟩ := cut_relative hU hV he inS
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hu
  have k : bd e = bd p + bd q := by
    rw [← bd_add,← sub_eq_zero,← bd_sub,eq',bd_bd]
  have l : a - bd p = b + bd q := by
    rw [eq] at k
    rw [sub_eq_iff_eq_add] at k ⊢
    rw [k]; abel
  refine ⟨a - bd p,?_,by rw [bd_sub,bd_bd,sub_zero]⟩
  change _ ∈ On R (U ∩ V) (n+1)
  rw [on_inter]
  exact ⟨Submodule.sub_mem _ ha (bd_on hp),l ▸ Submodule.add_mem _ hb (bd_on hq)⟩

/-- Every cycle in the union is, up to a boundary, a difference of two chains with one boundary. -/
theorem parts {c : Ch R (n+1) X} (hc : c ∈ Cyc R (U ∪ V) (n+1)) :
    ∃ a ∈ On R U (n+1), ∃ b ∈ On R V (n+1), bd a = bd b ∧ bd a ∈ Cyc R (U ∩ V) n ∧
      c - (a-b) ∈ Bounds R (U ∪ V) (n+1) := by
  obtain ⟨u,hu,e,he,eq⟩ := cut_relative hU hV hc.1 (by rw [cyc_bd hc]; exact Submodule.zero_mem _)
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  have k : bd a = bd (-b) := by
    rw [bd_neg,eq_neg_iff_add_eq_zero,← bd_add,← sub_eq_zero.mp ((bd_sub c (a+b)).symm.trans
      ((congrArg bd eq).trans (bd_bd e))),cyc_bd hc]
  refine ⟨a,ha,-b,Submodule.neg_mem _ hb,k,bd_cyc ?_,⟨e,he,?_⟩⟩
  · rw [on_inter]
    exact ⟨bd_on ha,k ▸ bd_on (Submodule.neg_mem _ hb)⟩
  · rw [← eq,sub_neg_eq_add]

theorem clear_up (hu : Clear R U (n+1)) (hv : Clear R V (n+1)) (h : Clear R (U ∩ V) n) :
    Clear R (U ∪ V) (n+1) := by
  intro c hc
  obtain ⟨a,ha,b,hb,same,z,eq⟩ := parts hU hV hc
  obtain ⟨e,he,k⟩ := h z
  have he' : e ∈ On R U (n+1) ⊓ On R V (n+1) := by rw [← on_inter]; exact he
  have p : a - e ∈ Bounds R U (n+1) := hu ⟨Submodule.sub_mem _ ha he'.1,by
    change bd (a-e) = 0; rw [bd_sub,k,sub_self]⟩
  have q : b - e ∈ Bounds R V (n+1) := hv ⟨Submodule.sub_mem _ hb he'.2,by
    change bd (b-e) = 0; rw [bd_sub,k,same,sub_self]⟩
  have r := Submodule.sub_mem _ (bounds_mono (B := U ∪ V) subset_union_left p)
    (bounds_mono subset_union_right q)
  have s := Submodule.add_mem _ eq r
  rwa [show c - (a-b) + (a-e-(b-e)) = c by abel] at s

theorem clear_down (hu : Clear R U n) (hv : Clear R V n) (h : Clear R (U ∪ V) (n+1)) :
    Clear R (U ∩ V) n := by
  intro z hz
  obtain ⟨a,ha,ea⟩ := hu (cyc_mono inter_subset_left hz)
  obtain ⟨b,hb,eb⟩ := hv (cyc_mono inter_subset_right hz)
  have k := glue hU hV ha hb (ea.trans eb.symm) (h ⟨Submodule.sub_mem _
    (on_mono subset_union_left ha) (on_mono subset_union_right hb),by
      change bd (a-b) = 0; rw [bd_sub,ea,eb,sub_self]⟩)
  rwa [ea] at k

theorem class_up (hu : Clear R U n) (hv : Clear R V n) (hu' : Clear R U (n+1))
    (hv' : Clear R V (n+1)) (h : OneClass R (U ∩ V) n) : OneClass R (U ∪ V) (n+1) := by
  obtain ⟨g,hg,gen,free⟩ := h
  obtain ⟨a,ha,ea⟩ := hu (cyc_mono inter_subset_left hg)
  obtain ⟨b,hb,eb⟩ := hv (cyc_mono inter_subset_right hg)
  refine ⟨a-b,⟨Submodule.sub_mem _ (on_mono subset_union_left ha) (on_mono subset_union_right hb),by
    change bd (a-b) = 0; rw [bd_sub,ea,eb,sub_self]⟩,fun c hc => ?_,fun m hm => ?_⟩
  · obtain ⟨a',ha',b',hb',same,z,eq⟩ := parts hU hV hc
    obtain ⟨m,e,he,k⟩ := gen _ z
    have he' : e ∈ On R U (n+1) ⊓ On R V (n+1) := by rw [← on_inter]; exact he
    refine ⟨m,?_⟩
    have p : a' - m•a - e ∈ Bounds R U (n+1) := hu' ⟨Submodule.sub_mem _ (Submodule.sub_mem _ ha'
      (Submodule.smul_mem _ _ ha)) he'.1,by
        change bd _ = 0; rw [bd_sub,bd_sub,bd_smul,ea,k,sub_self]⟩
    have q : b' - m•b - e ∈ Bounds R V (n+1) := hv' ⟨Submodule.sub_mem _ (Submodule.sub_mem _ hb'
      (Submodule.smul_mem _ _ hb)) he'.2,by
        change bd _ = 0; rw [bd_sub,bd_sub,bd_smul,eb,k,same,sub_self]⟩
    have s := Submodule.add_mem _ eq (Submodule.sub_mem _
      (bounds_mono (B := U ∪ V) subset_union_left p) (bounds_mono subset_union_right q))
    rwa [show c - (a'-b') + (a' - m•a - e - (b' - m•b - e)) = c - m•(a-b) by
      rw [smul_sub]; abel] at s
  · refine free m ?_
    have k := glue hU hV (Submodule.smul_mem _ m ha) (Submodule.smul_mem _ m hb)
      (by rw [bd_smul,bd_smul,ea,eb]) (by rw [← smul_sub]; exact hm)
    rwa [bd_smul,ea] at k

theorem class_down (hu : Clear R U n) (hv : Clear R V n) (hu' : Clear R U (n+1))
    (hv' : Clear R V (n+1)) (h : OneClass R (U ∪ V) (n+1)) : OneClass R (U ∩ V) n := by
  obtain ⟨g,hg,gen,free⟩ := h
  obtain ⟨a,ha,b,hb,same,cy,eq⟩ := parts hU hV hg
  refine ⟨bd a,cy,fun z hz => ?_,fun m hm => free m ?_⟩
  · obtain ⟨a',ha',ea⟩ := hu (cyc_mono inter_subset_left hz)
    obtain ⟨b',hb',eb⟩ := hv (cyc_mono inter_subset_right hz)
    obtain ⟨m,hm⟩ := gen (a'-b') ⟨Submodule.sub_mem _
      (on_mono subset_union_left ha') (on_mono subset_union_right hb'),by
        change bd _ = 0; rw [bd_sub,ea,eb,sub_self]⟩
    refine ⟨m,?_⟩
    have k := glue hU hV (Submodule.sub_mem _ ha' (Submodule.smul_mem _ m ha))
      (Submodule.sub_mem _ hb' (Submodule.smul_mem _ m hb))
      (by rw [bd_sub,bd_sub,bd_smul,bd_smul,ea,eb,same]) (by
        have s := Submodule.add_mem _ hm (Submodule.smul_mem _ m eq)
        rwa [show a'-b' - m•g + m•(g-(a-b)) = a' - m•a - (b' - m•b) by
          rw [smul_sub,smul_sub]; abel] at s)
    rwa [bd_sub,bd_smul,ea] at k
  · obtain ⟨e,he,k⟩ := hm
    have he' : e ∈ On R U (n+1) ⊓ On R V (n+1) := by rw [← on_inter]; exact he
    have p : m•a - e ∈ Bounds R U (n+1) := hu' ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ ha) he'.1,by
      change bd _ = 0; rw [bd_sub,bd_smul,k,sub_self]⟩
    have q : m•b - e ∈ Bounds R V (n+1) := hv' ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) he'.2,by
      change bd _ = 0; rw [bd_sub,bd_smul,k,same,sub_self]⟩
    have s := Submodule.add_mem _ (Submodule.smul_mem _ m eq) (Submodule.sub_mem _
      (bounds_mono (B := U ∪ V) subset_union_left p) (bounds_mono subset_union_right q))
    rwa [show m•(g-(a-b)) + (m•a - e - (m•b - e)) = m•g by
      rw [smul_sub,smul_sub]; abel] at s
end Two

section Carried
lemma carry_map (g : C(X,Y)) (c : Ch R n X) : carry g c = Finsupp.mapDomain (g.comp ·) c := by
  suffices h : carry g = Finsupp.lmapDomain R R (fun f : C(Simp n,X) => g.comp f) from
    LinearMap.congr_fun h c
  refine ext_one fun f => ?_
  rw [carry_one,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
lemma carry_inj {g : C(X,Y)} (h : Function.Injective g) :
    Function.Injective (carry (R := R) (n := n) g) := by
  intro a b e
  rw [carry_map,carry_map] at e
  exact Finsupp.mapDomain_injective (fun f k i => ContinuousMap.ext fun w =>
    h (DFunLike.congr_fun i w)) e
variable {g : C(X,Y)} (hg : Topology.IsEmbedding g)
include hg
lemma on_image (A : Set X) : On R (g '' A) n = (On R A n).map (carry g) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · refine map_mem LinearMap.id (fun f hf => ?_) hc
    choose p hp e using hf
    refine ⟨single ⟨p,hg.continuous_iff.mpr (by
      rw [show g ∘ p = f from funext e]; exact f.continuous)⟩ 1,one_on hp,?_⟩
    rw [carry_one]
    exact congrArg (fun f => single f 1) (ContinuousMap.ext e)
  · rintro _ ⟨c,hc,rfl⟩
    exact carry_on (mapsTo_image _ _) hc
lemma bounds_image (A : Set X) : Bounds R (g '' A) n = (Bounds R A n).map (carry g) := by
  rw [Bounds,Bounds,on_image hg,← Submodule.map_comp,← Submodule.map_comp]
  exact congrArg (fun L => Submodule.map L _) (LinearMap.ext fun c => carry_bd g c)
lemma cyc_image (A : Set X) : Cyc R (g '' A) n = (Cyc R A n).map (carry g) := by
  ext c
  constructor
  · intro h
    have k := cyc_on h
    rw [on_image hg] at k
    obtain ⟨b,hb,rfl⟩ := k
    refine ⟨b,?_,rfl⟩
    cases n
    · exact ⟨hb,(carry_total g b).symm.trans h.2⟩
    · refine ⟨hb,carry_inj hg.injective ?_⟩
      rw [← carry_bd,map_zero]; exact h.2
  · rintro ⟨b,hb,rfl⟩
    cases n
    · exact ⟨carry_on (mapsTo_image _ _) hb.1,(carry_total g b).trans hb.2⟩
    · refine ⟨carry_on (mapsTo_image _ _) hb.1,?_⟩
      change bd _ = 0
      rw [carry_bd,cyc_bd hb,map_zero]
theorem clear_image (A : Set X) : Clear R (g '' A) n ↔ Clear R A n := by
  rw [Clear,cyc_image hg,bounds_image hg,Clear]
  exact Submodule.map_le_map_iff_of_injective (carry_inj hg.injective) _ _
theorem class_image {A : Set X} (h : OneClass R A n) : OneClass R (g '' A) n := by
  obtain ⟨z,hz,gen,free⟩ := h
  rw [OneClass,cyc_image hg,bounds_image hg]
  refine ⟨_,⟨z,hz,rfl⟩,?_,fun m hm => free m ?_⟩
  · rintro _ ⟨c,hc,rfl⟩
    obtain ⟨m,hm⟩ := gen c hc
    exact ⟨m,_,hm,by rw [map_sub,map_smul]⟩
  · obtain ⟨c,hc,e⟩ := hm
    rw [← map_smul] at e
    rwa [← carry_inj hg.injective e]
end Carried

lemma still (p : Y) (n : ℕ) : bd (single (ContinuousMap.const (Simp (n+1)) p) (1:R)) =
    (if Even n then 0 else 1 : R) • single (ContinuousMap.const (Simp n) p) 1 := by
  rw [bd_one,side]
  change ∑ i : Fin (n+2), ((-1:R)^(i:ℕ)) • single (ContinuousMap.const (Simp n) p) (1:R) = _
  rw [← Finset.sum_smul,Fin.sum_univ_eq_sum_range (fun i => (-1:R)^i) (n+2),neg_one_geom_sum]
  congr 1
  simp only [Nat.even_add,even_two,iff_true]
lemma carry_const (p : Y) (c : Ch R n X) : ∃ r : R,
    carry (ContinuousMap.const X p) c = r • single (ContinuousMap.const (Simp n) p) 1 := by
  have h : carry (ContinuousMap.const X p) c ∈
      Submodule.span R {single (ContinuousMap.const (Simp n) p) (1:R)} := by
    refine map_mem (s := univ) _ (fun f _ => ?_) (by simp)
    rw [carry_one]
    exact Submodule.subset_span rfl
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨r,e.symm⟩

theorem clear_contractible [ContractibleSpace X] (n : ℕ) : Clear R (univ : Set X) n := by
  obtain ⟨p,⟨H⟩⟩ := id_nullhomotopic X
  have zero : stage H.toContinuousMap 0 = ContinuousMap.id X := ContinuousMap.ext fun x => H.map_zero_left x
  have one : stage H.toContinuousMap 1 = ContinuousMap.const X p := ContinuousMap.ext fun x => H.map_one_left x
  have full {k : ℕ} (e : Ch R k X) : e ∈ On R univ k := by rw [on_univ]; trivial
  intro z hz
  cases n with
  | zero =>
    refine ⟨prism H.toContinuousMap 0 z,full _,?_⟩
    rw [prism_zero,zero,one,carry_id]
    obtain ⟨r,e⟩ := carry_const p z
    have t := carry_total (ContinuousMap.const X p) z
    rw [e,map_smul,total_one,smul_eq_mul,mul_one,show total z = 0 from hz.2] at t
    rw [e,t,zero_smul,sub_zero]
  | succ n =>
    have k := prism_bd H.toContinuousMap z
    rw [cyc_bd hz,map_zero,add_zero,zero,one,carry_id] at k
    obtain ⟨r,e⟩ := carry_const p z
    rw [e] at k
    rw [show z = bd (prism H.toContinuousMap (n+1) z) +
      r • single (ContinuousMap.const (Simp (n+1)) p) 1 by rw [k]; abel]
    refine Submodule.add_mem _ ⟨_,full _,rfl⟩ ?_
    by_cases even : Even n
    · refine Submodule.smul_mem _ r ⟨_,full (single (ContinuousMap.const (Simp (n+2)) p) 1),?_⟩
      rw [still,if_neg (by rw [Nat.even_add_one]; exact not_not.mpr even),one_smul]
    · have b := congrArg bd k
      rw [bd_bd,bd_sub,cyc_bd hz,bd_smul,still,if_neg even,one_smul,zero_sub] at b
      have r0 : r • single (ContinuousMap.const (Simp n) p) (1:R) = 0 := by
        rw [← neg_eq_zero]; exact b.symm
      rw [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.single_eq_zero] at r0
      rw [r0,zero_smul]; exact Submodule.zero_mem _

end
end Kinsey.TopologyOfSurfaces.Chapter09.Small
