import Kinsey.TopologyOfSurfaces.Chapter09.Loops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Set Metric Module unitInterval
open scoped Topology
noncomputable section

section Cover
variable {X : Type} [TopologicalSpace X] {a b : X}

private lemma compareInside {U : Set X} (h : IsSimplyConnected U)
    {p q : Path a b} (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q := by
  letI := h.simplyConnectedSpace
  let x : U := ⟨a,p.source ▸ hp 0⟩
  let y : U := ⟨b,p.target ▸ hp 1⟩
  let lift (r : Path a b) (hr : ∀ t, r t ∈ U) : Path x y := {
    toFun := fun t => ⟨r t,hr t⟩
    continuous_toFun := r.continuous.subtype_mk _
    source' := Subtype.ext r.source
    target' := Subtype.ext r.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map (inclusion U)

/-- Carry a prefix of a loop inside one chart up to homotopy. At a
chart change, replace that prefix by a path in the overlap. -/
private lemma coverLoop (U : Bool → Set X) (op : ∀ i, IsOpen (U i))
    (sc : ∀ i, IsSimplyConnected (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (join : ∀ i j, IsPathConnected (U i ∩ U j))
    (base : ∀ i, a ∈ U i) (p : Path a a) : p.Homotopic (Path.refl a) := by
  let good (t : I) := ∃ i, ∃ q : Path (p 0) (p t),
    (∀ s, q s ∈ U i) ∧ (p.subpath 0 t).Homotopic q
  have step (t s : I) (i : Bool) (hs : ∀ r, p.subpath t s r ∈ U i) :
      good t → good s := by
    rintro ⟨j,q,hq,h⟩
    have start : p 0 ∈ U j ∩ U i := by rw [p.source]; exact ⟨base j,base i⟩
    have stop : p t ∈ U j ∩ U i :=
      ⟨q.target ▸ hq 1,(p.subpath t s).source ▸ hs 0⟩
    obtain ⟨r,hr⟩ := (join j i).joinedIn _ start _ stop
    have same := h.trans (compareInside (sc j) hq (fun u => (hr u).1))
    refine ⟨i,r.trans (p.subpath t s),?_,?_⟩
    · rw [← range_subset_iff,Path.trans_range]
      exact union_subset (range_subset_iff.mpr fun u => (hr u).2) (range_subset_iff.mpr hs)
    · exact (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath p 0 t s⟩).trans
        (same.hcomp (.refl _))
  have loc : IsLocallyConstant good := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    obtain ⟨i,hi⟩ := cover (p t)
    let F (u : I × I) := p.subpath t u.1 u.2
    have hc : Continuous F := p.subpath_continuous_family.comp
      (continuous_const.prodMk continuous_id)
    have sub : {t} ×ˢ (univ : Set I) ⊆ F ⁻¹' U i := by
      rintro ⟨s,r⟩ ⟨e,_⟩
      change s = t at e
      subst s
      simpa [F] using hi
    obtain ⟨u,v,hu,_,ht,hv,h⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ ((op i).preimage hc) sub
    filter_upwards [hu.mem_nhds (ht (mem_singleton t))] with s hs
    have seg (r : I) : p.subpath t s r ∈ U i :=
      h (show (s,r) ∈ u ×ˢ v from ⟨hs,hv (mem_univ _)⟩)
    refine propext ⟨step s t i ?_,step t s i seg⟩
    rw [← Path.symm_subpath]
    exact fun r => seg (unitInterval.symm r)
  have first : good 0 := by
    refine ⟨false,Path.refl _,fun t => by simpa using base false,?_⟩
    simpa only [Path.subpath_self] using Path.Homotopic.refl (Path.refl (p 0))
  have last : good 1 := (loc.apply_eq_of_preconnectedSpace 0 1) ▸ first
  obtain ⟨i,q,hq,h⟩ := last
  rw [Path.subpath_zero_one] at h
  have h' : p.Homotopic (q.cast p.source.symm p.target.symm) :=
    h.pathCast p.source.symm p.target.symm
  exact h'.trans (compareInside (sc i) hq (fun _ => base i))

end Cover

abbrev RoundSphere (n : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
abbrev S3 := RoundSphere 3
private abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
private def away (a : RoundSphere n) := ({a}ᶜ : Set (RoundSphere n))

private def chart (a : RoundSphere n) : ↥(away a) ≃ₜ Flat n := by
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have e := (stereographic' n a).toHomeomorphSourceTarget
  rw [stereographic'_source,stereographic'_target] at e
  exact e.trans (Homeomorph.Set.univ _)

private lemma oneChart (a : RoundSphere n) : IsSimplyConnected (away a) := by
  letI := (chart a).contractibleSpace
  exact inferInstanceAs (SimplyConnectedSpace ↥(away a))

private lemma overlap (hn : 1 < n) (a b : RoundSphere n) : IsPathConnected (away a ∩ away b) := by
  by_cases e : b = a
  · rw [e,inter_self]
    exact (oneChart a).isPathConnected
  let v : ↥(away a) := ⟨b,e⟩
  let f := chart a
  have h : IsPathConnected ({f v}ᶜ : Set (Flat n)) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (one_lt_rank_of_one_lt_finrank (by simpa [Flat] using hn)) _
  have image : (fun t => (f.symm t).val) '' ({f v}ᶜ : Set (Flat n)) = away a ∩ away b := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(f.symm t).property,fun he => ht ?_⟩
      change t = f v
      exact f.symm.injective (by rw [f.symm_apply_apply]; exact Subtype.ext he)
    · rintro ⟨hx,hb⟩
      refine ⟨f ⟨x,hx⟩,fun he => hb (congrArg Subtype.val (f.injective he)),?_⟩
      simp
  rw [← image]
  exact h.image (continuous_subtype_val.comp f.symm.continuous)

theorem roundSphereLoops (hn : 1 < n) (x : RoundSphere n) :
    Subsingleton (definition_9_13 x) := by
  let y : RoundSphere n := ⟨-x.val,by simpa [mem_sphere] using x.property⟩
  have ne : y ≠ x := by
    intro e
    have hn : -x.val = x.val := congrArg Subtype.val e
    have z : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      exact (congrArg (· + x.val) hn.symm).trans (neg_add_cancel _)
    exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero.mp z).resolve_left (by norm_num))
  let U : Bool → Set (RoundSphere n) := fun i => away (if i then y else x)
  have cover (z : RoundSphere n) : ∃ i, z ∈ U i := by
    by_cases h : z = x
    · subst z
      exact ⟨true,ne.symm⟩
    exact ⟨false,h⟩
  obtain ⟨a,ha,hb⟩ := (overlap hn x y).nonempty
  have base (i) : a ∈ U i := by cases i; exact ha; exact hb
  have null (p : BasedLoop a) : p.Homotopic (Path.refl a) :=
    coverLoop U (fun _ => isClosed_singleton.isOpen_compl) (fun _ => oneChart _) cover
      (fun _ _ => overlap hn _ _) base p
  letI : Subsingleton (definition_9_13 a) := by
    constructor
    intro b c
    obtain ⟨p,rfl⟩ := (p201_l08 a).1 b
    obtain ⟨q,rfl⟩ := (p201_l08 a).1 c
    exact ((p201_l08 a).2 p q).2 ((null p).trans (null q).symm)
  obtain ⟨p,_⟩ := (oneChart y).isPathConnected.joinedIn x ne.symm a hb
  exact (theorem_9_15_joined p).injective.subsingleton

theorem p203_l38 (x : S3) : Subsingleton (definition_9_13 x) :=
  roundSphereLoops (n := 3) (by decide) x
abbrev ThreeSphereHasTrivialLoopGroup := p203_l38

end
end Kinsey.TopologyOfSurfaces.Chapter09
