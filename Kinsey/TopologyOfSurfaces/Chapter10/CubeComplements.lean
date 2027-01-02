import Kinsey.TopologyOfSurfaces.Chapter09.Cycles
import Kinsey.TopologyOfSurfaces.Chapter10.Balls
import Mathlib.Analysis.Convex.GaugeRescale

/-! If removing one point leaves a space without reduced homology, so does removing an
embedded cube or ball, however wildly it is embedded. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.Removal
open Set unitInterval Filter Topology Chapter09.Small Chapter02
noncomputable section
variable {R : Type*} [CommRing R] {X L K : Type*} [TopologicalSpace X] [TopologicalSpace L]
  [TopologicalSpace K] {n : ℕ}

/-- All reduced homology vanishes. -/
def Acyclic (R : Type*) [CommRing R] (A : Set X) := ∀ n, Clear R A n

/-- The points met by a chain. -/
def carrier (c : Ch R n X) : Set X := ⋃ f ∈ c.support, range f
lemma carrier_compact (c : Ch R n X) : IsCompact (carrier c) :=
  c.support.isCompact_biUnion fun f _ => isCompact_range f.continuous
lemma carrier_on {c : Ch R n X} {A : Set X} : c ∈ On R A n ↔ carrier c ⊆ A := by
  constructor
  · intro h
    exact iUnion₂_subset fun f hf => range_subset_iff.mpr (h hf)
  · intro h f hf w
    exact h (mem_biUnion hf (mem_range_self w))

/-- Gluing along a parameter: if every level set has acyclic complement, so has the whole. -/
theorem acyclic_levels [T2Space X] [CompactSpace L] {h : L → X} (hc : Continuous h)
    (hi : Function.Injective h) {τ : L → I} (ht : Continuous τ)
    (level : ∀ t, Acyclic R (h '' (τ ⁻¹' {t}))ᶜ) : Acyclic R (range h)ᶜ := by
  intro n z hz
  let A (J : Set I) : Set X := (h '' (τ ⁻¹' J))ᶜ
  have opens {J : Set I} (hJ : IsClosed J) : IsOpen (A J) :=
    (((hJ.preimage ht).isCompact).image hc).isClosed.isOpen_compl
  have whole (J : Set I) : (range h)ᶜ ⊆ A J := compl_subset_compl.mpr (image_subset_range _ _)
  have anti {J J' : Set I} (s : J ⊆ J') : A J' ⊆ A J :=
    compl_subset_compl.mpr (image_mono (preimage_mono s))
  have near (t : I) : ∃ W : Set I, IsOpen W ∧ t ∈ W ∧ z ∈ Bounds R (A W) n := by
    obtain ⟨e,he,eq⟩ := level t n (cyc_mono (whole {t}) hz)
    have comp : IsCompact (τ '' (h ⁻¹' carrier e)) :=
      ((carrier_compact e).isClosed.preimage hc).isCompact.image ht
    refine ⟨(τ '' (h ⁻¹' carrier e))ᶜ,comp.isClosed.isOpen_compl,?_,e,?_,eq⟩
    · rintro ⟨x,hx,rfl⟩
      exact carrier_on.mp he hx ⟨x,rfl,rfl⟩
    · refine carrier_on.mpr ?_
      rintro y hy ⟨x,hx,rfl⟩
      exact hx ⟨x,hy,rfl⟩
  choose W oW inW goodW using near
  obtain ⟨s,s0,mono,⟨N,hN⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval oW
    (fun t _ => mem_iUnion.mpr ⟨t,inW t⟩)
  have piece (k : ℕ) : z ∈ Bounds R (A (Icc (s k) (s (k+1)))) n := by
    obtain ⟨i,hi⟩ := cover k
    exact bounds_mono (anti hi) (goodW i)
  have upto (k : ℕ) : z ∈ Bounds R (A (Icc 0 (s k))) n := by
    induction k with
    | zero =>
      rw [s0]
      exact bounds_mono (anti (by rw [Icc_self]; exact singleton_subset_iff.mpr (inW 0))) (goodW 0)
    | succ k ih =>
      obtain ⟨a,ha,ea⟩ := ih
      obtain ⟨b,hb,eb⟩ := piece k
      have cup : A (Icc 0 (s k)) ∪ A (Icc (s k) (s (k+1))) = A {s k} := by
        unfold A
        rw [← compl_inter,← image_inter hi,← preimage_inter]
        congr 3
        ext t
        simp only [mem_inter_iff,mem_Icc,mem_singleton_iff]
        exact ⟨fun h => le_antisymm h.1.2 h.2.1,fun h => by
          subst h
          exact ⟨⟨s0 ▸ mono (Nat.zero_le k),le_rfl⟩,le_rfl,mono (Nat.le_succ k)⟩⟩
      have cap : A (Icc 0 (s k)) ∩ A (Icc (s k) (s (k+1))) = A (Icc 0 (s (k+1))) := by
        unfold A
        rw [← compl_union,← image_union,← preimage_union,
          Icc_union_Icc_eq_Icc (s0 ▸ mono (Nat.zero_le k)) (mono (Nat.le_succ k))]
      have g := glue (opens isClosed_Icc) (opens isClosed_Icc) ha hb (ea.trans eb.symm) (by
        rw [cup]
        refine level _ _ ⟨Submodule.sub_mem _ (on_mono (anti ?_) ha) (on_mono (anti ?_) hb),?_⟩
        · exact singleton_subset_iff.mpr ⟨s0 ▸ mono (Nat.zero_le k),le_rfl⟩
        · exact singleton_subset_iff.mpr ⟨le_rfl,mono (Nat.le_succ k)⟩
        · change bd (a-b) = 0
          rw [bd_sub,ea,eb,sub_self])
      rwa [ea,cap] at g
  have full := upto N
  rw [hN N le_rfl] at full
  have e : A (Icc 0 1) = (range h)ᶜ := by
    unfold A
    rw [show (Icc 0 1 : Set I) = univ from eq_univ_of_forall fun t => ⟨t.2.1,t.2.2⟩,
      preimage_univ,image_univ]
  rwa [e] at full

/-- The complement of a cube. -/
theorem acyclic_cube [T2Space X] (point : ∀ p : X, Acyclic R ({p}ᶜ : Set X)) :
    ∀ (m : ℕ) {h : (Fin m → I) → X}, Continuous h → Function.Injective h → Acyclic R (range h)ᶜ
  | 0,h,_,_ => by
    have e : range h = {h fun _ => 0} := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => hx ▸ congrArg h (Subsingleton.elim _ _),fun hy => ⟨_,hy.symm⟩⟩
    rw [e]; exact point _
  | m+1,h,hc,hi => by
    refine acyclic_levels (τ := fun x => x 0) hc hi (continuous_apply 0) fun t => ?_
    have c : Continuous fun y : Fin m → I => (Fin.cons t y : Fin (m+1) → I) :=
      continuous_pi fun i => Fin.cases continuous_const (fun i => continuous_apply i) i
    have k := acyclic_cube point m (hc.comp c) (hi.comp (Fin.cons_right_injective (α := fun _ => I) t))
    rw [range_comp] at k
    convert k using 4
    ext x
    exact ⟨fun hx => ⟨Fin.tail x,by rw [← show x 0 = t from hx]; exact Fin.cons_self_tail x⟩,
      fun ⟨y,hy⟩ => hy ▸ rfl⟩

lemma cube_solid (m : ℕ) : Nonempty ((Fin m → I) ≃ₜ Solid m) := by
  let C : Set (Point m) := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
  have coord (i : Fin m) : Continuous fun x : Point m => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have convex : Convex ℝ C := by
    intro x hx y hy a b ha hb ab i
    exact (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb ab
  have closed : IsClosed C := by
    rw [show C = ⋂ i, (fun x : Point m => x i) ⁻¹' Icc 0 1 by ext; simp [C]]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (coord i)
  let j : C ≃ₜ (Fin m → I) := {
    toFun := fun x i => ⟨x.1 i,x.2 i⟩
    invFun := fun y => ⟨WithLp.toLp 2 fun i => (y i : ℝ),fun i => (y i).2⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
    continuous_toFun := continuous_pi fun i => ((coord i).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _ }
  have compact : IsCompact C := isCompact_iff_compactSpace.mpr j.symm.compactSpace
  have inner : (interior C).Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ => 1/2,interior_maximal (s := C)
      (t := ⋂ i, (fun x : Point m => x i) ⁻¹' Ioo 0 1) ?_ ?_ ?_⟩
    · intro x hx i
      exact Ioo_subset_Icc_self (mem_iInter.mp hx i)
    · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (coord i)
    · refine mem_iInter.mpr fun i => ?_
      change (1/2:ℝ) ∈ Ioo (0:ℝ) 1
      norm_num
  obtain ⟨e,_,body,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex inner
    compact.isBounded
  rw [closed.closure_eq] at body
  exact ⟨j.symm.trans ((e.image C).trans (Homeomorph.setCongr body))⟩

/-- The complement of a closed ball. -/
theorem acyclic_solid [T2Space X] (point : ∀ p : X, Acyclic R ({p}ᶜ : Set X)) {m : ℕ}
    {h : Solid m → X} (hc : Continuous h) (hi : Function.Injective h) : Acyclic R (range h)ᶜ := by
  obtain ⟨e⟩ := cube_solid m
  have k := acyclic_cube (R := R) point m (hc.comp e.continuous) (hi.comp e.injective)
  rwa [range_comp,e.surjective.range_eq,image_univ] at k

end
end Kinsey.TopologyOfSurfaces.Chapter10.Removal
