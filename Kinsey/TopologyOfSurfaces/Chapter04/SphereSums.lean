import Kinsey.TopologyOfSurfaces.Chapter04.ArbitrarySums
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Kinsey.TopologyOfSurfaces.Chapter02.Stereographic
import Mathlib.Analysis.Complex.Convex

/-!
The complement of any open disc of the sphere is a closed disc, by the planar
Schoenflies theorem. So the sphere is neutral for connected sums, whatever disc is
removed and however the rims are matched.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric Bornology
open Chapter10.Tiling (inside outside inside_connected outside_connected outside_unbounded
  inside_bounded inside_off outside_off loop_of_map fill_curve Loop)
noncomputable section

lemma punctured_disc : IsPreconnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} := by
  have : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} = Complex.exp '' {w | w.re < 0} := by
    ext z
    constructor
    · rintro ⟨h,k⟩
      refine ⟨Complex.log z,?_,Complex.exp_log h⟩
      change (Complex.log z).re < 0
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.mpr h) k
    · rintro ⟨w,hw,rfl⟩
      refine ⟨Complex.exp_ne_zero _,?_⟩
      rw [Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hw).trans_eq Real.exp_zero
  rw [this]
  exact (convex_halfSpace_re_lt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn

variable {T : Type*} [TopologicalSpace T]

/-- The curve formed by the rim of a disc of the sphere, seen from the centre of the disc. -/
lemma rest_inside [T2Space T] [CompactSpace T] (q : Patch T)
    (s : {y : T | y ≠ q.map ⟨0,by simp⟩} ≃ₜ ℂ) (h : Circle → ℂ) (hc : Continuous h)
    (hi : Injective h) (hr : ∀ w, (s.symm w : T) ∈ range (fun z => q.map (Chapter01.rim z)) ↔ w ∈ range h) :
    ∀ w, (s.symm w : T) ∉ q.core ↔ w ∈ inside (range h) ∪ range h := by
  have L : Loop (range h) := loop_of_map hc hi
  let O : Chapter01.Disc := ⟨0,by simp⟩
  let V : Set ℂ := {w | (s.symm w : T) ∈ q.core}
  let U : Set ℂ := {w | (s.symm w : T) ∉ range q.map}
  have sc : Continuous fun w => (s.symm w : T) := continuous_subtype_val.comp s.symm.continuous
  have oV : IsOpen V := q.openCore.preimage sc
  have oU : IsOpen U :=
    (isCompact_range q.embedding.continuous).isClosed.isOpen_compl.preimage sc
  have UV : Disjoint U V := disjoint_left.mpr fun w hu hv => hu (q.core_range hv)
  have edge {w : ℂ} (hw : w ∈ range h) : (s.symm w : T) ∉ q.core := by
    obtain ⟨z,hz⟩ := (hr w).mpr hw
    rw [← hz]; exact (q.edge z).property
  have cover {w : ℂ} (hw : w ∉ range h) : w ∈ U ∪ V := by
    by_cases k : (s.symm w : T) ∈ range q.map
    · obtain ⟨z,hz⟩ := k
      rcases (mem_closedBall_zero_iff.mp z.property).eq_or_lt with n | n
      · obtain ⟨u,rfl⟩ := rim_of n
        exact absurd ((hr w).mp ⟨u,hz⟩) hw
      · exact .inr ⟨z,n,hz⟩
    · exact .inl k
  have cV : IsPreconnected V := by
    let P : Set Chapter01.Disc := {z | z.val ≠ 0 ∧ ‖z.val‖ < 1}
    have cP : IsPreconnected P := by
      refine (IsInducing.subtypeVal.isPreconnected_image).mp ?_
      convert punctured_disc using 1
      ext z
      exact ⟨fun ⟨w,hw,e⟩ => e ▸ hw,fun hz => ⟨⟨z,mem_closedBall_zero_iff.mpr hz.2.le⟩,hz,rfl⟩⟩
    have off (z : P) : q.map z.val ≠ q.map O := fun e =>
      z.property.1 (congrArg Subtype.val (q.embedding.injective e))
    have : V = range fun z : P => s ⟨q.map z.val,off z⟩ := by
      ext w
      constructor
      · rintro ⟨z,hz,e⟩
        have n : z.val ≠ 0 := fun k => (s.symm w).property (by
          rw [← e]; exact congrArg q.map (Subtype.ext k))
        refine ⟨⟨z,n,hz⟩,?_⟩
        change s ⟨q.map z,_⟩ = w
        exact (s.eq_symm_apply).mp (Subtype.ext e)
      · rintro ⟨z,rfl⟩
        exact ⟨z.val,z.property.2,by rw [s.symm_apply_apply]⟩
    rw [this]
    haveI : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp cP
    exact isPreconnected_range (s.continuous.comp (Continuous.subtype_mk
      (q.embedding.continuous.comp continuous_subtype_val) _))
  have bounded : IsBounded Vᶜ := by
    let K : Set T := q.coreᶜ
    have cK : IsCompact K := q.openCore.isClosed_compl.isCompact
    have off (x : K) : x.val ≠ q.map O := fun e =>
      x.property (by rw [e]; exact ⟨O,by simp [O],rfl⟩)
    have : Vᶜ = range fun x : K => s ⟨x.val,off x⟩ := by
      ext w
      constructor
      · intro hw
        exact ⟨⟨_,hw⟩,(s.eq_symm_apply).mp rfl⟩
      · rintro ⟨x,rfl⟩ hv
        change (s.symm (s _) : T) ∈ q.core at hv
        rw [s.symm_apply_apply] at hv
        exact x.property hv
    rw [this]
    haveI := isCompact_iff_compactSpace.mp cK
    exact (isCompact_range (s.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))).isBounded
  have out : outside (range h) ⊆ V := by
    have sub : outside (range h) ⊆ U ∪ V := fun w hw => cover (outside_off hw)
    rcases (outside_connected L).isPreconnected.subset_or_subset oU oV UV sub with k | k
    · exact absurd (bounded.subset (k.trans UV.subset_compl_right)) (outside_unbounded L)
    · exact k
  have ins : inside (range h) ⊆ U := by
    have sub : inside (range h) ⊆ U ∪ V := fun w hw => cover (inside_off hw)
    rcases (inside_connected L).isPreconnected.subset_or_subset oU oV UV sub with k | k
    · exact k
    · obtain ⟨x,hx⟩ := (inside_connected L).nonempty
      obtain ⟨y,hy⟩ := (outside_connected L).nonempty
      have := cV.subset_or_subset (Chapter10.Tiling.inside_open L) (Chapter10.Tiling.outside_open L)
        (disjoint_left.mpr fun w a b => b (.inl a)) (fun w hw => by
          by_cases i : w ∈ inside (range h) ∪ range h
          · exact .inl (i.resolve_right fun c => edge c hw)
          · exact .inr i)
      rcases this with a | a
      · exact absurd (.inl (a (out hy))) hy
      · exact absurd (.inl hx) (a (k hx))
  intro w
  constructor
  · intro hw
    by_contra i
    exact hw (out i)
  · rintro (hw | hw)
    · exact fun k => ins hw (q.core_range k)
    · exact edge hw

/-- The complement of an open disc of the sphere is a closed disc whose rim has any
prescribed parametrization. -/
theorem sphere_rest [T2Space T] [CompactSpace T] (q : Patch T)
    (s : {y : T | y ≠ q.map ⟨0,by simp⟩} ≃ₜ ℂ) (φ : Circle ≃ₜ Circle) :
    ∃ e : q.rest ≃ₜ Chapter01.Disc, ∀ z, e (q.edge (φ z)) = Chapter01.rim z := by
  have off (z : Circle) : q.map (Chapter01.rim z) ≠ q.map ⟨0,by simp⟩ := fun e => by
    have := congrArg (fun z : Chapter01.Disc => (z : ℂ)) (q.embedding.injective e)
    exact Circle.coe_ne_zero z this
  let h : Circle → ℂ := fun z => s ⟨_,off (φ z)⟩
  have hc : Continuous h := s.continuous.comp (Continuous.subtype_mk
    ((continuous_subtype_val.comp q.edge_cont).comp φ.continuous) _)
  have hi : Injective h := fun u v e => φ.injective (rim_inj' (q.embedding.injective
    (congrArg Subtype.val (s.injective e))))
  have back (z : Circle) : (s.symm (h z) : T) = q.map (Chapter01.rim (φ z)) := by
    simp only [h,s.symm_apply_apply]
  have key := rest_inside q s h hc hi fun w => by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨u,rfl⟩ := φ.surjective z
      exact ⟨u,(s.eq_symm_apply).mp (Subtype.ext hz)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨φ z,(back z).symm⟩
  obtain ⟨E,cE,iE,rE,hE⟩ := fill_curve hc hi
  let g : Chapter01.Disc → q.rest := fun z =>
    ⟨s.symm (E z.val),(key _).mpr (rE.le ⟨_,z.property,rfl⟩)⟩
  have cg : Continuous g := Continuous.subtype_mk (continuous_subtype_val.comp
    (s.symm.continuous.comp (cE.comp_continuous continuous_subtype_val fun z => z.property))) _
  have ig : Injective g := fun u v e => Subtype.ext (iE u.property v.property
    (s.symm.injective (Subtype.ext (congrArg (fun y : q.rest => (y : T)) e))))
  have sg : Surjective g := fun y => by
    have n : y.val ≠ q.map ⟨0,by simp⟩ := fun e => y.property (by rw [e]; exact ⟨_,by simp,rfl⟩)
    have m : s ⟨y.val,n⟩ ∈ inside (range h) ∪ range h :=
      (key _).mp (by rw [s.symm_apply_apply]; exact y.property)
    obtain ⟨z,hz,e⟩ := rE.ge m
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    change (s.symm (E z) : T) = _
    rw [e,s.symm_apply_apply]
  let G : Chapter01.Disc ≃ₜ q.rest :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨ig,sg⟩) cg
  refine ⟨G.symm,fun z => ?_⟩
  rw [G.symm_apply_eq]
  refine Subtype.ext ?_
  change _ = (s.symm (E z) : T)
  rw [hE,back]; rfl

/-- Every point of the sphere has a plane as its complement. -/
lemma sphere_punctured (v : Chapter02.UnitTwoSphere) :
    Nonempty ({y : Chapter02.UnitTwoSphere | y ≠ v} ≃ₜ ℂ) := by
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have w : (-v.val) ∈ sphere (0 : Chapter02.Point 3) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_neg,hv]
  have ne : -v.val ≠ v.val := fun e => by
    have : v.val = 0 := by
      have h2 : (2:ℝ) • v.val = 0 := by rw [two_smul]; nth_rw 1 [← e]; simp
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [this,norm_zero] at hv; exact zero_ne_one hv
  obtain ⟨⟨f⟩,_⟩ := Chapter02.figure_2_16 hv ⟨⟨_,w⟩,ne⟩
  let j : {y : Chapter02.UnitTwoSphere | y ≠ v} ≃ₜ Chapter02.Puncture v.val :=
    Homeomorph.setCongr (Set.ext fun y => not_congr Subtype.ext_iff)
  let l : Chapter02.Point 2 ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Chapter02.Point,Chapter02.p013_l25])
  exact ⟨(j.trans f).trans l.toHomeomorph⟩

/-- Exercise 4.7, second part (p. 72, PDF 78): the sum of a surface with the sphere is the
surface again. Any closed discs may be removed and any matching of the rims is allowed. -/
theorem exercise_4_7_arbitrary {X : Type*} [TopologicalSpace X] (hX : Surface X) (p : Patch X)
    (q : Patch Chapter02.UnitTwoSphere) (φ : Circle ≃ₜ Circle) :
    Nonempty (definition_4_8 hX p071_l13 p q φ ≃ₜ X) := by
  obtain ⟨s⟩ := sphere_punctured (q.map ⟨0,by simp⟩)
  obtain ⟨e,he⟩ := sphere_rest q s φ
  exact restore_cap hX p _ e he
abbrev SumWithAnySphereDisc := @exercise_4_7_arbitrary

end
end Kinsey.TopologyOfSurfaces.Chapter04
