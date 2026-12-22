import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds
import Mathlib.Topology.Connected.Clopen

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set
open scoped Classical
noncomputable section

/-- Two copies of the torus with every point but the chosen one identified. -/
structure Doubled where
  coord : Torus
  tag : Bool
  ordinary : tag = true → coord = (1,1)

namespace Doubled

def point : Torus := (1,1)

def sheet (b : Bool) (x : Torus) : Doubled :=
  ⟨x,if x = point then b else false,by
    intro h
    change x = point
    by_contra hn
    simp [hn] at h⟩

instance : TopologicalSpace Doubled where
  IsOpen U := ∀ b, IsOpen (sheet b ⁻¹' U)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hu hv b := (hu b).inter (hv b)
  isOpen_sUnion S h b := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hu => h U hu b

lemma continuous_sheet (b : Bool) : Continuous (sheet b) :=
  continuous_def.mpr fun _ hu => hu b

lemma continuous_coord : Continuous coord :=
  continuous_def.mpr fun _ hu _ => hu

lemma recover (x : Doubled) : sheet x.tag x.coord = x := by
  obtain ⟨x,b,h⟩ := x
  cases b with
  | false => simp [sheet]
  | true => simp [sheet,point,h rfl]

lemma open_sheet (b : Bool) : IsOpenMap (sheet b) := by
  intro U hu c
  have inj : Function.Injective (sheet b) := fun _ _ e => congrArg coord e
  by_cases h : b = c
  · subst c
    rwa [preimage_image_eq _ inj]
  have eq : sheet c ⁻¹' (sheet b '' U) = U \ {point} := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      have he : y = x := congrArg coord e
      subst y
      refine ⟨hy,fun hx => h ?_⟩
      change x = point at hx
      simpa [sheet,hx] using congrArg tag e
    · rintro ⟨hx,hn⟩
      change x ≠ point at hn
      exact ⟨x,hx,by simp [sheet,hn]⟩
  rw [eq]
  exact hu.sdiff isClosed_singleton

lemma round (x : Doubled) : RoundAt 2 x := by
  obtain ⟨U,hU,hx,⟨e⟩⟩ := p071_l27.2 x.coord
  let b := x.tag
  have sub (y : ↥(sheet b '' U)) : coord y.val ∈ U := by
    obtain ⟨z,hz,e⟩ := y.property
    rw [← e]
    exact hz
  let f : ↥(sheet b '' U) ≃ₜ U :=
    { toFun := fun y => ⟨coord y.val,sub y⟩
      invFun := fun z => ⟨sheet b z.val,mem_image_of_mem _ z.property⟩
      left_inv := by
        rintro ⟨_,z,hz,rfl⟩
        rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_coord.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_sheet b).comp continuous_subtype_val).subtype_mk _ }
  exact ⟨_,open_sheet b U hU,⟨_,hx,recover x⟩,⟨f.trans e⟩⟩

lemma cover : range (sheet false) ∪ range (sheet true) = univ := by
  refine eq_univ_of_forall fun x => ?_
  have h := recover x
  cases e : x.tag <;> rw [e] at h
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨_,h⟩

lemma compact : CompactSpace Doubled := by
  constructor
  rw [← cover]
  exact (isCompact_range (continuous_sheet false)).union (isCompact_range (continuous_sheet true))

lemma connected : PreconnectedSpace Doubled := by
  constructor
  rw [← cover]
  let y : Torus := (-1,1)
  have hn : y ≠ point := fun e => Circle.neg_ne_self 1 (congrArg Prod.fst e)
  exact (isPreconnected_range (continuous_sheet false)).union (sheet false y)
    (mem_range_self _) ⟨y,by simp [sheet,hn]⟩ (isPreconnected_range (continuous_sheet true))

end Doubled

open Doubled

theorem p070_l21 : (∀ x : Doubled, RoundAt 2 x) ∧ ¬ T2Space Doubled := by
  refine ⟨Doubled.round,fun ht => ?_⟩
  letI := ht
  have hn : sheet false point ≠ sheet true point := fun e => by
    simpa [sheet] using congrArg tag e
  obtain ⟨U,V,hu,hv,ha,hb,hd⟩ := t2_separation hn
  have eq : (sheet false ⁻¹' U) ∩ (sheet true ⁻¹' V) = {point} := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      change x = point
      by_contra h
      have e : sheet false x = sheet true x := by simp [sheet,h]
      exact disjoint_left.mp hd hx (show sheet false x ∈ V by rw [e]; exact hy)
    · rintro rfl
      exact ⟨ha,hb⟩
  have ho := (hu.preimage (continuous_sheet false)).inter (hv.preimage (continuous_sheet true))
  rw [eq] at ho
  have hc : IsClopen ({point} : Set Torus) := ⟨isClosed_singleton,ho⟩
  letI : Nontrivial Torus :=
    ⟨⟨(-1,1),point,fun e => Circle.neg_ne_self 1 (congrArg Prod.fst e)⟩⟩
  exact singleton_ne_univ _ (hc.eq_univ (singleton_nonempty _))
abbrev LocalDiscsDoNotForceHausdorff := p070_l21

end
end Kinsey.TopologyOfSurfaces.Chapter04
