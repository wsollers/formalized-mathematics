import Kinsey.TopologyOfSurfaces.Chapter07.Covering
import Kinsey.TopologyOfSurfaces.Chapter07.Lattice
import Kinsey.TopologyOfSurfaces.Chapter03.Twist
import Mathlib.Topology.Covering.AddCircle

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Function Chapter03 Real
noncomputable section

lemma wrapCover : IsCoveringMap Wrap :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2*π) (by positivity))

def spiral : ↥(Ioo (0:ℝ) 4) → Circle := fun t => Wrap t.val

theorem figure_7_16 :
    IsLocalHomeomorph spiral ∧ Surjective spiral ∧ ¬ IsEvenlyCovered spiral 1 (spiral ⁻¹' {1}) := by
  refine ⟨wrapCover.isLocalHomeomorph.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    ?_,?_⟩
  · intro z
    obtain ⟨t,h⟩ := loop_surj z
    exact ⟨⟨t.val+(1:ℤ),by constructor <;> norm_cast <;> linarith [t.property.1,t.property.2]⟩,
      (p059_l17 _ _).trans h⟩
  · rintro ⟨d,U,hu,ho,hp,H,hH⟩
    have small (x : ↥(spiral ⁻¹' {1})) : ∃ i : Fin 3, x.val.val = (i.val:ℝ)+1 := by
      have hx : Wrap x.val.val = 1 := x.property
      obtain ⟨k,hk⟩ := (p059_l08 0 _).mp (p057_l18.1.trans hx.symm)
      rw [zero_add] at hk
      have hk' := x.val.property
      rw [hk] at hk'
      simp only [mem_Ioo] at hk'
      norm_cast at hk'
      refine ⟨⟨(k-1).toNat,by omega⟩,?_⟩
      rw [hk]
      change (k : ℝ) = ((k-1).toNat : ℝ) + 1
      norm_cast
      omega
    choose idx hi using small
    have hinj : Injective idx := by
      intro a b h
      exact Subtype.ext (Subtype.ext (by rw [hi a,h,hi b]))
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (ho.preimage wrapCover.continuous) 0
      (show Wrap 0 ∈ U by rw [p057_l18.1]; exact hu)
    let t := min r 1 / 2
    have ht : 0 < t := by unfold t; positivity
    have ht' : t < 1 := by unfold t; linarith [min_le_right r 1]
    have hu' : Wrap t ∈ U := sub (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
      unfold t; linarith [min_le_left r 1])
    have ev : IsEvenlyCovered spiral (Wrap t) (spiral ⁻¹' {1}) := ⟨d,U,hu',ho,hp,H,hH⟩
    let four : Fin 4 → ↥(spiral ⁻¹' {Wrap t}) := fun i =>
      ⟨⟨t+(i.val : ℤ),by
        have h : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
        push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩,p059_l17 _ _⟩
    have hf : Injective four := by
      intro i j hij
      have eq : t+(i.val : ℤ) = t+(j.val : ℤ) := congrArg (fun a => a.val.val) hij
      apply Fin.ext
      exact_mod_cast add_left_cancel eq
    have le := Fintype.card_le_of_injective
      (idx ∘ ev.fiberHomeomorph.symm ∘ four) (hinj.comp (ev.fiberHomeomorph.symm.injective.comp hf))
    simp at le
abbrev OpenSpiralLosesSheet := figure_7_16

theorem p169_l18 : IsCoveringMap Wrap ∧ ∀ z, Infinite ↥(Wrap ⁻¹' {z}) := by
  refine ⟨wrapCover,fun z => ?_⟩
  obtain ⟨t,rfl⟩ := figure_3_7.2.surjective z
  let f : ℤ → ↥(Wrap ⁻¹' {Wrap t}) := fun k => ⟨t+k,p059_l17 _ _⟩
  apply Infinite.of_injective f
  intro k j h
  have eq : t+k = t+j := congrArg Subtype.val h
  exact_mod_cast add_left_cancel eq
abbrev InfiniteCircleCover := p169_l18

lemma powerCover (n : ℕ) [NeZero n] : IsCoveringMap (fun z : Circle => z^n) := by
  let e := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  have hn := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1:ℝ) n).isCoveringMap
  have h := (hn.comp_homeomorph e.symm).homeomorph_comp e
  have law (z : AddCircle (1:ℝ)) : e (n • z) = e z ^ n := by
    simp only [e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_nsmul]
  convert h using 1
  funext z
  simp [law]

lemma twoRootsExist (z : Circle) : Nonempty (Bool ≃ ↥(doubleAngle ⁻¹' {z})) := by
  obtain ⟨w,rfl⟩ := double_surj z
  let f : Bool → ↥(doubleAngle ⁻¹' {doubleAngle w}) :=
    fun b => if b then ⟨w,rfl⟩ else ⟨-w,(double_fiber _ _).mpr (.inr rfl)⟩
  have hn : w ≠ -w := (Circle.neg_ne_self w).symm
  refine ⟨Equiv.ofBijective f ?_⟩
  constructor
  · intro a b
    cases a <;> cases b <;> simp [f,Subtype.ext_iff,hn,hn.symm]
  · rintro ⟨x,hx⟩
    rcases (double_fiber _ _).mp hx with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩

def twoRoots (z : Circle) : Bool ≃ ↥(doubleAngle ⁻¹' {z}) :=
  Classical.choice (twoRootsExist z)

theorem figure_7_17 :
    IsCoveringMap (fun z : Circle => z^4) ∧
      ∀ y : Circle, Nat.card ↥((fun z : Circle => z^4) ⁻¹' {y}) = 4 := by
  refine ⟨powerCover 4,fun y => ?_⟩
  have sq (z : Circle) : z^4 = doubleAngle (doubleAngle z) := by
    change z^(2*2) = (z^2)^2; rw [pow_mul]
  let f : Bool × Bool → ↥((fun z : Circle => z^4) ⁻¹' {y}) := fun b =>
    let u := twoRoots y b.1
    let v := twoRoots u.val b.2
    let root : doubleAngle v.val = u.val := v.property
    ⟨v.val,(sq _).trans ((congrArg doubleAngle root).trans u.property)⟩
  have bij : Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have hv : (twoRoots (twoRoots y a).val b).val = (twoRoots (twoRoots y c).val d).val :=
        congrArg Subtype.val h
      have he : a = c := (twoRoots y).injective (Subtype.ext (by
        exact (show doubleAngle (twoRoots (twoRoots y a).val b).val = (twoRoots y a).val
          from (twoRoots _ _).property).symm.trans ((congrArg doubleAngle hv).trans
            (twoRoots _ _).property)))
      subst c
      exact Prod.ext rfl ((twoRoots _).injective (Subtype.ext hv))
    · rintro ⟨z,hz⟩
      obtain ⟨a,ha⟩ := (twoRoots y).surjective ⟨doubleAngle z,(sq z).symm.trans hz⟩
      obtain ⟨b,hb⟩ := (twoRoots (twoRoots y a).val).surjective
        ⟨z,(congrArg Subtype.val ha).symm⟩
      have rootValue := congrArg Subtype.val hb
      exact ⟨(a,b),Subtype.ext rootValue⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp [Nat.card_eq_fintype_card]
abbrev ConnectedFourSheetCircle := figure_7_17

theorem figure_7_19 :
    IsCoveringMap (fun x : Circle × Circle => (x.1,doubleAngle x.2)) ∧
    ∀ y : Circle × Circle, Nat.card ↥((fun x : Circle × Circle => (x.1,doubleAngle x.2))
      ⁻¹' {y}) = 2 := by
  refine ⟨productCover Circle (show IsCoveringMap doubleAngle from powerCover 2),?_⟩
  rintro ⟨z,w⟩
  rw [Nat.card_congr (productFiber doubleAngle z w),← Nat.card_congr (twoRoots w)]
  simp [Nat.card_eq_fintype_card]
abbrev TorusDoubleProjection := figure_7_19

theorem exercise_7_12_cover :
    IsCoveringMap (fun x : Circle × ℝ => (x.1,Wrap x.2)) ∧
    ∀ y : Circle × Circle, Infinite ↥((fun x : Circle × ℝ => (x.1,Wrap x.2)) ⁻¹' {y}) := by
  refine ⟨productCover Circle wrapCover,?_⟩
  rintro ⟨z,w⟩
  letI := p169_l18.2 w
  exact Infinite.of_injective _ (productFiber Wrap z w).symm.injective
abbrev InfiniteTubeCover := exercise_7_12_cover

end
end Kinsey.TopologyOfSurfaces.Chapter07
