import Laures.ABasicCourseInTopology.Chapter07.Spheres
import Laures.ABasicCourseInTopology.Chapter07.Torus
import Laures.ABasicCourseInTopology.Chapter02.DiskCollapse
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.QuotientGroup

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Set Topology Metric

section Cell
variable {n : ℕ} {X : Type*} [TopologicalSpace X] (f : C(↥(Rim n),X))

def radius : C(AttachCell f,ℝ) :=
  pushDesc f (rimIn n) (ContinuousMap.const X 1)
    ⟨fun z => ‖z.val‖,continuous_subtype_val.norm⟩
    (funext fun z => (rim_norm.mp z.property).symm)

abbrev exterior := {z : AttachCell f | 0 < radius f z}
abbrev interiorCell := {z : AttachCell f | radius f z < 1}

theorem p152_l15 : TwoOpen (exterior f) (interiorCell f) :=
  ⟨isOpen_lt continuous_const (radius f).continuous,
    isOpen_lt (radius f).continuous continuous_const,
    eq_univ_of_forall fun z => (lt_or_ge 0 (radius f z)).imp_right
      fun e => lt_of_le_of_lt e zero_lt_one⟩
abbrev AttachedCellCover := @p152_l15

theorem p152_l16 : exterior f =
    ({pushRight f (rimIn n) ⟨0,disk_norm.mpr (by simp)⟩}ᶜ : Set (AttachCell f)) := by
  ext z
  constructor
  · intro h e
    change z = _ at e
    subst z
    exact lt_irrefl (0:ℝ) (by simpa using (show 0 < ‖(0 : Rn n)‖ from h))
  induction z using Quot.ind with
  | _ w =>
    cases w with
    | inl _ => exact fun _ => (zero_lt_one : (0 : ℝ) < 1)
    | inr y => exact fun h => norm_pos_iff.mpr (fun e =>
        h (congrArg (pushRight f (rimIn n)) (Subtype.ext e)))
abbrev RemoveCellCenter := @p152_l16

def enter (v : ↥(ball (0 : Rn n) 1)) : ↥(interiorCell f) :=
  ⟨pushRight f (rimIn n) ⟨v.val,ball_subset_closedBall v.property⟩,
    by change ‖v.val‖ < 1; simpa only [dist_zero_right] using mem_ball.mp v.property⟩

def p152_l18 : ↥(ball (0 : Rn n) 1) ≃ₜ ↥(interiorCell f) := by
  classical
  let Q := Quot.mk (Seam f (rimIn n))
  let d : ↥(Disk n) → Rn n := fun y => if ‖y.val‖ < 1 then y.val else 0
  let r : AttachCell f → Rn n := Quot.lift (Sum.elim (fun _ => 0) d) (by
    intro _ _ h
    cases h with
    | glue a => exact (if_neg (not_lt.mpr (rim_norm.mp a.property).ge)).symm)
  have re (v : ↥(ball (0 : Rn n) 1)) : r (enter f v).val = v.val :=
    if_pos (by simpa only [dist_zero_right] using mem_ball.mp v.property)
  have onto : Function.Surjective (enter f) := by
    rintro ⟨z,h⟩
    induction z using Quot.ind with
    | _ w =>
      cases w with
      | inl _ => exact (lt_irrefl (1 : ℝ) h).elim
      | inr v =>
        exact ⟨⟨v.val,by simpa [mem_ball] using (show ‖v.val‖ < 1 from h)⟩,rfl⟩
  let e := Equiv.ofBijective (enter f)
    ⟨fun a b h => Subtype.ext ((re a).symm.trans ((congrArg (fun z => r z.val) h).trans (re b))),onto⟩
  have co : Continuous (enter f) :=
    ((pushRight f (rimIn n)).continuous.comp
      (continuous_subtype_val.subtype_mk fun x => ball_subset_closedBall x.property)).subtype_mk _
  refine ⟨e,co,?_⟩
  have hq : IsQuotientMap Q := isQuotientMap_quot_mk
  apply (hq.restrictPreimage_isOpen (p152_l15 f).right).continuous_iff.mpr
  let g : X ⊕ ↥(Disk n) → Rn n := Sum.elim (fun _ => 0) Subtype.val
  have cg : Continuous g := continuous_const.sumElim continuous_subtype_val
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply (cg.comp continuous_subtype_val).congr
  rintro ⟨w,h⟩
  cases w with
  | inl _ => exact (lt_irrefl (1 : ℝ) h).elim
  | inr y =>
    let v : ↥(ball (0 : Rn n) 1) := ⟨y.val,by simpa [mem_ball] using (show ‖y.val‖ < 1 from h)⟩
    exact congrArg Subtype.val (e.symm_apply_apply v).symm
abbrev OpenCellChart := @p152_l18

theorem p152_l18_contract : ContractibleSpace ↥(interiorCell f) :=
  ((p152_l18 f).symm.trans Homeomorph.unitBall.symm).contractibleSpace
abbrev OpenCellContractible := @p152_l18_contract

def p153_l04 : ↥(exterior f ∩ interiorCell f) ≃ₕ ↥(Rim n) := by
  let e : Rn n ≃ₜ ↥(interiorCell f) := Homeomorph.unitBall.trans (p152_l18 f)
  let t : ↥(exterior f ∩ interiorCell f) ≃ₜ {y : ↥(interiorCell f) // y.val ∈ exterior f} := {
    toFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
    invFun := fun x => ⟨x.val.val,x.property,x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have he : e 0 = ⟨pushRight f (rimIn n) ⟨0,disk_norm.mpr (by simp)⟩,
      by change ‖(0 : Rn n)‖ < 1; simp⟩ := by
    apply Subtype.ext
    apply congrArg (pushRight f (rimIn n))
    apply Subtype.ext
    exact Homeomorph.coe_unitBall_apply_zero
  let s : {y : ↥(interiorCell f) // y.val ∈ exterior f} ≃ₜ {x : Rn n // x ≠ 0} :=
    e.symm.subtype fun y => by
      rw [p152_l16,ne_eq,e.symm_apply_eq,he,Subtype.ext_iff]
      rfl
  exact (t.trans s).toHomotopyEquiv.trans (example_6_3_10_radial n)
abbrev PuncturedOpenCell := @p153_l04

theorem p153_l14 : ((pushLeft f (rimIn n)).comp f).Nullhomotopic :=
  (exercise_6_3_104 _).mpr ⟨pushRight f (rimIn n),ContinuousMap.ext fun a => (figure_2_9 f a).symm⟩
abbrev AttachedBoundaryContracts := @p153_l14

end Cell

section Relations
open Equiv Equiv.Perm Subgroup

abbrev p153_l19 := @Equiv.Perm.isConj_swap
abbrev TranspositionsConjugate := @p153_l19
abbrev p153_l20 := @Equiv.Perm.closure_isSwap
abbrev TranspositionsGenerate := @p153_l20

theorem p153_l21 {α : Type*} [DecidableEq α] [Finite α] {σ : Perm α} (h : σ.IsSwap) :
    normalClosure ({σ} : Set (Perm α)) = ⊤ ∧ Nat.card (zpowers σ) = 2 := by
  refine ⟨?_,(Nat.card_zpowers _).trans h.orderOf⟩
  obtain ⟨x,y,hxy,rfl⟩ := h
  rw [eq_top_iff,← closure_isSwap,closure_le]
  rintro _ ⟨a,b,hab,rfl⟩
  obtain ⟨c,e⟩ := isConj_iff.mp (isConj_swap hxy hab)
  rw [← e]
  let N := normalClosure ({swap x y} : Set (Perm α))
  exact (inferInstance : N.Normal).conj_mem _ (subset_normalClosure (Set.mem_singleton _)) _
abbrev NormalGenerationBySwap := @p153_l21

theorem p153_l18 :
    ¬ (zpowers (swap (0 : Fin 3) 1)).Normal := by
  intro h
  have e := (p153_l21 (σ := swap (0 : Fin 3) 1) ⟨0,1,by decide,rfl⟩)
  have t : zpowers (swap (0 : Fin 3) 1) = ⊤ := top_unique (by
    rw [← e.1]
    exact normalClosure_le_normal (singleton_subset_iff.mpr (mem_zpowers _)))
  have q := e.2
  rw [t,Subgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at q
  norm_num [Nat.factorial] at q
abbrev CyclicNeedNotBeNormal := p153_l18

variable {W U V : Type} [Group W] [Group U] [Group V]

theorem p153_l15 [Subsingleton V] (a : W →* U) (b : W →* V) :
    GroupPushout a b (QuotientGroup.mk' (normalClosure (a.range : Set U))) 1 := by
  let N := normalClosure (a.range : Set U)
  constructor
  · exact MonoidHom.ext fun w =>
      (QuotientGroup.eq_one_iff (N := N) (a w)).mpr (subset_normalClosure ⟨w,rfl⟩)
  intro T _ f g e
  have one (v) : g v = 1 := by rw [Subsingleton.elim v 1,map_one]
  have h : N ≤ f.ker := normalClosure_le_normal (by
    rintro _ ⟨w,rfl⟩
    exact (DFunLike.congr_fun e w).trans (one _))
  let inducedMap := QuotientGroup.lift N f h
  refine ⟨inducedMap,⟨rfl,MonoidHom.ext fun v => inducedMap.map_one.trans (one v).symm⟩,?_⟩
  intro candidate agrees
  apply QuotientGroup.monoidHom_ext
  exact agrees.1
abbrev KillBoundaryImage := @p153_l15

theorem p153_l09 [Subsingleton V] [Subsingleton W] (a : W →* U) (b : W →* V) :
    GroupPushout a b (MonoidHom.id U) 1 := by
  constructor
  · exact MonoidHom.ext fun w => by rw [Subsingleton.elim w 1]; simp
  intro T _ f g _
  exact ⟨f,⟨rfl,MonoidHom.ext fun v => by rw [Subsingleton.elim v 1]; simp⟩,fun _ q => q.1⟩
abbrev TrivialBoundaryAndCell := @p153_l09

def multiple (a : ℤ) : Z →* Z where
  toFun x := Multiplicative.ofAdd (a*x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [mul_add]
def residue (a : ℤ) : Z →* Multiplicative (ZMod a.natAbs) :=
  (Int.castAddHom (ZMod a.natAbs)).toMultiplicative

lemma residueRange (a : ℤ) : (residue a).ker = (multiple a).range := by
  ext x
  change ((x.toAdd : ZMod a.natAbs) = 0) ↔ ∃ y : Z, Multiplicative.ofAdd (a*y.toAdd) = x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
  exact ⟨fun ⟨m,h⟩ => ⟨Multiplicative.ofAdd m,congrArg Multiplicative.ofAdd h.symm⟩,
    fun ⟨y,h⟩ => ⟨y.toAdd,congrArg Multiplicative.toAdd h.symm⟩⟩

def p153_l25 (a : ℤ) :
    (Z ⧸ normalClosure ((multiple a).range : Set Z)) ≃* Multiplicative (ZMod a.natAbs) := by
  have h : normalClosure ((multiple a).range : Set Z) = (residue a).ker := by
    rw [residueRange,normalClosure_eq_self]
  refine (QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective (residue a) ?_)
  intro x
  obtain ⟨y,e⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨Multiplicative.ofAdd y,congrArg Multiplicative.ofAdd e⟩
abbrev CyclicRelationQuotient := p153_l25

def slope (a b : ℤ) : Z × Z →* Z :=
  ((multiple a).comp (MonoidHom.fst _ _)) * ((multiple b).comp (MonoidHom.snd _ _))

theorem p161_l08 (a b : ℤ) :
    GroupPushout (MonoidHom.snd Z Z) (slope a b)
      ((residue a).comp (multiple b)) (residue a) := by
  have zero (u : Z) : residue a (multiple a u) = 1 :=
    MonoidHom.mem_ker.mp (by rw [residueRange]; exact ⟨u,rfl⟩)
  constructor
  · apply MonoidHom.ext
    rintro ⟨u,v⟩
    change residue a (multiple b v) = residue a (multiple a u * multiple b v)
    rw [map_mul,zero,one_mul]
  intro T _ f g e
  have rel (u v : Z) : f v = g (multiple a u * multiple b v) := DFunLike.congr_fun e (u,v)
  have h : (residue a).ker ≤ g.ker := by
    rw [residueRange]
    rintro _ ⟨u,rfl⟩
    simpa [MonoidHom.mem_ker] using (rel u 1).symm
  have surj : Function.Surjective (residue a) := by
    intro x
    obtain ⟨y,p⟩ := ZMod.intCast_surjective x.toAdd
    exact ⟨Multiplicative.ofAdd y,congrArg Multiplicative.ofAdd p⟩
  let E := QuotientGroup.quotientKerEquivOfSurjective (residue a) surj
  let d := (QuotientGroup.lift _ g h).comp E.symm.toMonoidHom
  have q (z : Z) : d (residue a z) = g z := by
    change QuotientGroup.lift _ g h (E.symm (E (QuotientGroup.mk z))) = _
    rw [E.symm_apply_apply]; rfl
  refine ⟨d,⟨MonoidHom.ext fun v => (q (multiple b v)).trans ?_,MonoidHom.ext q⟩,?_⟩
  · simpa using (rel 1 v).symm
  intro l hl
  apply MonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := surj x
  exact (DFunLike.congr_fun hl.2 z).trans (q z).symm
abbrev HeegaardGroupPushout := p161_l08

end Relations
end Laures.ABasicCourseInTopology.Chapter07
