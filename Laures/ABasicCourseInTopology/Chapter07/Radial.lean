import Laures.ABasicCourseInTopology.Chapter07.Cells
import Laures.ABasicCourseInTopology.Chapter07.ProjectiveCells
import Laures.ABasicCourseInTopology.Chapter07.Mobius

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap NormedSpace Topology Set CategoryTheory
open scoped unitInterval

section
variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {n : ℕ}
  (f : C(↥(Rim n),X))

abbrev offOrigin (n : ℕ) := {y : ↥(Disk n) // 0 < ‖y.val‖}
def onRim (a : Rim n) : offOrigin n :=
  ⟨rimIn n a,show 0 < ‖a.val‖ by rw [rim_norm.mp a.property]; norm_num⟩
def old : C(X,↥(exterior f)) :=
  ⟨fun x => ⟨pushLeft f (rimIn n) x,(zero_lt_one : (0 : ℝ) < 1)⟩,
    (pushLeft f (rimIn n)).continuous.subtype_mk _⟩
def along : C(offOrigin n,↥(exterior f)) :=
  ⟨fun y => ⟨pushRight f (rimIn n) y.val,y.property⟩,
    ((pushRight _ _).continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem exteriorDesc (u : Rim n) (p : C(X,T)) (q : C(offOrigin n,T))
    (seam : ∀ a : Rim n, p (f a) = q (onRim a)) :
    ∃ r : C(↥(exterior f),T), (∀ x, r (old f x) = p x) ∧ (∀ y, r (along f y) = q y) := by
  classical
  let d : ↥(Disk n) → T := fun y => if h : 0 < ‖y.val‖ then q ⟨y,h⟩ else p (f u)
  have onPunctured (v : offOrigin n) : d v.val = q v := by
    unfold d
    rw [dif_pos v.property]
  let R : AttachCell f → T := Quot.lift (Sum.elim p d) (by
    intro _ _ h
    cases h with
    | glue a => exact (seam a).trans (onPunctured (onRim a)).symm)
  have c : ContinuousOn R (exterior f) := by
    apply (isQuotientMap_quot_mk.continuousOn_isOpen_iff (p152_l15 f).left).mpr
    rintro (x|y) h
    · apply ContinuousAt.continuousWithinAt
      change ContinuousAt (Sum.elim p d) (Sum.inl x)
      apply IsOpenEmbedding.inl.continuousAt_iff.mp
      exact p.continuous.continuousAt
    have e : IsOpen {y : ↥(Disk n) | 0 < ‖y.val‖} := isOpen_lt continuous_const continuous_subtype_val.norm
    have k : ContinuousOn d {y : ↥(Disk n) | 0 < ‖y.val‖} := by
      rw [continuousOn_iff_continuous_restrict]
      exact q.continuous.congr fun v => (onPunctured v).symm
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (Sum.elim p d) (Sum.inr y)
    apply IsOpenEmbedding.inr.continuousAt_iff.mp
    exact k.continuousAt (e.mem_nhds h)
  exact ⟨⟨_,c.restrict⟩,fun _ => rfl,onPunctured⟩

private def project (n : ℕ) : C(offOrigin n,↥(Rim n)) :=
  ⟨fun y => ⟨normalize y.val.val,rim_norm.mpr (norm_normalize (norm_pos_iff.mp y.property))⟩,
    by
      have c := continuous_subtype_val.comp (continuous_subtype_val (p := fun y : ↥(Disk n) => 0 < ‖y.val‖))
      exact ((c.norm.inv₀ fun y => y.property.ne').smul c).subtype_mk _⟩

lemma projectRim (a : Rim n) : project n (onRim a) = a :=
  Subtype.ext (normalize_eq_self_of_norm_eq_one (rim_norm.mp a.property))

private def expand (n : ℕ) : C(offOrigin n,C(I,offOrigin n)) :=
  ContinuousMap.curry (⟨fun z =>
    ⟨⟨(1-z.2.val) • normalize z.1.val.val + z.2.val • z.1.val.val,
      (convex_closedBall _ _) (rimIn n (project n z.1)).property z.1.val.property
        (sub_nonneg.mpr z.2.property.2) z.2.property.1 (sub_add_cancel _ _)⟩,
      norm_pos_iff.mpr (radial_nonzero _ (norm_pos_iff.mp z.1.property) _)⟩,by
      have h (z : offOrigin n × I) : ‖z.1.val.val‖ ≠ 0 := z.1.property.ne'
      dsimp [NormedSpace.normalize]
      fun_prop (disch := exact h _)⟩ : C(offOrigin n × I,offOrigin n))

-- Use the inverse of the overlap chart itself, not an unrelated inclusion of a
-- concentric sphere. Its radial homotopy also specifies the basepoint path.
def rimTrack :
    ((old f).comp f).Homotopy
      ((inc (show exterior f ∩ interiorCell f ⊆ exterior f from inter_subset_left)).comp
        (p153_l04 f).invFun) := by
  let inner : C(↥(Rim n),offOrigin n) := ⟨fun a =>
    ⟨⟨(Homeomorph.unitBall a.val).val,Metric.ball_subset_closedBall
      (Homeomorph.unitBall a.val).property⟩,by
      change 0 < ‖(Real.sqrt (1 + ‖a.val‖ ^ 2))⁻¹ • a.val‖
      rw [norm_smul,rim_norm.mp a.property,Real.norm_eq_abs]
      positivity⟩,by fun_prop⟩
  have proj (a : Rim n) : project n (inner a) = a := by
    apply Subtype.ext
    change normalize ((Real.sqrt (1 + ‖a.val‖ ^ 2))⁻¹ • a.val) = a.val
    rw [normalize_smul_of_pos (by positivity),normalize_eq_self_of_norm_eq_one (rim_norm.mp a.property)]
  exact {
    toFun := fun z => along f (expand n (inner z.2) z.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun a => by
      have h : expand n (inner a) 0 = onRim a := by
        apply Subtype.ext
        apply Subtype.ext
        change (1 - (0:I).val) • normalize (inner a).val.val +
          (0:I).val • (inner a).val.val = a.val
        simpa using (show normalize (inner a).val.val = a.val from congrArg Subtype.val (proj a))
      rw [h]
      exact Subtype.ext (figure_2_9 f a).symm
    map_one_left := fun a => by
      have h : expand n (inner a) 1 = inner a := by
        apply Subtype.ext
        apply Subtype.ext
        change (1 - (1:I).val) • normalize (inner a).val.val +
          (1:I).val • (inner a).val.val = (inner a).val.val
        simp
      rw [h]
      rfl }

theorem figure_7_10 (u : Rim n) :
    ∃ e : X ≃ₕ ↥(exterior f), e.toFun = old f := by
  obtain ⟨r,l,k⟩ := exteriorDesc f u (.id X) (f.comp (project n)) (by
    intro a; rw [ContinuousMap.comp_apply,projectRim]; rfl)
  let p : C(X,C(I,↥(exterior f))) := ⟨fun x => .const _ (old f x),
    continuous_of_continuous_uncurry _ ((old f).continuous.comp continuous_fst)⟩
  let q : C(offOrigin n,C(I,↥(exterior f))) :=
    ⟨fun y => (along f).comp (expand n y),continuous_of_continuous_uncurry _
      ((along f).continuous.comp (expand n).uncurry.continuous)⟩
  have fixed (a : Rim n) (t : I) : expand n (onRim a) t = onRim a := by
    apply Subtype.ext
    apply Subtype.ext
    change (1-t.val) • normalize a.val + t.val • a.val = a.val
    rw [normalize_eq_self_of_norm_eq_one (rim_norm.mp a.property),← add_smul,sub_add_cancel,one_smul]
  obtain ⟨H,L,K⟩ := exteriorDesc f u p q (by
    intro a
    apply ContinuousMap.ext
    intro t
    change old f (f a) = along f (expand n (onRim a) t)
    rw [fixed]
    exact Subtype.ext (figure_2_9 f a))
  have ends (z : ↥(exterior f)) : H z 0 = old f (r z) ∧ H z 1 = z := by
    rcases z with ⟨z,h⟩
    induction z using Quot.ind with
    | _ w =>
      cases w with
      | inl x =>
        change H (old f x) 0 = old f (r (old f x)) ∧ H (old f x) 1 = old f x
        rw [L,l]; exact ⟨rfl,rfl⟩
      | inr v =>
        let y : offOrigin n := ⟨v,h⟩
        change H (along f y) 0 = old f (r (along f y)) ∧ H (along f y) 1 = along f y
        rw [K,k]
        have z0 : expand n y 0 = onRim (project n y) :=
          Subtype.ext (Subtype.ext (by change (1-(0:I).val) • normalize y.val.val +
            (0:I).val • y.val.val = normalize y.val.val; simp))
        have z1 : expand n y 1 = y :=
          Subtype.ext (Subtype.ext (by change (1-(1:I).val) • normalize y.val.val +
            (1:I).val • y.val.val = y.val.val; simp))
        simp only [q,ContinuousMap.coe_mk,ContinuousMap.comp_apply,z0,z1,and_true]
        exact Subtype.ext (figure_2_9 f (project n y)).symm
  exact ⟨{ toFun := old f, invFun := r, left_inv := sameMap l,
           right_inv := ⟨⟨⟨fun z => H z.2 z.1,H.uncurry.continuous.comp continuous_swap⟩,
             fun z => (ends z).1,fun z => (ends z).2⟩⟩ },rfl⟩
abbrev PuncturedAttachmentRetract := @figure_7_10
end

lemma moveIso {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (j : Joined x y) (h : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let F := FundamentalGroupoid.map f
  let a : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm ⟦j.somePath⟧
  have e : (FundamentalGroup.map f y) ∘ a.conj =
      (F.mapIso a).conj ∘ (FundamentalGroup.map f x) := funext fun p => F.map_conj a p
  apply (Function.Bijective.of_comp_iff _ a.conj.bijective).mp
  rw [e]
  exact (F.mapIso a).conj.bijective.comp h

theorem p153_l06 {X : Type*} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    (f : C(↥(Rim (m+1)),X)) (z : ↥(exterior f ∩ interiorCell f)) :
    GroupPushout (FundamentalGroup.map (inc inter_subset_left) z)
      (FundamentalGroup.map (inc inter_subset_right) z)
      (FundamentalGroup.map (into (exterior f)) (inc inter_subset_left z))
      (FundamentalGroup.map (into (interiorCell f)) (inc inter_subset_right z)) := by
  apply corollary_7_2_7 (p152_l15 f)
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      let E := (p153_l04 f).trans ((Homeomorph.setCongr
        (show Rim 2 = UnitSphere 1 by ext; simp [UnitSphere,p032_l11,Rim,Metric.mem_sphere])).trans
          toRound.symm).toHomotopyEquiv
      exact joinsCircle E
    | succ k =>
      letI := theorem_7_2_8 (k+2) (by omega)
      haveI : SimplyConnectedSpace ↥(Rim (k+2+1)) := (Homeomorph.setCongr
        (show Rim (k+2+1) = UnitSphere (k+2) by
          ext; simp [UnitSphere,p032_l11,Rim,Metric.mem_sphere])).toHomotopyEquiv.simplyConnectedSpace
      letI := (p153_l04 f).simplyConnectedSpace
      exact PathConnectedSpace.joined
abbrev CellCoverGroupPushout := @p153_l06

theorem p153_l10 {X : Type} [TopologicalSpace X] (c : PairwiseJoined X) {m : ℕ}
    (hm : 2 ≤ m) (f : C(↥(Rim (m+1)),X)) (x : X) :
    Function.Bijective (FundamentalGroup.map (pushLeft f (rimIn (m+1))) x) := by
  letI : SimplyConnectedSpace ↥(Rim (m+1)) := by
    letI := theorem_7_2_8 m hm
    exact (Homeomorph.setCongr (show Rim (m+1) = UnitSphere m by
      ext; simp [UnitSphere,p032_l11,Rim,Metric.mem_sphere])).toHomotopyEquiv.simplyConnectedSpace
  letI := (p153_l04 f).simplyConnectedSpace
  letI := p152_l18_contract f
  let z := Classical.arbitrary ↥(exterior f ∩ interiorCell f)
  let u := inc inter_subset_left z
  let v := inc inter_subset_right z
  let P := corollary_7_2_7 (p152_l15 f) z PathConnectedSpace.joined
  let i := FundamentalGroup.map (into (exterior f)) u
  let j := FundamentalGroup.map (into (interiorCell f)) v
  have h : Function.Bijective i := by
    obtain ⟨d,⟨l,_⟩,_⟩ := P.desc (MonoidHom.id _) 1 (Subsingleton.elim _ _)
    have r : i.comp d = MonoidHom.id _ := P.ext
      (by rw [MonoidHom.comp_assoc,l]; rfl)
      (Subsingleton.elim _ _)
    exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun l),
      Function.RightInverse.surjective (DFunLike.congr_fun r)⟩
  obtain ⟨e,he⟩ := figure_7_10 f (Classical.arbitrary _)
  obtain ⟨H⟩ := e.right_inv
  have a : Joined u (e x) := (show Joined (e (e.invFun u)) u from ⟨H.evalAt u⟩).symm.trans
    ⟨(c (e.invFun u) x).somePath.map e.toFun.continuous⟩
  have b := moveIso (into (exterior f)) a h
  have t : Function.Bijective (FundamentalGroup.map ((into (exterior f)).comp e.toFun) x) := by
    have E : ⇑(FundamentalGroup.map ((into (exterior f)).comp e.toFun) x) =
        (FundamentalGroup.map (into (exterior f)) (e x)) ∘ (FundamentalGroup.map e.toFun x) := by
      funext p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rfl
    rw [E]; exact b.comp (corollary_7_1_17 e x).bijective
  rw [he] at t
  exact t
abbrev HighCellPreservesVertexGroup := @p153_l10

theorem exercise_7_3_123_finite (m : ℕ) (hm : 2 ≤ m) (x : RealProjective m) :
    ∃ e : AttachCell (rimLines m) ≃ₜ RealProjective (m+1),
      (∀ y, e (pushRight (rimLines m) (rimIn (m+1)) y) = capLine (m+1) y) ∧
      Function.Bijective (FundamentalGroup.map
        ((toContinuousMap e).comp (pushLeft (rimLines m) (rimIn (m+1)))) x) := by
  obtain ⟨e,h⟩ := exercise_7_3_123_cell m
  letI := theorem_7_2_8 m hm
  have hr : PairwiseJoined (RealProjective m) := by
    intro a b
    obtain ⟨u,rfl⟩ := (example_2_4_12 m).2.surjective a
    obtain ⟨v,rfl⟩ := (example_2_4_12 m).2.surjective b
    exact ⟨(PathConnectedSpace.somePath u v).map (example_2_4_12 m).2.continuous⟩
  let i := pushLeft (rimLines m) (rimIn (m+1))
  refine ⟨e,h,?_⟩
  have E : ⇑(FundamentalGroup.map ((toContinuousMap e).comp i) x) =
      FundamentalGroup.map (toContinuousMap e) (i x) ∘ FundamentalGroup.map i x := by
    funext p
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  rw [E]
  exact (corollary_7_1_17 e.toHomotopyEquiv (i x)).bijective.comp (p153_l10 hr hm _ x)
abbrev ProjectiveInclusionIso := exercise_7_3_123_finite

end Laures.ABasicCourseInTopology.Chapter07
