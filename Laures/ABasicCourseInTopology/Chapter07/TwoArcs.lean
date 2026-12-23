import Laures.ABasicCourseInTopology.Chapter07.Marks
import Laures.ABasicCourseInTopology.Chapter07.Circle
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 CategoryTheory Set
open scoped unitInterval

theorem p140_l18 {X D : Type*} [TopologicalSpace X] [Groupoid D] {U V : Set X}
    (o : TwoOpen U V) (h : Disjoint U V)
    (F : PathGroupoid ↥U ⥤ D) (G : PathGroupoid ↥V ⥤ D) :
    ∃! H : PathGroupoid X ⥤ D, inclusion U ⋙ H = F ∧ inclusion V ⋙ H = G := by
  apply theorem_7_2_4 o
  have empty (x : PathGroupoid ↥(U ∩ V)) : False :=
    disjoint_left.mp h x.as.property.1 x.as.property.2
  exact Functor.hext (fun x => (empty x).elim) (fun x _ _ => (empty x).elim)
abbrev SumByDisjointOpenCover := @p140_l18

abbrev north := Wrap (1/4)
abbrev south := Wrap (-1/4)
abbrev upper : Set Circle := {z | z ≠ south}
abbrev lower : Set Circle := {z | z ≠ north}
abbrev signs : Set Circle := {-1,1}

lemma turns_half : Wrap (1/2) = -1 := by
  rw [wrap_exp,show 2 * Real.pi * (1/2) = Real.pi by ring]
  apply Circle.coe_injective
  simp [Circle.coe_exp,Complex.exp_pi_mul_I]

private lemma nonperiod {a b : ℝ} (l : b < a) (r : a < b+1) : Wrap a ≠ Wrap b := by
  intro h
  obtain ⟨k,hk⟩ := (p125_l36 _ _).mp h
  have p : (0 : ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have q : k < (1 : ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega

theorem example_7_2_6_cover :
    TwoOpen upper lower ∧ ContractibleSpace ↥upper ∧ ContractibleSpace ↥lower := by
  have c (a : ℝ) : ContractibleSpace {z : Circle // z ≠ Wrap a} := by
    letI := (convex_Ioo a (a+1)).contractibleSpace (nonempty_Ioo.mpr (by linarith))
    exact (p125_l38 a).symm.contractibleSpace
  refine ⟨⟨isClosed_singleton.isOpen_compl,isClosed_singleton.isOpen_compl,
    eq_univ_of_forall ?_⟩,c _,c _⟩
  intro z
  by_cases h : z = south
  · exact Or.inr (h.trans_ne (nonperiod (a := 1/4) (b := -1/4) (by norm_num) (by norm_num)).symm)
  exact Or.inl h
abbrev TwoPunctureCover := example_7_2_6_cover

private lemma reaches {l r a t : ℝ} (ha : a ∈ Ioo l r) (ht : t ∈ Ioo l r)
    (h : Wrap a ∈ signs) (p : ∀ u ∈ Ioo l r, Wrap u ∈ upper ∩ lower)
    (x : ↥(upper ∩ lower)) (e : Wrap t = x.val) :
    ∃ y : ↥(upper ∩ lower), y.val ∈ signs ∧ Joined y x := by
  let f : ↥(Ioo l r) → ↥(upper ∩ lower) := fun u => ⟨Wrap u.val,p _ u.property⟩
  have hf : Continuous f := (Wrap.continuous.comp continuous_subtype_val).subtype_mk _
  letI := (convex_Ioo l r).contractibleSpace ⟨a,ha⟩
  refine ⟨f ⟨a,ha⟩,h,?_⟩
  have E : f ⟨t,ht⟩ = x := Subtype.ext e
  rw [← E]
  exact ⟨(PathConnectedSpace.somePath (⟨a,ha⟩ : Ioo l r) ⟨t,ht⟩).map hf⟩

theorem example_7_2_6_hits : Hits signs upper ∧ Hits signs lower ∧ Hits signs (upper ∩ lower) := by
  letI := example_7_2_6_cover.2.1
  letI := example_7_2_6_cover.2.2
  have l : 1 ∈ upper := by
    change (1 : Circle) ≠ Wrap (-1/4)
    rw [← wrap_zero]; exact nonperiod (by norm_num) (by norm_num)
  have r : 1 ∈ lower := by
    change (1 : Circle) ≠ Wrap (1/4)
    rw [← wrap_zero]; exact (nonperiod (by norm_num) (by norm_num)).symm
  refine ⟨fun x => ⟨⟨1,l⟩,by simp [signs],PathConnectedSpace.joined _ x⟩,
    fun x => ⟨⟨1,r⟩,by simp [signs],PathConnectedSpace.joined _ x⟩,?_⟩
  intro x
  let y : ↥upper := ⟨x.val,x.property.1⟩
  let t := (p125_l38 (-1/4)).symm y
  have e : Wrap t.val = x.val := congrArg Subtype.val ((p125_l38 (-1/4)).apply_symm_apply y)
  rcases lt_trichotomy t.val (1/4) with h|h|h
  · refine reaches (l := -1/4) (r := 1/4) (a := 0) (by norm_num) ⟨t.property.1,h⟩
      (by simp [signs]) ?_ x e
    rintro u ⟨a,b⟩
    exact ⟨nonperiod a (by linarith),(nonperiod b (by linarith)).symm⟩
  · exact (x.property.2 (e.symm.trans (congrArg Wrap h))).elim
  refine reaches (l := 1/4) (r := -1/4+1) (a := 1/2) (by norm_num) ⟨h,t.property.2⟩
    (by rw [turns_half]; exact Set.mem_insert _ _) ?_ x e
  rintro u ⟨a,b⟩
  exact ⟨nonperiod (by linarith) b,nonperiod a (by linarith)⟩
abbrev SignsHitAllArcs := example_7_2_6_hits

theorem example_7_2_6 :
    IsPushout (C := Grpd.{0,0})
      (Z := Grpd.of (Marked (over signs (upper ∩ lower))))
      (X := Grpd.of (Marked (over signs upper))) (Y := Grpd.of (Marked (over signs lower)))
      (P := Grpd.of (Marked (mark signs)))
      (mLeft signs upper lower) (mRight signs upper lower) (mInc signs upper) (mInc signs lower) :=
  corollary_7_2_5 signs example_7_2_6_cover.1 example_7_2_6_hits.1
    example_7_2_6_hits.2.1 example_7_2_6_hits.2.2
abbrev CircleOnTwoObjects := example_7_2_6

private abbrev Both := ↥(upper ∩ lower)
private def angle : C(Both,ℝ) :=
  ⟨fun z => ((p125_l38 (-1/4)).symm ⟨z.val,z.property.1⟩).val,by fun_prop⟩

private lemma angle_spec (z : Both) :
    Wrap (angle z) = z.val ∧ angle z ∈ Ioo (-1/4) (-1/4+1) ∧ angle z ≠ 1/4 := by
  let w : ↥upper := ⟨z.val,z.property.1⟩
  have e : Wrap (angle z) = z.val :=
    congrArg Subtype.val ((p125_l38 (-1/4)).apply_symm_apply w)
  exact ⟨e,((p125_l38 (-1/4)).symm w).property,fun h =>
    z.property.2 (e.symm.trans (congrArg Wrap h))⟩

private lemma angle_sign (x : Both) (h : x.val ∈ signs) :
    angle x = 0 ∨ angle x = 1/2 := by
  let e := p125_l38 (-1/4)
  have a (t : ℝ) (ht : t ∈ Ioo (-1/4) (-1/4+1)) (h : x.val = Wrap t) : angle x = t :=
    congrArg Subtype.val (e.injective (show e ⟨angle x,(angle_spec x).2.1⟩ = e ⟨t,ht⟩ from
      Subtype.ext ((angle_spec x).1.trans h)))
  rcases h with h|h
  · exact Or.inr (a _ (by norm_num) (h.trans turns_half.symm))
  exact Or.inl (a _ (by norm_num) ((mem_singleton_iff.mp h).trans wrap_zero.symm))

private lemma side {x y : Both} (p : Path x y) :
    (∀ t, angle (p t) < 1/4) ∨ (∀ t, 1/4 < angle (p t)) := by
  by_cases h : ∀ t, angle (p t) < 1/4
  · exact Or.inl h
  push_neg at h
  obtain ⟨u,hu⟩ := h
  refine Or.inr fun t => lt_of_not_ge fun ht => ?_
  obtain ⟨v,_,hv⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ u)
    (angle.continuous.comp p.continuous).continuousOn (show (1:ℝ)/4 ∈
      Icc (angle (p t)) (angle (p u)) from ⟨ht,hu⟩)
  exact (angle_spec (p v)).2.2 hv

private lemma collapseLoop {x : Both} (p : Path x x) (a b : ℝ)
    (h : ∀ t, angle (p t) ∈ Ioo a b)
    (k : ∀ t ∈ Ioo a b, Wrap t ∈ upper ∩ lower) :
    (⟦p⟧ : FundamentalGroup Both x) = (1 : FundamentalGroup Both x) := by
  let t : Ioo a b := ⟨angle x,by simpa using h 0⟩
  let q : Path t t := ⟨⟨fun u => ⟨angle (p u),h u⟩,
    (angle.continuous.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg angle p.source),Subtype.ext (congrArg angle p.target)⟩
  let r : C(↥(Ioo a b),Both) := ⟨fun v => ⟨Wrap v.val,k _ v.property⟩,
    (Wrap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  letI := (convex_Ioo a b).contractibleSpace ⟨t.val,t.property⟩
  let d := FundamentalGroup.mapOfEq r (show r t = x from Subtype.ext (angle_spec x).1)
  have e : d ⟦q⟧ = ⟦p⟧ := by
    unfold d
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext
      (funext fun u => Subtype.ext (angle_spec (p u)).1))
  have trivialLoop := @Subsingleton.elim (FundamentalGroup ↥(Ioo a b) t) inferInstance ⟦q⟧ 1
  exact e.symm.trans ((congrArg d trivialLoop).trans d.map_one)

theorem p150_l21 (x y : ↥(upper ∩ lower)) (hx : x.val ∈ signs) (hy : y.val ∈ signs)
    (p : Path.Homotopic.Quotient x y) :
    ∃ h : x = y, p = (Path.Homotopic.Quotient.refl x).cast rfl h.symm := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have eq : x = y := by
    apply Subtype.ext
    rw [← (angle_spec x).1,← (angle_spec y).1]
    apply congrArg Wrap
    rcases side p with h|h
    all_goals
      have u := h 0
      have v := h 1
      rw [p.source] at u
      rw [p.target] at v
      rcases angle_sign x hx with l|l <;> rcases angle_sign y hy with r|r <;> linarith
  subst y
  refine ⟨rfl,?_⟩
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  rcases side p with h|h
  · exact collapseLoop p (-1/4) (1/4) (fun t => ⟨(angle_spec (p t)).2.1.1,h t⟩)
      (fun u hu => ⟨nonperiod hu.1 (by linarith [hu.2]),(nonperiod hu.2 (by linarith [hu.1])).symm⟩)
  exact collapseLoop p (1/4) (-1/4+1) (fun t => ⟨h t,(angle_spec (p t)).2.1.2⟩)
    (fun u hu => ⟨nonperiod (by linarith [hu.1]) hu.2,nonperiod hu.1 (by linarith [hu.2])⟩)
abbrev DiscreteMarkedOverlap := p150_l21

def p150_l22 {x y : Circle} (a : Path (1 : Circle) x) (b : Path (1 : Circle) y) :
    ℤ ≃ Path.Homotopic.Quotient x y where
  toFun n := inv (⟦a⟧ : (⟨1⟩ : PathGroupoid Circle) ⟶ ⟨x⟩) ≫
    exercise_7_1_111 1 (Multiplicative.ofAdd n) ≫ ⟦b⟧
  invFun q := ((exercise_7_1_111 1).symm ((⟦a⟧ : (⟨1⟩ : PathGroupoid Circle) ⟶ ⟨x⟩) ≫
    q ≫ inv (⟦b⟧ : (⟨1⟩ : PathGroupoid Circle) ⟶ ⟨y⟩))).toAdd
  left_inv n := by simp
  right_inv q := by simp
abbrev CircleArrowCoordinates := @p150_l22

theorem p150_l31 :
    ∃ (a : Path (1 : Circle) (-1)) (b : Path (-1 : Circle) 1),
      (∀ t, a t ∈ upper) ∧ (∀ t, b t ∈ lower) ∧
      (⟦a.trans b⟧ : FundamentalGroup Circle 1) = exercise_7_1_111 1 (Multiplicative.ofAdd 1) := by
  let a : Path (1 : Circle) (-1) := ⟨⟨fun t => Wrap (t.val/2),by fun_prop⟩,
    by simp,by simpa using turns_half⟩
  let b : Path (-1 : Circle) 1 := ⟨⟨fun t => Wrap ((t.val+1)/2),by fun_prop⟩,
    by simpa using turns_half,by
      change Wrap (((1:I).val+1)/2) = 1
      rw [show ((1:I).val+1)/2 = (1:ℝ) by norm_num]
      exact Chapter02.p041_l30.2⟩
  refine ⟨a,b,fun t => ?_,fun t => ?_,?_⟩
  · change Wrap (t.val/2) ≠ Wrap (-1/4)
    exact nonperiod (by linarith [t.property.1]) (by linarith [t.property.2])
  · change Wrap ((t.val+1)/2) ≠ Wrap (1/4)
    exact nonperiod (by linarith [t.property.1]) (by linarith [t.property.2])
  rw [exercise_7_1_111_generator]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change (a.trans b) t = Wrap t.val * 1
  rw [mul_one,Path.trans_apply]
  split
  · change Wrap (2*t.val/2) = Wrap t.val
    congr 1; ring
  change Wrap ((2*t.val-1+1)/2) = Wrap t.val
  congr 1; ring
abbrev SemicirclesGiveGenerator := p150_l31

end Laures.ABasicCourseInTopology.Chapter07
