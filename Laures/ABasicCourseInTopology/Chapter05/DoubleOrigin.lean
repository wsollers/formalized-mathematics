import Laures.ABasicCourseInTopology.Chapter05.Proper
import Mathlib.Topology.IsLocalHomeomorph

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction

abbrev Punctured := {p : ℝ × ℝ // p.1 ≠ 0 ∨ p.2 ≠ 0}

def exercise_5_3_96_action (u : ℝˣ) (p : Punctured) : Punctured :=
  ⟨((u : ℝ)*p.val.1,(↑(u⁻¹) : ℝ)*p.val.2),
    p.property.imp (mul_ne_zero u.ne_zero) (mul_ne_zero (u⁻¹).ne_zero)⟩
abbrev HyperbolicScaling := exercise_5_3_96_action

scoped instance scaling : MulAction ℝˣ Punctured where
  smul := HyperbolicScaling
  one_smul p := by
    change HyperbolicScaling 1 p = p
    exact Subtype.ext (by simp [HyperbolicScaling,exercise_5_3_96_action])
  mul_smul u v p := by
    change HyperbolicScaling (u * v) p = HyperbolicScaling u (HyperbolicScaling v p)
    exact Subtype.ext (by
      simp [HyperbolicScaling,exercise_5_3_96_action,mul_assoc,mul_left_comm])

scoped instance scalingContinuous : ContinuousSMul ℝˣ Punctured where
  continuous_smul := (((Units.continuous_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd).fst).prodMk
    ((Units.continuous_val.comp continuous_fst.inv).mul
      (continuous_subtype_val.comp continuous_snd).snd)).subtype_mk _

theorem exercise_5_3_96_free : Free ℝˣ Punctured := by
  intro p
  apply le_bot_iff.mp
  intro u h
  change HyperbolicScaling u p = p at h
  rw [Subgroup.mem_bot]
  rcases p.property with hx|hy
  · apply Units.ext
    exact mul_right_cancel₀ hx ((congrArg (fun q => q.val.1) h).trans (one_mul _).symm)
  · apply inv_eq_one.mp
    apply Units.ext
    exact mul_right_cancel₀ hy ((congrArg (fun q => q.val.2) h).trans (one_mul _).symm)
abbrev HyperbolicScalingFree := exercise_5_3_96_free

abbrev Doubled := OrbitSpace ℝˣ Punctured
abbrev πd : Punctured → Doubled := project ℝˣ
def xy (p : Punctured) := p.val.1*p.val.2
def side (t : ℝ) : Punctured := ⟨(1,t),Or.inl one_ne_zero⟩
def other (t : ℝ) : Punctured := ⟨(t,1),Or.inr one_ne_zero⟩

def invariant : Doubled → ℝ := Quotient.lift xy (by
  rintro p q ⟨u,rfl⟩
  change (u : ℝ)*q.val.1*((↑(u⁻¹) : ℝ)*q.val.2) = q.val.1*q.val.2
  rw [mul_mul_mul_comm,u.mul_inv,one_mul])

private theorem side_iff (p : Punctured) (t : ℝ) :
    πd p = πd (side t) ↔ p.val.1 ≠ 0 ∧ xy p = t := by
  constructor
  · intro h
    have a := congrArg invariant h
    obtain ⟨u,hu⟩ := Quotient.exact h
    refine ⟨?_,a.trans (one_mul t)⟩
    rw [← hu]
    exact mul_ne_zero u.ne_zero one_ne_zero
  · rintro ⟨h,rfl⟩
    let u := Units.mk0 p.val.1 h
    refine Quotient.sound ⟨u,Subtype.ext (Prod.ext (mul_one _) ?_)⟩
    change (↑(u⁻¹) : ℝ)*((u : ℝ)*p.val.2) = p.val.2
    rw [← mul_assoc,u.inv_mul,one_mul]

private theorem other_iff (p : Punctured) (t : ℝ) :
    πd p = πd (other t) ↔ p.val.2 ≠ 0 ∧ xy p = t := by
  constructor
  · intro h
    have a := congrArg invariant h
    obtain ⟨u,hu⟩ := Quotient.exact h
    refine ⟨?_,a.trans (mul_one t)⟩
    rw [← hu]
    exact mul_ne_zero (u⁻¹).ne_zero one_ne_zero
  · rintro ⟨h,rfl⟩
    let u := Units.mk0 p.val.2 h
    refine Quotient.sound ⟨u⁻¹,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (↑(u⁻¹) : ℝ)*(p.val.1*(u : ℝ)) = p.val.1
      rw [mul_comm p.val.1,← mul_assoc,u.inv_mul,one_mul]
    · change (↑((u⁻¹)⁻¹) : ℝ)*1 = p.val.2
      rw [inv_inv,mul_one]; rfl

private theorem charts_cover (q : Doubled) :
    q ∈ range (πd ∘ side) ∨ q ∈ range (πd ∘ other) := by
  obtain ⟨p,rfl⟩ := (p096_l26 ℝˣ).surjective q
  exact p.property.imp (fun h => ⟨_,((side_iff p _).mpr ⟨h,rfl⟩).symm⟩)
    (fun h => ⟨_,((other_iff p _).mpr ⟨h,rfl⟩).symm⟩)

theorem exercise_5_3_96_closed (p : Punctured) : IsClosed (orbit ℝˣ p) := by
  have hc : Continuous xy := continuous_subtype_val.fst.mul continuous_subtype_val.snd
  have h (t : ℝ) (f g : Punctured → ℝ) (hg : Continuous g)
      (he : ∀ q, xy q = f q * g q) (hn : ∀ q, f q ≠ 0 ∨ g q ≠ 0) :
      IsClosed {q | f q ≠ 0 ∧ xy q = t} := by
    by_cases ht : t = 0
    · subst t
      have e : {q | f q ≠ 0 ∧ xy q = 0} = {q | f q ≠ 0 ∧ g q = 0} := by
        ext q
        simp [he, mul_eq_zero, and_or_left]
      rw [e]
      have nz (q : Punctured) (hq : g q = 0) : f q ≠ 0 :=
        (hn q).resolve_right (not_not.mpr hq)
      rw [show {q | f q ≠ 0 ∧ g q = 0} = {q | g q = 0} from
        Set.ext fun q => ⟨And.right,fun e => ⟨nz q e,e⟩⟩]
      exact isClosed_eq hg continuous_const
    · rw [show {q | f q ≠ 0 ∧ xy q = t} = {q | xy q = t} from Set.ext fun q =>
        ⟨And.right,fun e => ⟨fun hz => ht (e.symm.trans (by rw [he,hz,zero_mul])),e⟩⟩]
      exact isClosed_eq hc continuous_const
  have e : orbit ℝˣ p = {q | πd q = πd p} :=
    Set.ext fun q => show q ∈ orbit ℝˣ p ↔ πd q = πd p from
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  rw [e]
  rcases charts_cover (πd p) with ⟨t,ht⟩|⟨t,ht⟩
  · change πd (side t) = πd p at ht
    rw [← ht]; simp_rw [side_iff]
    exact h t _ (fun q => q.val.2) continuous_subtype_val.snd (fun _ => rfl) (fun q => q.property)
  · change πd (other t) = πd p at ht
    rw [← ht]; simp_rw [other_iff]
    exact h t _ (fun q => q.val.1) continuous_subtype_val.fst (fun _ => mul_comm _ _)
      (fun q => q.property.symm)
abbrev HyperbolicOrbitsClosed := exercise_5_3_96_closed

private theorem side_cont : Continuous (πd ∘ side) :=
  (p096_l26 ℝˣ).continuous.comp ((continuous_const.prodMk continuous_id).subtype_mk _)
private theorem other_cont : Continuous (πd ∘ other) :=
  (p096_l26 ℝˣ).continuous.comp ((continuous_id.prodMk continuous_const).subtype_mk _)

theorem doubleOriginSheets :
    Continuous (πd ∘ side) ∧ Continuous (πd ∘ other) ∧
    (∀ q : Doubled, q ∈ range (πd ∘ side) ∨ q ∈ range (πd ∘ other)) ∧
    ∀ t, πd (side t) = πd (other t) ↔ t ≠ 0 :=
  ⟨side_cont,other_cont,charts_cover,fun t => by
    rw [other_iff]
    exact ⟨And.left,fun h => ⟨h,one_mul t⟩⟩⟩

theorem exercise_5_3_96_nonhausdorff : ¬ T2Space Doubled := by
  intro h
  have e := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) side_cont other_cont
    (fun t ht => (other_iff (side t) t).mpr ⟨ht,one_mul t⟩)
  exact ((other_iff (side 0) 0).mp (congrFun e 0)).1 rfl
abbrev DoubleOriginNotHausdorff := exercise_5_3_96_nonhausdorff

theorem exercise_5_3_96_improper : ¬ ProperSMul ℝˣ Punctured :=
  fun h => exercise_5_3_96_nonhausdorff (theorem_5_3_2 ℝˣ Punctured).2
abbrev HyperbolicScalingImproper := exercise_5_3_96_improper

theorem exercise_5_3_96_local :
    IsLocalHomeomorph invariant ∧ ∀ p, invariant (πd p) = p.val.1 * p.val.2 := by
  have hc : Continuous invariant := (p096_l26 ℝˣ).continuous_iff.mpr
    (continuous_subtype_val.fst.mul continuous_subtype_val.snd)
  have chart (s : ℝ → Doubled) (hs : Continuous s) (hi : ∀ t, invariant (s t) = t) :
      IsOpenEmbedding ((range s).restrict invariant) := by
    let e : range s ≃ₜ ℝ :=
      { toFun := (range s).restrict invariant
        invFun := fun t => ⟨s t,mem_range_self t⟩
        left_inv := by rintro ⟨_,t,rfl⟩; exact Subtype.ext (congrArg s (hi t))
        right_inv := hi
        continuous_toFun := hc.comp continuous_subtype_val
        continuous_invFun := hs.subtype_mk _ }
    exact e.isOpenEmbedding
  refine ⟨isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun q => ?_,fun _ => rfl⟩
  rcases charts_cover q with h|h
  · refine ⟨_,IsOpen.mem_nhds ?_ h,chart _ side_cont (fun t => one_mul t)⟩
    apply (p096_l26 ℝˣ).isCoinducing.isOpen_preimage.mp
    have e : πd ⁻¹' range (πd ∘ side) = {p | p.val.1 ≠ 0} := Set.ext fun p =>
      ⟨by rintro ⟨t,ht⟩; exact ((side_iff p t).mp ht.symm).1,
       fun hp => ⟨_,((side_iff p _).mpr ⟨hp,rfl⟩).symm⟩⟩
    rw [show project ℝˣ (X := Punctured) = πd from rfl,e]
    exact isClosed_eq continuous_subtype_val.fst continuous_const |>.isOpen_compl
  · refine ⟨_,IsOpen.mem_nhds ?_ h,chart _ other_cont (fun t => mul_one t)⟩
    apply (p096_l26 ℝˣ).isCoinducing.isOpen_preimage.mp
    have e : πd ⁻¹' range (πd ∘ other) = {p | p.val.2 ≠ 0} := Set.ext fun p =>
      ⟨by rintro ⟨t,ht⟩; exact ((other_iff p t).mp ht.symm).1,
       fun hp => ⟨_,((other_iff p _).mpr ⟨hp,rfl⟩).symm⟩⟩
    rw [show project ℝˣ (X := Punctured) = πd from rfl,e]
    exact isClosed_eq continuous_subtype_val.snd continuous_const |>.isOpen_compl
abbrev DoubleOriginLocalCoordinate := exercise_5_3_96_local

end Laures.ABasicCourseInTopology.Chapter05
