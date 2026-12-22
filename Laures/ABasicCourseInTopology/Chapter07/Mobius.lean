import Laures.ABasicCourseInTopology.Chapter07.Circle
import Laures.ABasicCourseInTopology.Chapter02.Projective
import Laures.ABasicCourseInTopology.Chapter06.FixedPoints

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set Topology ContinuousMap Projectivization
open scoped unitInterval

abbrev euclid := Complex.orthonormalBasisOneI.repr
def toRound : Circle ≃ₜ ↥(UnitSphere 1) :=
  euclid.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔ ‖euclid z‖ = 1
    rw [mem_sphere_zero_iff_norm,euclid.norm_map]

def direction (z : Circle) := sphereLine 1 (toRound z)

theorem projectivePhase :
    ∃ e : RealProjective 1 ≃ₜ Circle, ∀ z, e (direction z) = z ^ (2 : ℕ) := by
  have p : IsQuotientMap direction := (example_2_4_12 1).2.comp toRound.isQuotientMap
  have c : Continuous (fun z : Circle => z^2) := continuous_id.pow 2
  have s : Function.Surjective (fun z : Circle => z^2) := by
    intro z
    obtain ⟨t,rfl⟩ := wrap_surj z
    refine ⟨Wrap (t/2),?_⟩
    change Wrap (t/2) ^ (2 : ℕ) = Wrap t
    rw [pow_two,← wrap_add,add_halves]
  apply equalFiberHomeomorph p (c.isClosedMap.isQuotientMap c s)
  intro x y
  rw [direction,direction,sphereLine,sphereLine,mk_eq_mk_iff']
  change (∃ a : ℝ, a • euclid y.val = euclid x.val) ↔ x^2 = y^2
  rw [← Circle.coe_inj,Circle.coe_pow,Circle.coe_pow,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨a,ha⟩
    have k : a • y.val = x.val := euclid.injective ((map_smul _ _ _).trans ha)
    have hn : |a| = 1 := by simpa [norm_smul,Real.norm_eq_abs] using congrArg norm k
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with rfl|rfl
    · exact Or.inl (by simpa using k.symm)
    exact Or.inr (by simpa using k.symm)
  · rintro (h|h)
    · exact ⟨1,by rw [h,one_smul]⟩
    exact ⟨-1,by rw [h,map_neg,neg_one_smul]⟩
abbrev ProjectiveLineByDoubling := projectivePhase

abbrev exercise_7_3_122_model :=
  {p : RealProjective 1 × PlaneDisk // euclid p.2.val ∈ p.1.submodule}
abbrev LineDiskBundle := exercise_7_3_122_model

def stripBoundary : C(Circle,LineDiskBundle) where
  toFun z := ⟨(direction z,boundaryIn z),by
    change (toRound z).val ∈ (sphereLine 1 (toRound z)).submodule
    rw [sphereLine,submodule_mk]
    exact Submodule.mem_span_singleton_self _⟩
  continuous_toFun := by
    have h := (example_2_4_12 1).2.continuous.comp toRound.continuous
    exact (h.prodMk boundaryIn.continuous).subtype_mk _

def zeroSection : C(RealProjective 1,LineDiskBundle) :=
  ⟨fun l => ⟨(l,⟨0,by simp⟩),by simp⟩,by fun_prop⟩

def stripCore : LineDiskBundle ≃ₕ RealProjective 1 where
  toFun := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
  invFun := zeroSection
  right_inv := sameMap fun _ => rfl
  left_inv := ⟨{
    toFun := fun z => ⟨(z.2.val.1,⟨z.1.val • z.2.val.2.val,by
      have h : ‖z.2.val.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.val.2.property
      simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1] using
        mul_le_one₀ z.1.property.2 (norm_nonneg _) h⟩),by
      rw [map_smul]; exact z.2.val.1.submodule.smul_mem _ z.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (zero_smul ℝ _)))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (one_smul ℝ _))) }⟩
abbrev StripContractsAlongFibers := stripCore

def stripCircle := stripCore.trans projectivePhase.choose.toHomotopyEquiv

def exercise_7_3_122_group (x : LineDiskBundle) :
    FundamentalGroup LineDiskBundle x ≃* Multiplicative ℤ :=
  (corollary_7_1_17 stripCircle x).trans (exercise_7_1_111 _).symm
abbrev MobiusGroup := exercise_7_3_122_group

theorem exercise_7_3_122_boundary :
    exercise_7_3_122_group (stripBoundary 1)
      (FundamentalGroup.map stripBoundary 1 ⟦turnAt 1⟧) = Multiplicative.ofAdd 2 := by
  let p := ((turnAt 1).map stripBoundary.continuous).map stripCircle.toFun.continuous
  have e : closeLoop p = PowerMap 2 := by
    apply close_unique
    intro t
    change turn t ^ (2 : ℤ) = projectivePhase.choose (direction (turn t * 1))
    rw [mul_one,projectivePhase.choose_spec]
    exact zpow_natCast (turn t) 2
  change Multiplicative.ofAdd (Degree (closeLoop p)) = _
  rw [e,example_6_4_3_degree]
abbrev BoundaryWindsTwice := exercise_7_3_122_boundary

end Laures.ABasicCourseInTopology.Chapter07
