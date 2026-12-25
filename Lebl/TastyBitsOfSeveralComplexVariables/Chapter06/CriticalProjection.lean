import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SheetDifferentials
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LineLift

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 VectorSheets
open scoped Topology

variable {n k : ℕ} {X : Set (Space n)}
namespace VectorSheets.Frame

variable (A : Frame X 0 k) {q : Space n}

/-- Branching is tested on the source, so a collision elsewhere over
the same base point does not automatically mark this point. -/
def critical : Set (Space n) :=
  {z ∈ A.over A.U | ¬ ∃ V ∈ 𝓝 z, InjOn A.π (X ∩ V)}

/-- A holomorphic completion with nonsingular derivative gives a chart
by the inverse theorem. Openness of the projection fills the base plane. -/
lemma graphOfCompletion (member : q ∈ A.over A.U)
    (F : Space n → Space n) (dF : DifferentiableOn ℂ F (A.region A.U))
    (agree : ∀ z ∈ A.over A.U, F z = A.L (A.π z,0)) (det : p031_l21 F q ≠ 0) :
    q ∉ A.critical ∧ GraphAt X q k := by
  obtain ⟨V,W,G,vo,wo,v,w,sub,_,holG,_,_,left,right⟩ :=
    exercise_1_3_6 A.cylinder.1 ((map_iff A.cylinder.1).mpr dF) member.2 det
  have unique {z y} (i : z ∈ V) (j : y ∈ V) (eq : F z = F y) : z = y :=
    (left i).symm.trans ((congrArg G eq).trans (left j))
  constructor
  · intro crit
    apply crit.2
    refine ⟨V,vo.mem_nhds v,?_⟩
    intro z hz y hy eq
    apply unique hz.2 hy.2
    rw [agree z ⟨hz.1,sub hz.2⟩,agree y ⟨hy.1,sub hy.2⟩,eq]
  let B (z) := A.L.symm (F z - F q)
  let C (y : Space k × Space (n-k)) := G (A.L y + F q)
  have le : k ≤ n := by
    have eq := A.L.toLinearEquiv.finrank_eq
    simp [Space,p013_l04,Module.finrank_prod] at eq
    omega
  let x (z) := (A.L.symm (F z)).1
  have xq : x q = A.π q := by simp [x,agree q member]
  have lim : Tendsto x (𝓝 q) (𝓝 (A.π q)) := by
    rw [← xq]
    exact (A.L.symm.continuousAt.comp
      (dF.continuousOn.continuousAt (A.cylinder.1.mem_nhds member.2))).fst
  refine exercise_6_5_8.mpr ?_
  refine ⟨B,C,le,by simp [B],?_,?_⟩
  · have full := LineLift.openProjection A member (vo.mem_nhds v)
    filter_upwards [vo.eventually_mem v,lim.eventually full] with z j reach
    refine ⟨A.L.symm.differentiableAt.comp _
      ((dF.differentiableAt (A.cylinder.1.mem_nhds (sub j))).sub_const _),
      by simp [B,C,left j],?_⟩
    constructor
    · intro hit
      simp [B,agree _ ⟨hit,sub j⟩,agree _ member]
    intro flat
    obtain ⟨y,m,i,e⟩ := reach
    have h : (A.L.symm (F z)).2 = 0 := by simpa [B,map_sub,agree _ member] using flat
    have eq : F y = F z := by
      rw [agree _ m,e]
      exact (congrArg A.L (show (x z,0) = A.L.symm (F z) from Prod.ext rfl h.symm)).trans
        (A.L.apply_symm_apply _)
    exact (unique i j eq) ▸ m.1
  · have near : ∀ᶠ y in 𝓝 (0 : Space k × Space (n-k)), A.L y + F q ∈ W :=
      (show Continuous (fun y => A.L y + F q) by fun_prop).continuousAt.eventually
        (wo.eventually_mem (by simpa using w))
    filter_upwards [near] with y i
    refine ⟨?_,by simp [B,C,right i]⟩
    exact (((map_iff wo).mp holG).differentiableAt (wo.mem_nhds i)).comp y
      (f := fun y => A.L y + F q) (by fun_prop)

end VectorSheets.Frame

/-- Projection step for Theorem 6.5.11, p. 187. On each adapted
cylinder at an irreducible germ the locus of failure of local
injectivity is analytic. Every point off that locus is regular.
This also includes ramification at smooth points in the analytic set. -/
theorem theorem_6_5_11_projection (a : EquationsAt 0 X) (center : 0 ∈ X)
    (irr : ¬ ReducibleGerm X 0) (A : Frame X 0 k) :
    Subvariety (A.region A.U) A.critical ∧
    ∀ q ∈ A.over A.U, q ∉ A.critical → GraphAt X q k := by
  let I := {F : Space n → Space n // DifferentiableOn ℂ F (A.region A.U) ∧
    ∀ z ∈ A.over A.U, F z = A.L (A.π z,0)}
  let Y := {z ∈ A.region A.U | ∀ i : I, p031_l21 i.val z = 0}
  have analytic : Subvariety (A.region A.U) Y :=
    eqns A.cylinder.1 (fun _ m => m.1) (fun i : I => p031_l21 i.val)
      (fun i => joint A.cylinder.1 (p044_l05 A.cylinder.1
        ((map_iff A.cylinder.1).mpr i.property.1))) fun _ m => and_iff_right m
  have complete {q} (j : q ∈ A.over A.U) (good : q ∉ A.critical) :
      ∃ i : I, p031_l21 i.val q ≠ 0 := by
    have ex : ∃ V ∈ 𝓝 q, InjOn A.π (X ∩ V) := by
      by_contra bad
      exact good ⟨j,bad⟩
    obtain ⟨V,near,inj⟩ := ex
    obtain ⟨F,h,d,nz⟩ := A.completeProjection a center irr j near inj
    exact ⟨⟨F,h,d⟩,nz⟩
  have eq : A.critical = A.over A.U ∩ Y := by
    ext q
    constructor
    · intro h
      refine ⟨h.1,h.1.2,fun i => ?_⟩
      by_contra nz
      exact (A.graphOfCompletion h.1 i.val i.property.1 i.property.2 nz).1 h
    rintro ⟨m,_,zero⟩
    by_contra good
    obtain ⟨i,nz⟩ := complete m good
    exact nz (zero i)
  constructor
  · rw [eq]
    exact ⟨A.cylinder.1,inter_subset_left.trans A.variety.2.1,
      fun q h => meet_equations (A.variety.2.2 q h) (analytic.2.2 q h)⟩
  intro q m good
  obtain ⟨i,nz⟩ := complete m good
  exact (A.graphOfCompletion m i.val i.property.1 i.property.2 nz).2

abbrev AnalyticCriticalLocusOfProjection := @theorem_6_5_11_projection

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
