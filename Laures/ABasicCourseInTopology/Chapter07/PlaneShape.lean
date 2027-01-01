import Laures.ABasicCourseInTopology.Chapter07.TorusShape
import Laures.ABasicCourseInTopology.Chapter07.PuncturedPlane

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set Projectivization
open scoped unitInterval

/-- Two turns read the square of the generator. -/
theorem doubleReads : Reads (PowerMap 2) (FreeGroup.of () ^ 2 : FreeGroup Unit) := by
  obtain ⟨φ,h⟩ := circleReads
  let p := rope (ContinuousMap.id Circle)
  have S : Spells (p.trans p) (FreeGroup.of () ^ 2 : FreeGroup Unit) := ⟨φ,by
    let g : FundamentalGroup Circle ((ContinuousMap.id Circle) 1) := ⟦p⟧
    change φ (g * g) = _
    rw [map_mul,pow_two]
    exact congrArg₂ (· * ·) h h⟩
  refine S.slide ⟨fun w => PowerMap 2 (turn w.2),
    (PowerMap 2).continuous.comp (turn_cont.comp continuous_snd)⟩ (fun t => ?_) (fun t => rfl)
    fun s => congrArg (PowerMap 2) turn_ends
  have twice : PowerMap 2 (turn t) = Wrap (2*t.val) := by
    change Wrap t.val ^ (2:ℤ) = _
    rw [two_mul,wrap_add]
    exact (zpow_natCast _ 2).trans (pow_two _)
  refine twice.trans ?_
  rw [Path.trans_apply]
  split
  · rfl
  · change Wrap (2*t.val) = Wrap (2*t.val-1)
    exact (p125_l36 _ _).mpr ⟨1,by simp⟩

namespace Strip

def bundleCore : Bundle ≃ₕ RealProjective 1 where
  toFun := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
  invFun := ⟨fun l => ⟨(l,0),l.submodule.zero_mem⟩,by fun_prop⟩
  right_inv := sameMap fun _ => rfl
  left_inv := ⟨{
    toFun := fun z => ⟨(z.2.val.1,z.1.val • z.2.val.2),z.2.val.1.submodule.smul_mem _ z.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (zero_smul ℝ _))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (one_smul ℝ _)) }⟩

/-- The line complement of a point, collapsed to the circle. -/
def core : Chart ≃ₕ Circle :=
  chart.symm.toHomotopyEquiv.trans (bundleCore.trans projectivePhase.choose.toHomotopyEquiv)

lemma core_P (z : Circle) (t : ℝ) : core (P (toRound z,t)) = z ^ (2:ℕ) := by
  change projectivePhase.choose (chart.symm (P (toRound z,t))).val.1 = _
  rw [← chart_apply,Homeomorph.symm_apply_apply]
  exact projectivePhase.choose_spec z

lemma unitNz (z : ℂ) : (euclid z,(1:ℝ)) ≠ (0,0) := fun h => one_ne_zero (congrArg Prod.snd h)

def plane : C(ℂ,Lines) := ⟨fun z => encode (euclid z) 1 (unitNz z),
  encodeContinuous euclid.continuous continuous_const unitNz⟩

lemma plane_injective : Function.Injective plane := by
  intro x y h
  obtain ⟨a,l,r⟩ := (equal (h := unitNz x) (k := unitNz y)).mp h
  rw [mul_one] at r
  rw [r,one_smul] at l
  exact euclid.injective l.symm

lemma plane_zero : plane 0 = hole := by
  refine (equal (h := unitNz 0) (k := by simp)).mpr ⟨1,?_,one_mul _⟩
  rw [one_smul]
  exact (map_zero euclid).symm

lemma plane_open : IsOpenEmbedding plane := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap plane.continuous plane_injective ?_
  intro U hU
  refine (lineProjection ℝ (Rn 3)).isOpen_preimage.mp ?_
  let u (w : {w : Rn 3 // w ≠ 0}) := ((splitFrame 2).symm w.val).1
  let s (w : {w : Rn 3 // w ≠ 0}) := ((splitFrame 2).symm w.val).2
  have cu : Continuous u := by unfold u; fun_prop
  have cs : Continuous s := by unfold s; fun_prop
  have e (w) : splitFrame 2 (u w,s w) = w.val := (splitFrame 2).apply_symm_apply _
  have on : IsOpen {w | s w ≠ 0} := isOpen_ne_fun cs continuous_const
  have c : ContinuousOn (fun w => euclid.symm ((s w)⁻¹ • u w)) {w | s w ≠ 0} :=
    euclid.symm.continuous.comp_continuousOn
      ((cs.continuousOn.inv₀ fun _ h => h).smul cu.continuousOn)
  convert c.isOpen_inter_preimage on hU using 1
  ext w
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℝ (splitFrame 2 (euclid z,1)) w.val
      (fun e => unitNz z ((splitFrame 2).injective (e.trans (map_zero _).symm))) w.property).mp h
    rw [← e w,← map_smul] at ha
    have k := (splitFrame 2).injective ha
    have l : a • u w = euclid z := congrArg Prod.fst k
    have r : a * s w = 1 := congrArg Prod.snd k
    have n : s w ≠ 0 := fun q => by simp [q] at r
    refine ⟨n,?_⟩
    change euclid.symm ((s w)⁻¹ • u w) ∈ U
    rw [← eq_inv_of_mul_eq_one_left r,l,euclid.symm_apply_apply]
    exact hz
  · rintro ⟨n,h⟩
    let z := euclid.symm ((s w)⁻¹ • u w)
    refine ⟨z,h,(mk_eq_mk_iff' ℝ (splitFrame 2 (euclid z,1)) w.val
      (fun e => unitNz z ((splitFrame 2).injective (e.trans (map_zero _).symm))) w.property).mpr
      ⟨(s w)⁻¹,?_⟩⟩
    rw [← e w,← map_smul]
    refine congrArg (splitFrame 2) (Prod.ext ?_ (inv_mul_cancel₀ n))
    exact (euclid.apply_symm_apply _).symm

theorem charted : Charted Lines := by
  intro x
  obtain ⟨h,k⟩ := move hole x
  exact ⟨(toContinuousMap h).comp plane,h.isOpenEmbedding.comp plane_open,
    (congrArg h plane_zero).trans k⟩

def disk : C(PlaneDisk,Lines) := ⟨fun z => plane z.val,by fun_prop⟩
lemma disk_injective : Function.Injective disk := fun _ _ h => Subtype.ext (plane_injective h)
lemma disk_middle : disk middle = hole := plane_zero

end Strip

open Strip in
/-- The projective plane has the square of a free generator as its rim word. -/
theorem planeShape : Shape (RealProjective 2) (FreeGroup.of () ^ 2 : FreeGroup Unit) := by
  letI := Chapter03.exercise_3_2_62_real 2
  letI pc : PathConnectedSpace Chart := joinedAcross core
  letI : PathConnectedSpace (Without (disk middle)) := disk_middle ▸ pc
  let a : Without (disk middle) ≃ₜ Chart := Homeomorph.setCongr
    (Set.ext fun l => not_congr (Eq.congr_right disk_middle))
  let f : Without (disk middle) ≃ₕ Circle := a.toHomotopyEquiv.trans core
  refine Shape.ofDisk charted disk disk_injective ?_ squareTurnable
  refine Spells.back f.toFun ?_ (corollary_7_1_17 f _).bijective
  have same : f.toFun.comp (rimAt disk disk_injective rfl) = PowerMap 2 := by
    ext z
    have k : a (rimAt disk disk_injective rfl z) = P (toRound z,1) := Subtype.ext rfl
    have := (congrArg core k).trans (core_P z 1)
    exact congrArg Subtype.val (this.trans (zpow_natCast z 2).symm)
  have R := doubleReads
  rw [← same] at R
  exact R
end Laures.ABasicCourseInTopology.Chapter07
