import Laures.ABasicCourseInTopology.Chapter07.Based
import Laures.ABasicCourseInTopology.Chapter07.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 Set NormedSpace ContinuousMap
open scoped unitInterval
variable {n : ℕ}

abbrev Round (n : ℕ) := ↥(Metric.sphere (0 : Rn (n+1)) 1)
abbrev omitted {Y : Type*} (a : Y) := ({a}ᶜ : Set Y)

def sphereChart (p : Round n) : ↥(omitted p) ≃ₜ Rn n := by
  letI : Fact (Module.finrank ℝ (Rn (n+1)) = n+1) := ⟨by simp [Rn]⟩
  let e := stereographic' n p
  exact ((Homeomorph.setCongr (stereographic'_source p).symm).trans
    e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _))

theorem p152_l07 (p q : Round n) (h : p ≠ q) :
    TwoOpen (omitted p) (omitted q) ∧ ContractibleSpace ↥(omitted p) ∧
    ContractibleSpace ↥(omitted q) := by
  refine ⟨⟨isClosed_singleton.isOpen_compl,isClosed_singleton.isOpen_compl,?_⟩,
    (sphereChart p).contractibleSpace,(sphereChart q).contractibleSpace⟩
  exact eq_univ_of_forall fun z => or_iff_not_imp_left.mpr fun hp hq =>
    h ((not_not.mp hp).symm.trans hq)
abbrev PoleCover := @p152_l07

def doubleChart {p q : Round n} (h : p ≠ q) :
    ↥(omitted p ∩ omitted q) ≃ₜ ↥(omitted (sphereChart p ⟨q,h.symm⟩)) where
  toFun x := ⟨sphereChart p ⟨x.val,x.property.1⟩,
    fun e => x.property.2 (congrArg Subtype.val ((sphereChart p).injective e))⟩
  invFun y := ⟨((sphereChart p).symm y.val).val,((sphereChart p).symm y.val).property,
    fun e => y.property (by
      have z : (sphereChart p).symm y.val = ⟨q,h.symm⟩ := Subtype.ext e
      exact ((sphereChart p).apply_symm_apply y.val).symm.trans (congrArg (sphereChart p) z))⟩
  left_inv x := Subtype.ext (congrArg (fun point : omitted p => point.val)
    ((sphereChart p).symm_apply_apply ⟨x.val,x.property.1⟩))
  right_inv y := Subtype.ext ((sphereChart p).apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma poles (n : ℕ) : ∃ p q : Round n, p ≠ q := by
  let v : Rn (n+1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨⟨v,by simp [hv]⟩,⟨-v,by simp [hv]⟩,fun h => ?_⟩
  have e : v 0 = (-v) 0 := congrArg (fun z : Round n => z.val 0) h
  norm_num [v] at e

lemma punctured_overlap {p q : Round n} (h : p ≠ q) (hn : 2 ≤ n) :
    PathConnectedSpace ↥(omitted p ∩ omitted q) := by
  have rank : 1 < Module.rank ℝ (Rn n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Rn] using (show 1 < n by omega))
  letI := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank rank (sphereChart p ⟨q,h.symm⟩))
  exact (doubleChart h).symm.surjective.pathConnectedSpace (doubleChart h).symm.continuous

theorem theorem_7_2_8 (n : ℕ) (hn : 2 ≤ n) : SimplyConnectedSpace ↥(UnitSphere n) := by
  obtain ⟨p,q,h⟩ := poles n
  obtain ⟨o,l,r⟩ := p152_l07 p q h
  letI := punctured_overlap h hn
  haveI : SimplyConnectedSpace (Round n) := p152_l04 o
  exact (Homeomorph.setCongr (show UnitSphere n = Metric.sphere (0 : Rn (n+1)) 1 by
    ext; simp [UnitSphere,p032_l11,Metric.mem_sphere])).toHomotopyEquiv.simplyConnectedSpace
abbrev HigherSpheresSimplyConnected := theorem_7_2_8

def planeRetract : {z : ℂ // z ≠ 0} ≃ₕ Circle where
  toFun := ⟨fun z => ⟨NormedSpace.normalize z.val,
    mem_sphere_zero_iff_norm.mpr (norm_normalize z.property)⟩,by
    apply Continuous.subtype_mk
    unfold NormedSpace.normalize
    exact (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.mpr z.property).smul
      continuous_subtype_val⟩
  invFun := ⟨fun z => ⟨z.val,z.coe_ne_zero⟩,continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z => ⟨_,radial_nonzero z.2.val z.2.property z.1⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have c : Continuous (fun z : I × {z : ℂ // z ≠ 0} => z.2.val) := by fun_prop
      unfold NormedSpace.normalize
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        ((c.norm.inv₀ fun z => norm_ne_zero_iff.mpr z.2.property).smul c)).add
          (continuous_fst.subtype_val.smul c)
    map_zero_left := fun _ => Subtype.ext (by simp)
    map_one_left := fun _ => Subtype.ext (by simp) }⟩
  right_inv := sameMap fun z => Circle.ext (normalize_eq_self_of_norm_eq_one z.norm_coe)

def puncturedTwo (a : Rn 2) : ↥(omitted a) ≃ₕ Circle :=
  let e := (Homeomorph.addRight (-a)).trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let k : ↥(omitted a) ≃ₜ {z : ℂ // z ≠ 0} := e.subtype (fun x => by
    change x ≠ a ↔ e x ≠ 0
    rw [← show e a = 0 by simp [e]]
    exact (not_congr e.injective.eq_iff).symm)
  k.toHomotopyEquiv.trans planeRetract

theorem exercise_7_2_120_example :
    ∃ (U V : Set (Round 2)) (x : ↥(U ∩ V)), TwoOpen U V ∧ PathConnectedSpace ↥(U ∩ V) ∧
      SimplyConnectedSpace ↥U ∧ SimplyConnectedSpace ↥V ∧ SimplyConnectedSpace (Round 2) ∧
      Nonempty (FundamentalGroup ↥(U ∩ V) x ≃* Multiplicative ℤ) ∧
      ¬ Function.Injective (fun a : FundamentalGroup ↥(U ∩ V) x =>
        (FundamentalGroup.map (inc inter_subset_left) x a,
         (FundamentalGroup.map (inc inter_subset_right) x a)⁻¹)) := by
  obtain ⟨p,q,h⟩ := poles 2
  obtain ⟨o,l,r⟩ := p152_l07 p q h
  letI := punctured_overlap h le_rfl
  let x := Classical.arbitrary ↥(omitted p ∩ omitted q)
  let e := ((doubleChart h).toHomotopyEquiv.trans (puncturedTwo _))
  let g := (corollary_7_1_17 e x).trans (exercise_7_1_111 _).symm
  refine ⟨_,_,x,o,inferInstance,inferInstance,inferInstance,p152_l04 o,⟨g⟩,fun inj => ?_⟩
  have k := inj (a₁ := g.symm (Multiplicative.ofAdd 0)) (a₂ := g.symm (Multiplicative.ofAdd 1))
    (Subsingleton.elim _ _)
  exact zero_ne_one (Multiplicative.ofAdd.injective (g.symm.injective k))
abbrev EquatorialKernelExample := exercise_7_2_120_example

end Laures.ABasicCourseInTopology.Chapter07
