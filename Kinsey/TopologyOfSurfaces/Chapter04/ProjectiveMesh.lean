import Kinsey.TopologyOfSurfaces.Chapter04.ProjectiveFan
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Kinsey.TopologyOfSurfaces.Chapter02.Radial

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter02 Chapter07 Metric
noncomputable section

namespace ProjectiveFan

private def fold (x : UnitTwoSphere) := lines (globeCoordinates.symm x)

private lemma flip (x : Sky) : globeVector (anti x) = -globeVector x := by
  ext k
  fin_cases k <;> simp [globeVector,anti,Chapter01.opposite]

private lemma fold_eq (x y : UnitTwoSphere) :
    fold x = fold y ↔ x.val = y.val ∨ x.val = -y.val := by
  obtain ⟨a,rfl⟩ := globeCoordinates.surjective x
  obtain ⟨b,rfl⟩ := globeCoordinates.surjective y
  simp only [fold,Homeomorph.symm_apply_apply,figure_7_20.2.2]
  change a = b ∨ a = anti b ↔ globeVector a = globeVector b ∨ globeVector a = -globeVector b
  rw [← flip]
  have inj : Function.Injective globeVector :=
    fun _ _ h => globeCoordinates.injective (Subtype.ext h)
  rw [inj.eq_iff,inj.eq_iff]

private lemma off {i : Fin 10} (p : Face (mesh₃ i)) (b : Bool) :
    Supported (i,b) (weight p) := by
  intro v hv
  simp [weight,show v ∉ mesh₃ i from hv]

private lemma total {i : Fin 10} (p : Face (mesh₃ i)) : ∑ v, weight p v = 1 :=
  (meshChart mesh₃ i p).property.2.2

private def direction (i : Fin 10) (p : Face (mesh₃ i)) : UnitTwoSphere :=
  let x := ray (i,false) (weight p)
  ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (p031_l14 x (ray_ne_zero (off p false) (total p))).2⟩

def chart (i : Fin 10) (p : Face (mesh₃ i)) := fold (direction i p)

lemma cont (i : Fin 10) : Continuous (chart i) := by
  have hr : Continuous (fun p : Face (mesh₃ i) => ray (i,false) (weight p)) :=
    (ray (i,false)).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp (meshChart_cont mesh₃ i))
  have hd : Continuous (direction i) :=
    ((hr.norm.inv₀ fun p => norm_ne_zero_iff.mpr (ray_ne_zero (off p false) (total p))).smul hr).subtype_mk _
  exact figure_7_20.1.comp (globeCoordinates.symm.continuous.comp hd)

private lemma recover {i j : Fin 10} (p : Face (mesh₃ i)) (q : Face (mesh₃ j))
    (b : Bool) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (eq : a • ray (i,false) (weight p) = c • ray (j,b) (weight q)) :
    weight p = weight q := by
  have scaled {k : Fin 10} (r : Face (mesh₃ k)) (d : Bool) (t : ℝ) :
      Supported (k,d) (t • weight r) := by
    intro v hv
    simp [off r d v hv]
  rw [← map_smul,← map_smul] at eq
  have same := equal_weights (scaled p false a) (scaled q b c)
    (fun v => mul_nonneg ha.le ((meshChart mesh₃ i p).property.1 v))
    (fun v => mul_nonneg hc.le ((meshChart mesh₃ j q).property.1 v)) eq
  have sums : ∑ v, (a • weight p) v = ∑ v, (c • weight q) v :=
    congrArg (fun w : Weights => ∑ v, w v) same
  have ac : a = c := by
    simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,total p,total q,mul_one] using sums
  subst c
  funext v
  exact mul_left_cancel₀ ha.ne' (show a * weight p v = a * weight q v from congrFun same v)

lemma fibers (i j : Fin 10) (p : Face (mesh₃ i)) (q : Face (mesh₃ j)) :
    chart i p = chart j q ↔ weight p = weight q := by
  rw [chart,chart,fold_eq]
  constructor
  · have a := inv_pos.mpr (norm_pos_iff.mpr (ray_ne_zero (off p false) (total p)))
    have c := inv_pos.mpr (norm_pos_iff.mpr (ray_ne_zero (off q false) (total q)))
    rintro (h|h)
    · exact recover p q false a c h
    · apply recover p q true a c
      rw [ray_neg,smul_neg]
      exact h
  · intro h
    have hj := off q false
    rw [← h] at hj
    obtain ⟨b,eq⟩ := aligned (off p false) hj
    cases b
    · left
      simp only [direction,← h,eq]
    · right
      rw [ray_neg] at eq
      simp only [direction,← h,eq,norm_neg,smul_neg]

lemma covers (y : ProjectivePlane) : ∃ i p, chart i p = y := by
  obtain ⟨z,rfl⟩ := figure_7_20.2.1 y
  let x := globeCoordinates z
  obtain ⟨⟨i,b⟩,w,hw,hn,he⟩ := expand x.val
  have unit := mem_sphere_zero_iff_norm.mp x.property
  have pos : 0 < ∑ v, w v := by
    apply (Finset.sum_pos_iff_of_nonneg (fun v _ => hn v)).mpr
    by_contra! h
    have zero : w = 0 := funext fun v => le_antisymm (h v (Finset.mem_univ v)) (hn v)
    rw [← he,zero,map_zero,norm_zero] at unit
    exact zero_ne_one unit
  let a := (∑ v, w v)⁻¹
  have ha : 0 < a := inv_pos.mpr pos
  have supportA (v) (hv : v ∉ mesh₃ i) : (a • w) v = 0 := by simp [hw v hv]
  let u : MeshSpace mesh₃ := ⟨a • w,fun v => mul_nonneg ha.le (hn v),⟨i,supportA⟩,
    by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,a,inv_mul_cancel₀ pos.ne']⟩
  obtain ⟨p,hp⟩ := meshChart_on u i supportA
  have weights : weight p = a • w := congrArg (fun r : MeshSpace mesh₃ => r.val) hp
  have eq : ray (i,b) (weight p) = a • x.val := by rw [weights,map_smul,he]
  have hit : fold x = lines z := by simp [fold,x]
  refine ⟨i,p,Eq.trans ?_ hit⟩
  rw [chart,fold_eq]
  cases b
  · left
    simp only [direction,eq,norm_smul,Real.norm_of_nonneg ha.le,unit,mul_one,inv_smul_smul₀ ha.ne']
  · right
    rw [ray_neg,neg_eq_iff_eq_neg] at eq
    simp only [direction,eq,norm_neg,norm_smul,Real.norm_of_nonneg ha.le,unit,mul_one,
      smul_neg,inv_smul_smul₀ ha.ne']

end ProjectiveFan

theorem exercise_4_10 :
    ∃ T : Triangulation (Fin 10) (Fin 6) ProjectivePlane,
      T.labels = mesh₃ ∧ TriangulatedSurface T :=
  ⟨triangulateCharts exercise_4_12_3 ProjectiveFan.chart ProjectiveFan.cont
    ProjectiveFan.fibers ProjectiveFan.covers,rfl,exercise_4_12_3⟩
abbrev SixVertexProjectiveTriangulation := exercise_4_10

theorem exercise_4_13_3 : Nonempty (MeshSpace mesh₃ ≃ₜ ProjectivePlane) := by
  obtain ⟨T,he,_⟩ := exercise_4_10
  rw [← he]
  obtain ⟨e⟩ := meshCoordinates T
  exact ⟨e.symm⟩
abbrev ThirdMeshIsProjectivePlane := exercise_4_13_3

end
end Kinsey.TopologyOfSurfaces.Chapter04
