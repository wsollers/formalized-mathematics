import Kinsey.TopologyOfSurfaces.Chapter04.MeshSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Kinsey.TopologyOfSurfaces.Chapter04.ProjectiveFan
open Chapter02 Function
noncomputable section

abbrev Side := Fin 10 × Bool
abbrev Weights := Fin 6 → ℝ
private abbrev Triple := Fin 3 → ℤ

-- The twelve vertices occur in opposite pairs. Each row of `plane` is
-- the outward normal of one lift of the corresponding triangle in list 3.
private def tip : Fin 6 → Triple :=
  ![![0,1,2],![0,-1,2],![2,0,1],![-1,2,0],![2,0,-1],![1,2,0]]

private def plane : Fin 10 → Triple :=
  ![![3,0,6],![4,-4,4],![6,-3,0],![4,-4,-4],![3,0,-6],
    ![6,3,0],![4,4,-4],![0,6,-3],![0,6,3],![4,4,4]]

private def dot (a b : Triple) := a 0*b 0 + a 1*b 1 + a 2*b 2
private def normal (i : Side) : Triple := if i.2 then -plane i.1 else plane i.1
private def liftTip (i : Side) (v : Fin 6) : Triple :=
  let u := if dot (plane i.1) (tip v) < 0 then -tip v else tip v
  if i.2 then -u else u

-- Check only integer equalities and inequalities. In particular, an
-- edge has a second supporting plane that separates the third vertex.
private lemma faceTest : ∀ (i : Side) (v : Fin 6) (b : Bool),
    let t := if b then -tip v else tip v
    dot (normal i) t ≤ 12 ∧
      (dot (normal i) t = 12 ↔ v ∈ mesh₃ i.1 ∧ t = liftTip i v) := by
  decide +kernel

private lemma edgeTest : ∀ (i : Side) (v : Fin 6), v ∈ mesh₃ i.1 →
    ∃ j : Side, dot (normal j) (liftTip i v) < 12 ∧
      ∀ u ∈ mesh₃ i.1, u ≠ v → dot (normal j) (liftTip i u) = 12 := by
  decide +kernel

private lemma alignTest : ∀ i j : Fin 10, ∃ b : Bool,
    ∀ v ∈ mesh₃ i, v ∈ mesh₃ j → liftTip (i,false) v = liftTip (j,b) v := by
  decide +kernel

private def vertex (i : Side) (v : Fin 6) : Point 3 :=
  WithLp.toLp 2 fun k => (liftTip i v k : ℝ)

private def height (i : Side) : Point 3 →ₗ[ℝ] ℝ where
  toFun x := (normal i 0 : ℝ)*x 0 + (normal i 1 : ℝ)*x 1 + (normal i 2 : ℝ)*x 2
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' a x := by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private lemma height_vertex (i j : Side) (v : Fin 6) :
    height i (vertex j v) = (dot (normal i) (liftTip j v) : ℝ) := by
  change (normal i 0 : ℝ)*liftTip j v 0 + (normal i 1 : ℝ)*liftTip j v 1 +
    (normal i 2 : ℝ)*liftTip j v 2 = _
  simp [dot]

private lemma support (i j : Side) (v : Fin 6) :
    height i (vertex j v) ≤ 12 ∧
      (height i (vertex j v) = 12 ↔ v ∈ mesh₃ i.1 ∧ liftTip j v = liftTip i v) := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, liftTip j v = if b then -tip v else tip v := by
    by_cases sign : dot (plane j.1) (tip v) < 0
    · exact ⟨!j.2,by cases hj : j.2 <;> simp [liftTip,sign,hj]⟩
    · exact ⟨j.2,by simp [liftTip,sign]⟩
  rw [height_vertex,hb]
  obtain ⟨le,iff⟩ := faceTest i v b
  refine ⟨by exact_mod_cast le,?_⟩
  exact_mod_cast iff

private lemma own (i : Side) {v : Fin 6} (hv : v ∈ mesh₃ i.1) :
    height i (vertex i v) = 12 := (support i i v).2.mpr ⟨hv,rfl⟩

def Supported (i : Side) (w : Weights) := ∀ v, v ∉ mesh₃ i.1 → w v = 0

def ray (i : Side) : Weights →ₗ[ℝ] Point 3 where
  toFun w := ∑ v, w v • vertex i v
  map_add' w z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a w := by simp [Finset.smul_sum,smul_smul]

lemma ray_neg (i : Fin 10) (w : Weights) : ray (i,true) w = -ray (i,false) w := by
  have neg (v) : vertex (i,true) v = -vertex (i,false) v := by
    ext k
    simp [vertex,liftTip]
  change ∑ v, w v • vertex (i,true) v = -∑ v, w v • vertex (i,false) v
  simp only [neg,smul_neg,Finset.sum_neg_distrib]

private lemma eval (i j : Side) (w : Weights) :
    height i (ray j w) = ∑ v, w v * height i (vertex j v) := by
  change height i (∑ v, w v • vertex j v) = _
  simp only [map_sum,map_smul,smul_eq_mul]

private lemma level {i : Side} {w : Weights} (hw : Supported i w) :
    height i (ray i w) = (∑ v, w v) * 12 := by
  rw [eval,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ mesh₃ i.1
  · rw [own i h]
  · rw [hw v h,zero_mul,zero_mul]

lemma ray_ne_zero {i : Side} {w : Weights} (hw : Supported i w) (total : ∑ v, w v = 1) :
    ray i w ≠ 0 := by
  intro h
  have eq := level hw
  rw [h,map_zero,total] at eq
  norm_num at eq

private lemma edge (i : Side) {v : Fin 6} (hv : v ∈ mesh₃ i.1) :
    ∃ j : Side, ∃ c : ℝ, 0 < c ∧ ∀ w, Supported i w →
      height i (ray i w) - height j (ray i w) = w v * c := by
  obtain ⟨j,lower,others⟩ := edgeTest i v hv
  refine ⟨j,12 - height j (vertex i v),sub_pos.mpr ?_,?_⟩
  · rw [height_vertex]; exact_mod_cast lower
  intro w hw
  rw [level hw,Finset.sum_mul,eval,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
  · ring
  · intro u _ ne
    by_cases hu : u ∈ mesh₃ i.1
    · have eq : height j (vertex i u) = 12 := by
        rw [height_vertex]; exact_mod_cast others u hu ne
      rw [eq,sub_self]
    · simp [hw u hu]

private lemma unique {i : Side} {w z : Weights} (hw : Supported i w) (hz : Supported i z)
    (eq : ray i w = ray i z) : w = z := by
  funext v
  by_cases hv : v ∈ mesh₃ i.1
  · obtain ⟨j,c,hc,h⟩ := edge i hv
    exact mul_right_cancel₀ hc.ne' (by rw [← h w hw,← h z hz,eq])
  · rw [hw v hv,hz v hv]

private def pad (i : Side) : (↥(mesh₃ i.1) → ℝ) →ₗ[ℝ] Weights where
  toFun p v := if h : v ∈ mesh₃ i.1 then p ⟨v,h⟩ else 0
  map_add' p q := by funext v; by_cases h : v ∈ mesh₃ i.1 <;> simp [h]
  map_smul' a p := by funext v; by_cases h : v ∈ mesh₃ i.1 <;> simp [h]

-- The three edge tests give independence. A maximal supporting
-- functional then makes every coefficient in this basis nonnegative.
theorem expand (x : Point 3) :
    ∃ i w, Supported i w ∧ (∀ v, 0 ≤ w v) ∧ ray i w = x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => height j x) Finset.univ_nonempty
  have off (p) : Supported i (pad i p) := by
    intro v h
    simp [pad,h]
  have inj : Injective ((ray i).comp (pad i)) := by
    intro p q he
    have eq := unique (off p) (off q) he
    funext v
    simpa [pad,v.property] using congrFun eq v.val
  have dim : Module.finrank ℝ (↥(mesh₃ i.1) → ℝ) = Module.finrank ℝ (Point 3) := by
    simp [Point,p013_l25,exercise_4_12_3.1 i.1]
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj x
  change ray i (pad i p) = x at hp
  refine ⟨i,pad i p,off p,fun v => ?_,hp⟩
  by_cases hv : v ∈ mesh₃ i.1
  · obtain ⟨j,c,hc,h⟩ := edge i hv
    refine nonneg_of_mul_nonneg_left ?_ hc
    rw [← h _ (off p),hp]
    exact sub_nonneg.mpr (hi j (Finset.mem_univ _))
  · exact le_of_eq (off p v hv).symm

lemma aligned {i j : Fin 10} {w : Weights} (hi : Supported (i,false) w)
    (hj : Supported (j,false) w) : ∃ b : Bool, ray (i,false) w = ray (j,b) w := by
  obtain ⟨b,h⟩ := alignTest i j
  refine ⟨b,?_⟩
  change ∑ v, w v • vertex (i,false) v = ∑ v, w v • vertex (j,b) v
  apply Finset.sum_congr rfl
  intro v _
  by_cases a : v ∈ mesh₃ i
  · by_cases d : v ∈ mesh₃ j
    · simp [vertex,h v a d]
    · simp [hj v d]
  · simp [hi v a]

private lemma bound (i j : Side) {w : Weights} (hw : ∀ v, 0 ≤ w v) (v : Fin 6) :
    w v * height i (vertex j v) ≤ w v * 12 :=
  mul_le_mul_of_nonneg_left (support i j v).1 (hw v)

private lemma upper (i j : Side) {w : Weights} (hw : ∀ v, 0 ≤ w v) :
    height i (ray j w) ≤ (∑ v, w v) * 12 := by
  rw [eval,Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => bound i j hw v

theorem equal_weights {i j : Side} {w z : Weights}
    (hi : Supported i w) (hj : Supported j z) (hw : ∀ v, 0 ≤ w v) (hz : ∀ v, 0 ≤ z v)
    (eq : ray i w = ray j z) : w = z := by
  have sat : height i (ray j z) = (∑ v, z v) * 12 := by
    apply le_antisymm (upper i j hz)
    rw [← eq,level hi,← level hj,← eq]
    exact upper j i hw
  rw [eval,Finset.sum_mul] at sat
  have agree (v) (hne : z v ≠ 0) : v ∈ mesh₃ i.1 ∧ liftTip j v = liftTip i v := by
    have he := (Finset.sum_eq_sum_iff_of_le (fun u _ => bound i j hz u)).mp sat v
      (Finset.mem_univ v)
    exact (support i j v).2.mp (mul_left_cancel₀ hne he)
  have sub : Supported i z := fun v h => by
    by_contra ne
    exact h (agree v ne).1
  apply unique hi sub
  rw [eq]
  change ∑ v, z v • vertex j v = ∑ v, z v • vertex i v
  apply Finset.sum_congr rfl
  intro v _
  by_cases zero : z v = 0
  · simp [zero]
  · simp [vertex,(agree v zero).2]

end
end Kinsey.TopologyOfSurfaces.Chapter04.ProjectiveFan
