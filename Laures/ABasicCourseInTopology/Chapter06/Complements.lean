import Laures.ABasicCourseInTopology.Chapter06.Contractions
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Chapter02 ContinuousMap NormedSpace WithLp Set
open scoped unitInterval

abbrev Blocks (m k : ℕ) := WithLp 2 (Rn (m+1) × Rn k)
abbrev OffEquator (m k : ℕ) := {x : Blocks m k // ‖x‖ = 1 ∧ x.snd ≠ 0}

def exercise_6_3_105_equator (m k : ℕ) :
    C(↥(UnitSphere m),{x : Blocks m k // ‖x‖ = 1}) :=
  ⟨fun x => ⟨toLp 2 (x.val,0),by simpa using (show ‖x.val‖ = 1 from x.property)⟩,by fun_prop⟩
abbrev EquatorialInclusion := exercise_6_3_105_equator

theorem p125_l09 (m k : ℕ) : Function.Injective (exercise_6_3_105_equator m k) ∧
    ∀ x : {x : Blocks m k // ‖x‖ = 1},
      x ∈ range (exercise_6_3_105_equator m k) ↔ x.val.snd = 0 := by
  refine ⟨fun _ _ e => Subtype.ext (congrArg (fun p => p.val.fst) e),fun x => ?_⟩
  constructor
  · rintro ⟨v,rfl⟩; rfl
  · intro h
    have e : toLp 2 (x.val.fst,(0 : Rn k)) = x.val := by rw [← h] <;> rfl
    exact ⟨⟨x.val.fst,by simpa using (congrArg norm e).trans x.property⟩,Subtype.ext e⟩
abbrev EquatorRange := p125_l09

def shrink {m k : ℕ} (z : I × OffEquator m k) : Blocks m k :=
  toLp 2 (z.1.val • z.2.val.fst,z.2.val.snd)

theorem shrink_ne {m k : ℕ} (z : I × OffEquator m k) : shrink z ≠ 0 :=
  fun h => z.2.property.2 (congrArg WithLp.snd h)

-- n = m + k; k = 0 gives the empty rim, rather than a point.
def exercise_6_3_105 (m k : ℕ) : OffEquator m k ≃ₕ ↥(Rim k) where
  toFun := ⟨fun x => ⟨normalize x.val.snd,rim_norm.mpr (norm_normalize x.property.2)⟩,
    by
      unfold NormedSpace.normalize
      have h : ∀ x : OffEquator m k, ‖x.val.snd‖ ≠ 0 := fun x => norm_ne_zero_iff.mpr x.property.2
      fun_prop (disch := exact h _)⟩
  invFun := ⟨fun y => ⟨toLp 2 (0,y.val),by simpa using rim_norm.mp y.property,
    normOneNonzero (rim_norm.mp y.property)⟩,by fun_prop⟩
  left_inv := ⟨{
    toFun := fun z => ⟨normalize (shrink z),norm_normalize (shrink_ne z),
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (shrink_ne z))) z.2.property.2⟩
    continuous_toFun := by
      have hc : Continuous (shrink (m := m) (k := k)) := by unfold shrink; fun_prop
      exact ((hc.norm.inv₀ fun z => norm_ne_zero_iff.mpr (shrink_ne z)).smul hc).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by
      change normalize (shrink (0,x)) = toLp 2 (0,normalize x.val.snd)
      simp [NormedSpace.normalize,shrink,← WithLp.toLp_smul])
    map_one_left := fun x => Subtype.ext (by
      change normalize (shrink (1,x)) = x.val
      rw [show shrink (1,x) = x.val by simp [shrink] <;> rfl,
        normalize_eq_self_of_norm_eq_one x.property.1]) }⟩
  right_inv := sameMap fun y => Subtype.ext (normalize_eq_self_of_norm_eq_one (rim_norm.mp y.property))
abbrev EquatorComplementEquivalence := exercise_6_3_105

abbrev exercise_6_3_107_hyperplane {n : ℕ} (K : Type*) [Zero K] (j : Fin n) :=
  {x : Fin n → K | x j = 0}
abbrev CoordinateHyperplane := @exercise_6_3_107_hyperplane

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev CoordinateOpen (E : Type*) [Zero E] (K : Finset (Fin n)) :=
  {x : Fin n → E // ∀ i ∈ K, x i ≠ 0}

theorem p125_l17 (K : Finset (Fin n)) (x : Fin n → E) :
    x ∉ ⋃ i ∈ K, exercise_6_3_107_hyperplane E i ↔ ∀ i ∈ K, x i ≠ 0 := by
  simp [exercise_6_3_107_hyperplane]
abbrev AvoidSelectedHyperplanes := @p125_l17

abbrev Directions (E : Type*) [Norm E] := {x : E // ‖x‖ = 1}

def directionMap (K : Finset (Fin n)) : C(CoordinateOpen E K,↥K → Directions E) :=
  ⟨fun x i => ⟨normalize (x.val i),norm_normalize (x.property i i.property)⟩,by
    apply continuous_pi
    intro i
    have hc : Continuous (fun x : CoordinateOpen E K => x.val i) :=
      (continuous_apply _).comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (x.property i i.property)).smul hc).subtype_mk _⟩

def insertDirections (K : Finset (Fin n)) : C(↥K → Directions E,CoordinateOpen E K) :=
  ⟨fun u => ⟨fun i => if h : i ∈ K then (u ⟨i,h⟩).val else 0,fun i h => by
    simp only [dif_pos h]
    exact normOneNonzero (u ⟨i,h⟩).property⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      by_cases hi : i ∈ K
      · simp only [dif_pos hi]; fun_prop
      · simp only [dif_neg hi]; exact continuous_const⟩

def coordinateEquiv (K : Finset (Fin n)) : CoordinateOpen E K ≃ₕ (↥K → Directions E) where
  toFun := directionMap K
  invFun := insertDirections K
  right_inv := sameMap fun u => by
    funext i
    apply Subtype.ext
    simp [directionMap,insertDirections,i.property,normalize_eq_self_of_norm_eq_one (u i).property]
  left_inv := ⟨{
    toFun := fun z => ⟨fun i => (1-z.1.val) •
      (insertDirections K (directionMap K z.2)).val i + z.1.val • z.2.val i,fun i hi => by
        simpa [insertDirections,directionMap,hi] using radial_nonzero _ (z.2.property i hi) z.1⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      have inserted : Continuous (fun x : CoordinateOpen E K =>
          (insertDirections K (directionMap K x)).val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp
          ((insertDirections K).continuous.comp (directionMap K).continuous))
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (inserted.comp continuous_snd)).add (continuous_fst.subtype_val.smul
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
    map_zero_left := fun x => Subtype.ext (funext fun i => by simp)
    map_one_left := fun x => Subtype.ext (funext fun i => by simp) }⟩

def exercise_6_3_107_real (K : Finset (Fin n)) :
    CoordinateOpen ℝ K ≃ₕ (↥K → Directions ℝ) := coordinateEquiv K
abbrev RealCoordinateComplement := @exercise_6_3_107_real

theorem exercise_6_3_107_count (K : Finset (Fin n)) :
    DiscreteTopology (↥K → Directions ℝ) ∧ Nat.card (↥K → Directions ℝ) = 2 ^ K.card := by
  have e : {x : ℝ | ‖x‖ = 1} = {-1,1} := by
    simpa [Metric.sphere,Real.dist_eq,Real.norm_eq_abs] using Real.sphere_eq_pair 0 zero_le_one
  change DiscreteTopology (↥K → ↥({x : ℝ | ‖x‖ = 1} : Set ℝ)) ∧
    Nat.card (↥K → ↥({x : ℝ | ‖x‖ = 1} : Set ℝ)) = 2 ^ K.card
  rw [e]
  letI : Finite ↥({-1,1} : Set ℝ) := ((Set.finite_singleton (1 : ℝ)).insert (-1)).to_subtype
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_fun,Nat.card_coe_set_eq,Set.ncard_pair (by norm_num : (-1 : ℝ) ≠ 1),
    Nat.card_eq_fintype_card,Fintype.card_coe]
abbrev DiscreteSignCount := @exercise_6_3_107_count

def exercise_6_3_107_complex (K : Finset (Fin n)) : CoordinateOpen ℂ K ≃ₕ (↥K → Circle) :=
  (coordinateEquiv K).trans (Homeomorph.piCongrRight fun _ =>
    Homeomorph.setCongr (show {x : ℂ | ‖x‖ = 1} = Metric.sphere (0 : ℂ) 1 by
      ext; simp [Metric.mem_sphere])).toHomotopyEquiv
abbrev ComplexCoordinateTorus := @exercise_6_3_107_complex

end Laures.ABasicCourseInTopology.Chapter06
