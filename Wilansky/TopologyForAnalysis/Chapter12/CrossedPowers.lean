import Wilansky.TopologyForAnalysis.Chapter12.CommonTopologies
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.ContinuousOn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Filter Set Topology TopologicalSpace

namespace CrossedPowers

abbrev Vectors := ℕ →₀ ℤ

def pairing (x y : Vectors) := Finsupp.linearCombination ℤ (y : ℕ → ℤ) x

private theorem pairingSymmetric (x y : Vectors) : pairing x y = pairing y x := by
  have extend (u v : Vectors) (support : Finset ℕ) (covers : u.support ⊆ support) :
      pairing u v = ∑ i ∈ support, u i * v i := by
    simp only [pairing,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    exact Finset.sum_subset covers fun i _ absent => by
      rw [Finsupp.notMem_support_iff.mp absent,zero_mul]
  rw [extend x y (x.support ∪ y.support) Finset.subset_union_left,extend y x (x.support ∪ y.support)
    Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] private theorem pairSum (x y z : Vectors) :
    pairing (x+y) z = pairing x z + pairing y z := map_add _ _ _
@[simp] private theorem pairSumRight (x y z : Vectors) :
    pairing x (y+z) = pairing x y + pairing x z := by
  rw [pairingSymmetric,pairSum,pairingSymmetric y,pairingSymmetric z]
@[simp] private theorem pairZero (x : Vectors) : pairing 0 x = 0 := map_zero _
@[simp] private theorem pairZeroRight (x : Vectors) : pairing x 0 = 0 := by
  rw [pairingSymmetric,pairZero]
@[simp] private theorem pairNeg (x y : Vectors) : pairing (-x) y = -pairing x y :=
  map_neg _ _

-- The tag distinguishes two topologized copies from their common algebraic carrier.
@[ext] structure Shear (tag : Option Bool) where
  horizontal : Vectors
  vertical : Vectors
  center : ℤ

variable {tag : Option Bool}

instance : Group (Shear tag) where
  one := ⟨0,0,0⟩
  mul p q := ⟨p.horizontal + q.horizontal,p.vertical + q.vertical,
    p.center + q.center + pairing p.horizontal q.vertical⟩
  inv p := ⟨-p.horizontal,-p.vertical,-p.center + pairing p.horizontal p.vertical⟩
  one_mul p := by
    refine Shear.ext (zero_add _) (zero_add _) ?_
    change 0 + p.center + pairing 0 p.vertical = p.center
    simp
  mul_one p := by
    refine Shear.ext (add_zero _) (add_zero _) ?_
    change p.center + 0 + pairing p.horizontal 0 = p.center
    simp
  mul_assoc p q r := by
    apply Shear.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    change p.center + q.center + pairing p.horizontal q.vertical + r.center +
      pairing (p.horizontal + q.horizontal) r.vertical =
      p.center + (q.center + r.center + pairing q.horizontal r.vertical) +
        pairing p.horizontal (q.vertical + r.vertical)
    rw [pairSum,pairSumRight]
    abel
  inv_mul_cancel p := by
    apply Shear.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    change -p.center + pairing p.horizontal p.vertical + p.center +
      pairing (-p.horizontal) p.vertical = 0
    rw [pairNeg]
    abel

def FrozenVectors := Vectors
instance : TopologicalSpace FrozenVectors := ⊥
instance : DiscreteTopology FrozenVectors := ⟨rfl⟩
instance : AddCommGroup FrozenVectors := inferInstanceAs (AddCommGroup Vectors)

def coordinates (p : Shear tag) : (ℕ → ℤ) × (ℕ → ℤ) × ℤ :=
  (p.horizontal,p.vertical,p.center)

def frozen {side : Bool} (p : Shear (some side)) : FrozenVectors :=
  if side then p.vertical else p.horizontal

def observe {side : Bool} (p : Shear (some side)) := (coordinates p,frozen p)

instance {side : Bool} : TopologicalSpace (Shear (some side)) :=
  induced observe inferInstance

private theorem observed {side : Bool} : Continuous (observe (side := side)) :=
  continuous_induced_dom

private theorem continuousPairing :
    Continuous (fun p : FrozenVectors × (ℕ → ℤ) =>
      Finsupp.linearCombination ℤ p.2 (show Vectors from p.1)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro x
  change Continuous (fun y : ℕ → ℤ => ∑ i ∈ (show Vectors from x).support,
    (show Vectors from x) i • y i)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply (A := fun _ : ℕ => ℤ) i).const_smul ((show Vectors from x) i)

private theorem crossContinuous {side : Bool} :
    Continuous (fun p : Shear (some side) × Shear (some side) =>
      pairing p.1.horizontal p.2.vertical) := by
  cases side
  · exact continuousPairing.comp
      ((observed.snd.comp continuous_fst).prodMk (observed.fst.snd.fst.comp continuous_snd))
  conv => arg 1; ext p; rw [pairingSymmetric]
  exact continuousPairing.comp
    ((observed.snd.comp continuous_snd).prodMk (observed.fst.fst.comp continuous_fst))

instance {side : Bool} : IsTopologicalGroup (Shear (some side)) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have left := (observed (side := side)).comp
      (continuous_fst : Continuous (Prod.fst : Shear (some side) × Shear (some side) → _))
    have right := (observed (side := side)).comp
      (continuous_snd : Continuous (Prod.snd : Shear (some side) × Shear (some side) → _))
    have discretePart : Continuous (fun p : Shear (some side) × Shear (some side) =>
        frozen (p.1 * p.2)) := by
      cases side <;> exact left.snd.add right.snd
    exact ((left.fst.fst.add right.fst.fst).prodMk
      ((left.fst.snd.fst.add right.fst.snd.fst).prodMk
        ((left.fst.snd.snd.add right.fst.snd.snd).add crossContinuous))).prodMk discretePart
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have regular := observed (side := side)
    have diagonal := (crossContinuous (side := side)).comp (continuous_id.prodMk continuous_id)
    have discretePart : Continuous (fun p : Shear (some side) => frozen p⁻¹) := by
      cases side <;> exact regular.snd.neg
    exact (regular.fst.fst.neg.prodMk
      (regular.fst.snd.fst.neg.prodMk (regular.fst.snd.snd.neg.add diagonal))).prodMk discretePart

def identify (side : Bool) : Shear (some side) ≃* Shear none where
  toFun p := ⟨p.horizontal,p.vertical,p.center⟩
  invFun p := ⟨p.horizontal,p.vertical,p.center⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem graphClosed :
    IsClosed {p : Shear (some true) × Shear (some false) |
      identify true p.1 = identify false p.2} := by
  have same : {p : Shear (some true) × Shear (some false) |
      identify true p.1 = identify false p.2} =
      {p | coordinates p.1 = coordinates p.2} := by
    ext p
    exact ⟨fun equal => congrArg coordinates equal,fun equal =>
      Shear.ext (Finsupp.ext fun i => congrFun (congrArg Prod.fst equal) i)
        (Finsupp.ext fun i => congrFun (congrArg (fun q => q.2.1) equal) i)
        (congrArg (fun q => q.2.2) equal)⟩
  rw [same]
  exact isClosed_eq (observed.fst.comp continuous_fst) (observed.fst.comp continuous_snd)

private def along (side : Bool) (n : ℕ) : Shear (some side) :=
  if side then ⟨Finsupp.single n 1,0,0⟩ else ⟨0,Finsupp.single n 1,0⟩

private theorem alongLimit (side : Bool) : Tendsto (along side) atTop (𝓝 1) := by
  have pointwise : Tendsto (fun n : ℕ => ⇑(Finsupp.single n (1 : ℤ))) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n large
    simp [Finsupp.single_apply,large.ne']
  refine (show IsInducing (observe (side := side)) from ⟨rfl⟩).tendsto_nhds_iff.mpr ?_
  cases side
  · exact (tendsto_const_nhds.prodMk_nhds
      (pointwise.prodMk_nhds tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds
  exact (pointwise.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds

private theorem noSeparatedCoarsening [TopologicalSpace (Shear none)]
    [IsTopologicalGroup (Shear none)] (left : Continuous (identify true))
    (right : Continuous (identify false)) : ¬ T2Space (Shear none) := by
  intro separated
  let central : Shear none := ⟨0,0,1⟩
  let a := identify true ∘ along true
  let b := identify false ∘ along false
  have first : Tendsto a atTop (𝓝 1) := by
    simpa only [map_one] using (left.tendsto 1).comp (alongLimit true)
  have second : Tendsto b atTop (𝓝 1) := by
    simpa only [map_one] using (right.tendsto 1).comp (alongLimit false)
  have cross (n : ℕ) : a n * b n = central * (b n * a n) := by
    apply Shear.ext
    · change Finsupp.single n (1 : ℤ) + 0 = 0 + (0 + Finsupp.single n 1)
      simp
    · change 0 + Finsupp.single n (1 : ℤ) = 0 + (Finsupp.single n 1 + 0)
      simp
    change 0 + 0 + pairing (Finsupp.single n 1) (Finsupp.single n 1) =
      1 + (0 + 0 + pairing 0 0) + pairing 0 (Finsupp.single n 1 + 0)
    simp [pairing]
  have other : Tendsto (fun n => a n * b n) atTop (𝓝 central) := by
    simp_rw [cross]
    simpa using (second.mul first).const_mul central
  have equal : (1 : Shear none) = central := by
    simpa using tendsto_nhds_unique (first.mul second) other
  exact zero_ne_one (show (0 : ℤ) = 1 from congrArg Shear.center equal)

def productMap (p : Shear (some true) × Shear (some false)) :=
  identify true p.1 * identify false p.2

end CrossedPowers
open CrossedPowers

theorem problem_12_3_202_counterexample :
    IsTopologicalGroup (Shear (some true)) ∧ IsTopologicalGroup (Shear (some false)) ∧
    IsClosed {p : Shear (some true) × Shear (some false) |
      identify true p.1 = identify false p.2} ∧
    ∀ t : TopologicalSpace (Shear none), @IsTopologicalGroup (Shear none) t _ →
      @Continuous _ _ _ t (identify true) → @Continuous _ _ _ t (identify false) →
        ¬ @T2Space (Shear none) t :=
  ⟨inferInstance,inferInstance,graphClosed,fun t group left right => by
    letI := t
    exact noSeparatedCoarsening left right⟩
abbrev ClosedIdentificationGraphWithoutSeparatedCommonGroupTopology :=
  problem_12_3_202_counterexample -- 286:67-287:4

theorem problem_12_3_201_counterexample :
    letI : TopologicalSpace (Shear none) := coinduced productMap inferInstance
    IsQuotientMap productMap ∧ ¬ IsTopologicalGroup (Shear none) := by
  letI : TopologicalSpace (Shear none) := coinduced productMap inferInstance
  have quotient : IsQuotientMap productMap := by
    refine ⟨⟨rfl⟩,fun x => ⟨((identify true).symm x,1),?_⟩⟩
    simp [productMap]
  refine ⟨quotient,fun group => ?_⟩
  obtain ⟨left,right,_⟩ := problem_12_3_201_universal (identify true) (identify false) quotient
  exact noSeparatedCoarsening left right
    ((problem_12_3_202 (identify true) (identify false) quotient).mpr graphClosed)
abbrev NoncommutativeMultiplicationQuotientNeedNotBeGroupTopology :=
  problem_12_3_201_counterexample -- 286:60-66

end Wilansky.TopologyForAnalysis.Chapter12
