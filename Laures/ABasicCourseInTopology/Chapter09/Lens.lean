import Laures.ABasicCourseInTopology.Chapter09.Monodromy
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Coprime.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter07 Module

abbrev ComplexPair := EuclideanSpace ℂ (Fin 2)
abbrev ThreeSphere := {point : ComplexPair // ‖point‖ = 1}
abbrev Cyclic (m : ℕ) := Multiplicative (ZMod m)

variable {m : ℕ} [NeZero m]

def phase (weight : (ZMod m)ˣ) (g : Cyclic m) : Circle :=
  ZMod.toCircle (weight.val * g.toAdd)

theorem p202_l17 (weight : (ZMod m)ˣ) :
    Function.Injective (phase weight) ∧
      ∀ representative : ℤ, weight.val = representative →
        (phase weight (Multiplicative.ofAdd 1) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * representative / m) := by
  constructor
  · intro g h samePhase
    exact Multiplicative.toAdd.injective
      (weight.isUnit.mul_right_injective (ZMod.injective_toCircle samePhase))
  · intro representative residue
    simpa [phase,residue] using ZMod.toCircle_intCast (N := m) representative
abbrev PrimitiveLensCharacters := @p202_l17

variable (weights : Fin 2 → (ZMod m)ˣ)

def rotatePair (g : Cyclic m) (point : ThreeSphere) : ThreeSphere :=
  ⟨WithLp.toLp 2 (fun index => (phase (weights index) g : ℂ) * point.val index),by
    rw [EuclideanSpace.norm_eq]
    simpa [norm_mul] using (show Real.sqrt (∑ index, ‖point.val index‖ ^ 2) = 1 from
      (EuclideanSpace.norm_eq point.val).symm.trans point.property)⟩

def lensAction : MulAction (Cyclic m) ThreeSphere where
  smul := rotatePair weights
  one_smul point := by
    apply Subtype.ext
    ext index : 1
    change (phase (weights index) (1 : Cyclic m) : ℂ) * point.val index = point.val index
    simp [phase]
  mul_smul g h point := by
    apply Subtype.ext
    ext index : 1
    change (phase (weights index) (g * h) : ℂ) * point.val index =
      (phase (weights index) g : ℂ) * ((phase (weights index) h : ℂ) * point.val index)
    simp [phase,mul_add,AddChar.map_add_eq_mul,mul_assoc]

local instance cyclicTopology : TopologicalSpace (Cyclic m) := ⊥
local instance cyclicDiscrete : DiscreteTopology (Cyclic m) := ⟨rfl⟩

theorem example_9_3_4_free :
    letI := lensAction weights
    ContinuousSMul (Cyclic m) ThreeSphere ∧ Free (Cyclic m) ThreeSphere := by
  letI := lensAction weights
  constructor
  · constructor
    apply continuous_prod_of_discrete_left.mpr
    intro g
    change Continuous (rotatePair weights g)
    unfold rotatePair
    apply Continuous.subtype_mk
    have coordinatesContinuous : Continuous (fun point : ThreeSphere =>
        fun index : Fin 2 => (phase (weights index) g : ℂ) * point.val index) := by
      apply continuous_pi
      intro index
      exact continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) index).comp continuous_subtype_val)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp coordinatesContinuous
  intro point
  apply eq_bot_iff.mpr
  intro g fixes
  have nonzero : ∃ index, point.val index ≠ 0 := by
    by_contra! allZero
    have zeroPair : point.val = 0 := by ext index : 1; exact allZero index
    exact one_ne_zero (point.property.symm.trans (by rw [zeroPair,norm_zero]))
  obtain ⟨index,nonzeroEntry⟩ := nonzero
  have fixed : rotatePair weights g point = point := MulAction.mem_stabilizer_iff.mp fixes
  have same : (phase (weights index) g : ℂ) * point.val index = point.val index :=
    congrArg (fun pair : ThreeSphere => pair.val index) fixed
  apply Subgroup.mem_bot.mpr
  apply (p202_l17 (weights index)).1
  have trivialPhase : phase (weights index) g = 1 :=
    Subtype.ext (mul_right_cancel₀ nonzeroEntry (same.trans (one_mul _).symm))
  rw [trivialPhase]
  simp [phase]
abbrev FreeWeightedSphereAction := @example_9_3_4_free

abbrev example_9_3_4_lens :=
  letI := lensAction weights
  OrbitSpace (Cyclic m) ThreeSphere
abbrev LensSpace := @example_9_3_4_lens

theorem example_9_3_4_bundle :
    letI := lensAction weights
    Principal (Cyclic m) (project (Cyclic m) (X := ThreeSphere)) ∧ T2Space (LensSpace weights) := by
  letI := lensAction weights
  letI := (example_9_3_4_free weights).1
  exact corollary_9_3_3 (example_9_3_4_free weights).2
abbrev LensProjection := @example_9_3_4_bundle

theorem example_9_3_4_modulus_counterexample :
    ∃ p : Fin 2 → ℤ, (∀ i, IsCoprime (p i) 0) ∧
      ∃ x : ThreeSphere, ∃ k : ℤ, k ≠ 0 ∧ ∀ i,
        Complex.exp (2 * Real.pi * Complex.I * p i / 0) ^ k * x.val i = x.val i := by
  let x : ThreeSphere := ⟨PiLp.single 2 (0 : Fin 2) (1 : ℂ),by simp⟩
  exact ⟨fun _ => 1,fun _ => isCoprime_one_left,x,1,one_ne_zero,fun i => by simp⟩
abbrev ZeroModulusFixesSpherePoint := example_9_3_4_modulus_counterexample

-- `hd : d ≠ 0` added because of Errata Laures-028.
theorem example_9_3_4_modulus_corrected (d : ℤ) (hd : d ≠ 0) (p : Fin 2 → ℤ)
    (coprime : ∀ i, IsCoprime (p i) d) :
    letI : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
    ∃ w : Fin 2 → (ZMod d.natAbs)ˣ,
      (∀ i, Function.Injective (phase (w i)) ∧
        (phase (w i) (Multiplicative.ofAdd 1) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * p i / d)) ∧
      letI := lensAction w
      (ContinuousSMul (Cyclic d.natAbs) ThreeSphere ∧ Free (Cyclic d.natAbs) ThreeSphere) ∧
        Principal (Cyclic d.natAbs) (project (Cyclic d.natAbs) (X := ThreeSphere)) ∧
        T2Space (LensSpace w) := by
  letI : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
  let q (i : Fin 2) := if d < 0 then -p i else p i
  have vanishes : (d : ZMod d.natAbs) = 0 := by
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd] using dvd_refl d
  have unit (i) : IsUnit (q i : ZMod d.natAbs) := by
    have bezout : IsCoprime (q i) d := by
      unfold q
      split
      · exact (coprime i).neg_left
      · exact coprime i
    have reduced := bezout.intCast (R := ZMod d.natAbs)
    rw [vanishes,isCoprime_zero_right] at reduced
    exact reduced
  let w (i) := (unit i).unit
  refine ⟨w,?_,example_9_3_4_free w,example_9_3_4_bundle w⟩
  intro i
  refine ⟨(p202_l17 (w i)).1,?_⟩
  rw [(p202_l17 (w i)).2 (q i) (unit i).unit_spec]
  have cast : (d.natAbs : ℂ) = ((|d| : ℤ) : ℂ) := by
    rw [← Int.natCast_natAbs,Int.cast_natCast]
  rw [cast]
  by_cases h : d < 0
  · simp only [q,if_pos h,abs_of_neg h,Int.cast_neg,mul_neg,neg_div_neg_eq]
  · simp only [q,if_neg h,abs_of_nonneg (le_of_not_gt h)]
abbrev SignedLensProjection := example_9_3_4_modulus_corrected

def realSphereModel : ThreeSphere ≃ₜ ↥(UnitSphere 3) := by
  have dimension : finrank ℝ ComplexPair = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ComplexPair]
    simp [ComplexPair,Complex.finrank_real_complex]
  let frame := (stdOrthonormalBasis ℝ ComplexPair).reindex (finCongr dimension)
  exact {
    toFun point := ⟨frame.repr point.val, (frame.repr.norm_map _).trans point.property⟩
    invFun point := ⟨frame.repr.symm point.val,(frame.repr.symm.norm_map _).trans point.property⟩
    left_inv point := Subtype.ext (frame.repr.symm_apply_apply _)
    right_inv point := Subtype.ext (frame.repr.apply_symm_apply _)
    continuous_toFun := (frame.repr.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (frame.repr.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

def exercise_9_3_157 (base : LensSpace weights) : FundamentalGroup (LensSpace weights) base ≃* Cyclic m := by
  letI := lensAction weights
  letI := (example_9_3_4_free weights).1
  letI := theorem_7_2_8 3 (by decide)
  letI : SimplyConnectedSpace ThreeSphere := realSphereModel.toHomotopyEquiv.simplyConnectedSpace
  let bundle := (example_9_3_4_bundle weights).1
  exact corollary_9_3_6 bundle ⟨(bundle.surjective base).choose,(bundle.surjective base).choose_spec⟩
abbrev LensFundamentalGroup := @exercise_9_3_157

end Laures.ABasicCourseInTopology.Chapter09
