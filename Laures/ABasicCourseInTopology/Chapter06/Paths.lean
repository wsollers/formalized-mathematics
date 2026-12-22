import Mathlib.Topology.Path
import Laures.ABasicCourseInTopology.Chapter03.Connectivity
import Mathlib.Logic.Equiv.Sum

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Set Topology
open scoped unitInterval

abbrev definition_6_1_1 (X : Type*) [TopologicalSpace X] := C(I,X)
abbrev Paths := definition_6_1_1

variable {X : Type*} [TopologicalSpace X]

def p109_l20 : C(Paths X,X × X) :=
  ⟨fun p => (p 0,p 1), (continuous_eval_const 0).prodMk (continuous_eval_const 1)⟩
abbrev Endpoints := @p109_l20

def p110_l09 : C(X,Paths X) :=
  (⟨Prod.fst,continuous_fst⟩ : C(X × I,X)).curry
abbrev StationaryPaths := @p110_l09

def p110_l11 : C(Paths X,Paths X) :=
  ⟨fun p => p.comp ⟨σ,unitInterval.continuous_symm⟩, ContinuousMap.continuous_precomp _⟩
abbrev ReversePaths := @p110_l11

theorem p110_l12 (p : Paths X) : range (p110_l11 p) = range p ∧
    p109_l20 (p110_l11 p) = (p 1,p 0) := by
  exact ⟨unitInterval.symm_involutive.surjective.range_comp p,
    Prod.ext (congrArg p unitInterval.symm_zero) (congrArg p unitInterval.symm_one)⟩
abbrev ReversalImageAndEnds := @p110_l12

abbrev p110_l27 (X : Type*) [TopologicalSpace X] :=
  {z : Paths X × Paths X // z.1 1 = z.2 0}
abbrev Composable := p110_l27

def first (z : Composable X) : Path (z.val.1 0) (z.val.1 1) := ⟨z.val.1,rfl,rfl⟩
def second (z : Composable X) : Path (z.val.1 1) (z.val.2 1) := ⟨z.val.2,z.property.symm,rfl⟩

def p110_l16 : C(Composable X,Paths X) :=
  ⟨fun z => ((first z).trans (second z)).toContinuousMap,
    ContinuousMap.continuous_of_continuous_uncurry _ (Path.trans_continuous_family first
      (continuous_eval.comp (((continuous_subtype_val.comp continuous_fst).fst).prodMk continuous_snd))
      second
      (continuous_eval.comp (((continuous_subtype_val.comp continuous_fst).snd).prodMk continuous_snd)))⟩
abbrev Splice := @p110_l16

def early : C(I,I) :=
  ⟨fun t => ⟨t.val / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by apply Continuous.subtype_mk; fun_prop⟩
def late : C(I,I) :=
  ⟨fun t => ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1,t.property.2]⟩,
    by apply Continuous.subtype_mk; fun_prop⟩

theorem figure_6_1 (z : Composable X) (t : I) :
    p110_l16 z (early t) = z.val.1 t ∧ p110_l16 z (late t) = z.val.2 t := by
  change ((first z).trans (second z)) (early t) = first z t ∧
    ((first z).trans (second z)) (late t) = second z t
  constructor
  · rw [← Path.extend_apply _ (early t).property, Path.extend_trans_of_le_half _ _
      (show (early t).val ≤ 1 / 2 by change t.val / 2 ≤ _; linarith [t.property.2]),
      show 2 * (early t).val = t.val by change 2 * (t.val / 2) = _; ring, Path.extend_apply _ t.property]
  · rw [← Path.extend_apply _ (late t).property, Path.extend_trans_of_half_le _ _
      (show 1 / 2 ≤ (late t).val by change _ ≤ (t.val + 1) / 2; linarith [t.property.1]),
      show 2 * (late t).val - 1 = t.val by change 2 * ((t.val + 1) / 2) - 1 = _; ring,
      Path.extend_apply _ t.property]
abbrev SpliceOnBothHalves := @figure_6_1

def cut : C(Paths X,Composable X) :=
  ⟨fun p => ⟨(p.comp early,p.comp late),congrArg p (show early 1 = late 0 by
      apply Subtype.ext; norm_num [early,late])⟩,
    ((ContinuousMap.continuous_precomp early).prodMk
      (ContinuousMap.continuous_precomp late)).subtype_mk _⟩

def remark_6_1_2 : Composable X ≃ₜ Paths X where
  toFun := p110_l16
  invFun := cut
  continuous_toFun := p110_l16.continuous
  continuous_invFun := cut.continuous
  left_inv z := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (figure_6_1 z t).1)
    (ContinuousMap.ext fun t => (figure_6_1 z t).2))
  right_inv p := by
    ext t
    rcases le_total t.val (1/2) with h|h
    · let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
      have e : early s = t := Subtype.ext (by change 2*t.val/2 = _; ring)
      rw [← e, (figure_6_1 (cut p) s).1] <;> rfl
    · let s : I := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
      have e : late s = t := Subtype.ext (by change (2*t.val-1+1)/2 = _; ring)
      rw [← e, (figure_6_1 (cut p) s).2] <;> rfl
abbrev SplicingHomeomorphism := @remark_6_1_2

def p111_l04 : (Paths X × Paths X) ≃ₜ C(I ⊕ I,X) where
  toFun z := ⟨Sum.elim z.1 z.2,continuous_sumElim.mpr ⟨z.1.continuous,z.2.continuous⟩⟩
  invFun p := (p.comp ⟨Sum.inl,continuous_inl⟩,p.comp ⟨Sum.inr,continuous_inr⟩)
  left_inv _ := rfl
  right_inv p := by ext t; cases t <;> rfl
  continuous_toFun := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    exact ⟨continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd),
      continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)⟩
  continuous_invFun := (ContinuousMap.continuous_precomp _).prodMk
    (ContinuousMap.continuous_precomp _)
abbrev TwoIntervalMappingSpace := @p111_l04

theorem p111_l09 : IsEmbedding (fun p : Paths X =>
    p111_l04 (X := X) ((cut p).val)) :=
  p111_l04.isEmbedding.comp (IsEmbedding.subtypeVal.comp remark_6_1_2.symm.isEmbedding)
abbrev RestrictionToDisjointHalves := @p111_l09

abbrev definition_6_1_3 (x y : X) := Path x y
abbrev FixedEndpoints := @definition_6_1_3

def p111_l23 (x y : X) : Path x y ≃ₜ {p : Paths X // p109_l20 p = (x,y)} where
  toFun p := ⟨p.toContinuousMap,Prod.ext p.source p.target⟩
  invFun p := ⟨p.val,congrArg Prod.fst p.property,congrArg Prod.snd p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val
abbrev EndpointFiber := @p111_l23

def p111_l25 : (Σ z : X × X, Path z.1 z.2) ≃ Paths X :=
  (Equiv.sigmaCongrRight fun z : X × X => (p111_l23 z.1 z.2).toEquiv).trans
    (Equiv.sigmaFiberEquiv p109_l20)
abbrev PathsPartition := @p111_l25

theorem p111_l26 : ¬ Continuous (p111_l25 (X := ℝ)).symm := by
  classical
  let f : (Σ z : ℝ × ℝ, Path z.1 z.2) → Bool := fun z => decide (z.1.1 = 0)
  have hf : Continuous f := by
    apply continuous_sigma
    intro z
    change Continuous (fun _ : Path z.1 z.2 => decide (z.1.1 = 0))
    exact continuous_const
  intro h
  have he := Chapter03.p051_l09 _ (hf.comp (h.comp p110_l09.continuous)) (0 : ℝ) 1
  change decide ((0 : ℝ) = 0) = decide ((1 : ℝ) = 0) at he
  simp at he
abbrev PathPartitionNeedNotBeTopological := p111_l26

abbrev definition_6_1_4 (x : X) := Path x x
abbrev BasedLoops := @definition_6_1_4
abbrev p112_l10 (x : X) := {p : Paths X // p 0 = x}
abbrev StartingAt := @p112_l10

def p112_l14 (x : X) : BasedLoops x ≃ₜ {p : p112_l10 x // p.val 1 = x} where
  toFun p := ⟨⟨p.toContinuousMap,p.source⟩,p.target⟩
  invFun p := ⟨p.val.val,p.val.property,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_induced_dom.subtype_mk _).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr (continuous_subtype_val.comp continuous_subtype_val)
abbrev BasedEndpointFiber := @p112_l14

end Laures.ABasicCourseInTopology.Chapter06
