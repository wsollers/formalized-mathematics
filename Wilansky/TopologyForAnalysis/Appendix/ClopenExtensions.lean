import Wilansky.TopologyForAnalysis.Appendix.Products
import Wilansky.TopologyForAnalysis.Chapter04.IrrationalRetract
import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter02 Chapter04 Chapter05 Chapter08
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem extendClopen {e : X → Y}
    (extend : ∀ g : C(X,Fin 2), ∃ G : C(Y,Fin 2), G ∘ e = g)
    {V : Set X} (both : IsClopen V) :
    ∃ W : Set Y, IsClopen W ∧ ∀ x, e x ∈ W ↔ x ∈ V := by
  let code : C(X,Fin 2) := ⟨V.indicator (fun _ => 1),both.continuous_indicator continuous_const⟩
  obtain ⟨G,agrees⟩ := extend code
  refine ⟨G ⁻¹' {1},⟨isClosed_singleton.preimage G.continuous,
    (isOpen_discrete _).preimage G.continuous⟩,fun x => ?_⟩
  change G (e x) = 1 ↔ x ∈ V
  rw [show G (e x) = code x from congrFun agrees x]
  by_cases hit : x ∈ V <;> simp [code,hit]

private theorem boundClopen {e : X → Y} (dense : DenseRange e) {W F : Set Y}
    (both : IsClopen W) (closed : IsClosed F) (bound : ∀ x, e x ∈ W → e x ∈ F) :
    W ⊆ F := by
  intro y hit
  have alternative : y ∉ W ∨ y ∈ F := dense.induction_on y (both.2.isClosed_compl.union closed)
    (fun x => or_iff_not_imp_left.mpr fun inside => bound x (not_not.mp inside))
  exact alternative.resolve_left (not_not.mpr hit)

def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, CompletelySeparated A B → ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ B ⊆ Vᶜ

theorem p384_l41 [T35Space X] (strong : StronglyZeroDimensional X) :
    TotallyDisconnectedSpace (Beta X) := by
  apply problem_5_2_111_a
  apply clopenLocalTest.mpr
  intro z U member opened
  obtain ⟨f,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (Beta X)))
    z Uᶜ opened.isClosed_compl (not_not.mpr member)
  let A := {x : X | f (eta x) ≤ 1/3}
  let B := {x : X | 2/3 ≤ f (eta x)}
  have separated : CompletelySeparated A B := problem_4_3_102
    (by norm_num : (1:ℝ)/3 < 2/3) ⟨f ∘ eta,f.continuous.comp etaContinuous⟩
    (fun _ hit => hit) (fun _ hit => hit)
  obtain ⟨V,both,left,right⟩ := strong A B separated
  obtain ⟨W,clopen,trace⟩ := extendClopen (e := eta) (fun g => lemma_8_3_2 g) both
  have lower : Wᶜ ⊆ f ⁻¹' Ici (1/3) := boundClopen etaDense clopen.compl
    (isClosed_Ici.preimage f.continuous) fun x outside => by
      change 1/3 ≤ f (eta x)
      exact le_of_not_gt fun small => outside ((trace x).mpr (left small.le))
  have upper : W ⊆ f ⁻¹' Iic (2/3) := boundClopen etaDense clopen
    (isClosed_Iic.preimage f.continuous) fun x hit => by
      change f (eta x) ≤ 2/3
      exact le_of_not_gt fun large => right large.le ((trace x).mp hit)
  refine ⟨W,clopen,?_,fun y hit => ?_⟩
  · by_contra outside
    have bad : (1:ℝ)/3 ≤ 0 := (show 1/3 ≤ f z from lower outside).trans_eq (zero rfl)
    norm_num at bad
  · by_contra outside
    have bad : (1:ℝ) ≤ 2/3 := (show f y = 1 from one outside).symm.trans_le (upper hit)
    norm_num at bad
abbrev StrongZeroDimensionGivesTotallyDisconnectedBeta := @p384_l41

theorem p384_l44 [SeparableSpace X] [MetrizableSpace X] (basis : ZeroDimensional X) :
    TotallyDisconnectedSpace (Beta X) := by
  haveI := (Chapter10.p207_l11.mpr (show SeparableSpace X ∧ MetrizableSpace X from
    ⟨inferInstance,inferInstance⟩)).1
  letI := metrizableSpaceMetric X
  apply p384_l41
  rintro A B ⟨f,zero,one,_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a,inside⟩
  · exact ⟨∅,isClopen_empty,Subset.rfl,by simp⟩
  -- On the two endpoint fibers the zero fiber is already clopen.
  let S := f ⁻¹' ({0,1} : Set ℝ)
  have closed : IsClosed S := ((finite_singleton (1:ℝ)).insert 0).isClosed.preimage f.continuous
  have left (x : X) (hit : x ∈ A) : x ∈ S := Or.inl (zero hit)
  have right (x : X) (hit : x ∈ B) : x ∈ S := Or.inr (one hit)
  obtain ⟨r,regular,fixes⟩ := clopenSelection basis closed ⟨a,left a inside⟩
  let g := f ∘ Subtype.val ∘ r
  have cont : Continuous g := f.continuous.comp (continuous_subtype_val.comp regular)
  have patch : IsClopen (g ⁻¹' {0}) := by
    refine ⟨isClosed_singleton.preimage cont,?_⟩
    have equal : g ⁻¹' {0} = g ⁻¹' {1}ᶜ := by
      ext x
      change g x = 0 ↔ g x ≠ 1
      exact ⟨fun h eq => zero_ne_one (h.symm.trans eq),fun h => Or.resolve_right
        (show g x = 0 ∨ g x = 1 from (r x).property) h⟩
    rw [equal]
    exact isOpen_compl_singleton.preimage cont
  have agrees (x : X) (hit : x ∈ S) : g x = f x :=
    congrArg (fun z : S => f z.val) (fixes ⟨x,hit⟩)
  exact ⟨_,patch,fun x hit => (agrees x (left x hit)).trans (zero hit),
    fun x hit eq => zero_ne_one ((show g x = 0 from eq).symm.trans
      ((agrees x (right x hit)).trans (one hit)))⟩
abbrev SeparableMetrizableClopenBasisGivesTotallyDisconnectedBeta := @p384_l44

def realUnitDisc (X : Type*) [TopologicalSpace X] [CompactSpace X] :=
  {f : C(X,ℝ) | ‖f‖ ≤ 1}

private theorem extremeSign [CompactSpace X] {f : C(X,ℝ)}
    (extreme : f ∈ (realUnitDisc X).extremePoints ℝ) (x : X) : |f x| = 1 := by
  -- The continuous slack can be added and subtracted without leaving the disc.
  let g : C(X,ℝ) := ⟨fun y => 1 - |f y|,continuous_const.sub f.continuous.abs⟩
  have bound (y : X) : |f y| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm y).trans extreme.1
  have plus : f + g ∈ realUnitDisc X := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro y
    rw [Real.norm_eq_abs]
    change |f y + (1 - |f y|)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [bound y,le_abs_self (f y),neg_le_abs (f y)]
  have minus : f - g ∈ realUnitDisc X := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro y
    rw [Real.norm_eq_abs]
    change |f y - (1 - |f y|)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [bound y,le_abs_self (f y),neg_le_abs (f y)]
  have middle : f ∈ openSegment ℝ (f + g) (f - g) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext y
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
    ring
  have equal := congrArg (fun h : C(X,ℝ) => h x) (extreme.2 plus minus middle)
  change f x + (1 - |f x|) = f x at equal
  linarith

theorem p384_l61 {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (spans : realUnitDisc X = convexHull ℝ ((realUnitDisc X).extremePoints ℝ) ∨
      realUnitDisc X = closure (convexHull ℝ ((realUnitDisc X).extremePoints ℝ))) :
    TotallyDisconnectedSpace X := by
  constructor
  intro S _ connected x hx y hy
  by_contra different
  let equal := {f : C(X,ℝ) | f x = f y}
  have contains : (realUnitDisc X).extremePoints ℝ ⊆ equal := by
    intro f extreme
    have signs : f '' S ⊆ ({1,-1} : Set ℝ) := by
      rintro _ ⟨z,_,rfl⟩
      exact (abs_eq (zero_le_one' ℝ)).mp (extremeSign extreme z)
    exact ((countable_singleton (-1 : ℝ)).insert 1).isTotallyDisconnected _ signs
      (connected.image _ f.continuous.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have stable : Convex ℝ equal := by
    intro f hf g hg a b _ _ _
    change f x = f y at hf
    change g x = g y at hg
    change (a • f + b • g) x = (a • f + b • g) y
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,hf,hg]
  have all : realUnitDisc X ⊆ equal := by
    have hull := convexHull_min contains stable
    rcases spans with exactHull | closedHull
    · exact exactHull.le.trans hull
    have closed : IsClosed equal := isClosed_eq (continuous_eval_const x) (continuous_eval_const y)
    exact closedHull.le.trans (closure_minimal hull closed)
  obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11 isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr different)
  have member : f ∈ realUnitDisc X := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds z).1]
    exact (bounds z).2
  exact zero_ne_one ((show f x = 0 from zero rfl).symm.trans
    ((show f x = f y from all member).trans (show f y = 1 from one rfl)))
abbrev ExtremePointGenerationForcesTotalDisconnection := @p384_l61

theorem p385_l59 [T35Space X]
    (basis : ∀ t : Beta X, ZeroDimensional ↥(insert t (range eta))) :
    ZeroDimensional (Beta X) := by
  apply clopenLocalTest.mpr
  intro t U member opened
  let D := insert t (range (eta (X := X)))
  have inside : range eta ⊆ D := subset_insert _ _
  have dense : DenseRange (Subtype.val : D → Beta X) :=
    (p172_l05 (Dense.mono inside etaDense)).2.2
  obtain ⟨F,near,closed,small⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds member)
  let point : D := ⟨t,mem_insert _ _⟩
  obtain ⟨V,both,hit,bound⟩ := clopenLocalTest.mp (basis t) point
    (Subtype.val ⁻¹' interior F) (mem_interior_iff_mem_nhds.mpr near)
    (isOpen_interior.preimage continuous_subtype_val)
  obtain ⟨W,clopen,trace⟩ := extendClopen (e := (Subtype.val : D → Beta X))
    (theorem_8_5_1 IsEmbedding.subtypeVal dense (intermediateExtension inside) (Fin 2)) both
  exact ⟨W,clopen,(trace point).mpr hit,(boundClopen dense clopen closed
    fun x present => interior_subset (bound ((trace x).mp present))).trans small⟩
abbrev ClopenBasesOnSinglePointEnlargementsGiveClopenBetaBasis := @p385_l59

theorem p385_l61_counterexample :
    Dense {f : C(unitInterval,ℝ) | FiniteDimensional ℝ (Submodule.span ℝ (range f))} ∧
      ¬ ZeroDimensional unitInterval := by
  refine ⟨fun f => subset_closure ?_,fun basis => ?_⟩
  · change FiniteDimensional ℝ (Submodule.span ℝ (range f))
    infer_instance
  · haveI := problem_5_2_111_a basis
    exact (p088_l62 (X := unitInterval)).mpr inferInstance p360_l25
abbrev FiniteDimensionalRealRangeDoesNotForceClopenBasis := p385_l61_counterexample

-- Finite range instead of finite dimensional range, because of Errata Wilansky-111.
theorem p385_l61_corrected [CompactSpace X] [T2Space X]
    (dense : Dense {g : C(X,ℝ) | (range g).Finite}) : ZeroDimensional X := by
  apply clopenLocalTest.mpr
  intro x U member opened
  obtain ⟨f,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace X))
    x Uᶜ opened.isClosed_compl (not_not.mpr member)
  obtain ⟨g,finite,close⟩ := Metric.mem_closure_iff.mp (dense f) (1/3) (by norm_num)
  have estimate (y : X) : |f y - g y| < 1/3 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist y).trans_lt close
  let V := g ⁻¹' Iio (1/2)
  have closed : IsClosed V := by
    have equal : V = g ⁻¹' (range g ∩ Iio (1/2)) := by
      ext y
      exact ⟨fun hit => ⟨mem_range_self y,hit⟩,fun hit => hit.2⟩
    rw [equal]
    have small : (range g ∩ Iio (1/2)).Finite :=
      (show (range g).Finite from finite).subset inter_subset_left
    exact small.isClosed.preimage g.continuous
  refine ⟨V,⟨closed,isOpen_Iio.preimage g.continuous⟩,?_,fun y hit => ?_⟩
  · change g x < 1/2
    linarith [(abs_lt.mp (estimate x)).1,show f x = 0 from zero rfl]
  · by_contra outside
    change g y < 1/2 at hit
    linarith [(abs_lt.mp (estimate y)).2,show f y = 1 from one outside]
abbrev DenseFiniteValuedRealMapsGiveClopenBasis := @p385_l61_corrected

end Wilansky.TopologyForAnalysis.Appendix
