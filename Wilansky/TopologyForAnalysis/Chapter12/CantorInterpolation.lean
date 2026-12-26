import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology TopologicalSpace

namespace CantorInterpolation

-- Include degenerate gaps. The compact parameter space then handles continuity
-- at points approached by infinitely many distinct complementary intervals.
abbrev Data := cantorSet × cantorSet × unitInterval
def gaps : Set Data := {p | p.1.val ≤ p.2.1.val ∧
  ∀ c : cantorSet, c.val ≤ p.1.val ∨ p.2.1.val ≤ c.val}

private theorem compactGaps : IsCompact gaps := by
  haveI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  apply IsClosed.isCompact
  have same : gaps = {p : Data | p.1.val ≤ p.2.1.val} ∩
      ⋂ c : cantorSet, ({p : Data | c.val ≤ p.1.val} ∪ {p : Data | p.2.1.val ≤ c.val}) := by
    ext p
    simp only [gaps,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_union]
  rw [same]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun _ => (isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le (by fun_prop) continuous_const))

def mix (f : cantorSet → ℝ) (p : gaps) : ℝ :=
  (1-p.val.2.2.val) * f p.val.1 + p.val.2.2.val * f p.val.2.1

private theorem betweenEnds (p : gaps) :
    p.val.1.val ≤ mix Subtype.val p ∧ mix Subtype.val p ≤ p.val.2.1.val := by
  unfold mix
  constructor
  · nlinarith [mul_nonneg p.val.2.2.property.1 (sub_nonneg.mpr p.property.1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr p.val.2.2.property.2) (sub_nonneg.mpr p.property.1)]

def point (p : gaps) : unitInterval :=
  ⟨mix Subtype.val p,(cantorSet_subset_unitInterval p.val.1.property).1.trans (betweenEnds p).1,
    (betweenEnds p).2.trans (cantorSet_subset_unitInterval p.val.2.1.property).2⟩

private theorem pointOnto : Function.Surjective point := by
  intro t
  have rightEnd : (1 : ℝ) ∈ cantorSet := by
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact ⟨zero_le_one,le_rfl⟩
    | succ n previous => exact Or.inr ⟨1,previous,by norm_num⟩
  obtain ⟨a,⟨memberA,left⟩,greatest⟩ := (isCompact_cantorSet.inter_right isClosed_Iic).exists_isGreatest
    (show (cantorSet ∩ Iic t.val).Nonempty from ⟨0,zero_mem_cantorSet,t.property.1⟩)
  obtain ⟨b,⟨memberB,right⟩,least⟩ := (isCompact_cantorSet.inter_right isClosed_Ici).exists_isLeast
    (show (cantorSet ∩ Ici t.val).Nonempty from ⟨1,rightEnd,t.property.2⟩)
  change a ≤ t.val at left
  change t.val ≤ b at right
  have weight : ∃ r : unitInterval, (1-r.val)*a + r.val*b = t.val := by
    rcases (left.trans right).eq_or_lt with equal | strict
    · exact ⟨0,by change (1-(0:ℝ))*a+0*b = t.val; linarith⟩
    have pos := sub_pos.mpr strict
    refine ⟨⟨(t.val-a)/(b-a),div_nonneg (sub_nonneg.mpr left) pos.le,
      (div_le_one pos).mpr (by linarith)⟩,?_⟩
    change (1-(t.val-a)/(b-a))*a + (t.val-a)/(b-a)*b = t.val
    field_simp
    ring
  obtain ⟨r,interpolates⟩ := weight
  refine ⟨⟨(⟨a,memberA⟩,⟨b,memberB⟩,r),left.trans right,?_⟩,Subtype.ext interpolates⟩
  intro c
  exact (le_total c.val t.val).imp (fun h => greatest ⟨c.property,h⟩)
    (fun h => least ⟨c.property,h⟩)

private theorem endpoint (f : cantorSet → ℝ) (p : gaps) (c : cantorSet)
    (hit : mix Subtype.val p = c.val) : mix f p = f c := by
  obtain ⟨⟨a,b,r⟩,ordered,empty⟩ := p
  change (1-r.val)*a.val + r.val*b.val = c.val at hit
  change (1-r.val)*f a + r.val*f b = f c
  change a.val ≤ b.val at ordered
  rcases empty c with left | right
  · change c.val ≤ a.val at left
    have equal : a = c := Subtype.ext (by
      nlinarith [mul_nonneg r.property.1 (sub_nonneg.mpr ordered)])
    subst c
    have zero : r.val * (b.val-a.val) = 0 := by linarith
    rcases mul_eq_zero.mp zero with zero | same
    · simp [zero]
    rw [show b = a from Subtype.ext (sub_eq_zero.mp same)]
    ring
  change b.val ≤ c.val at right
  have equal : b = c := Subtype.ext (by
    nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr ordered)])
  subst c
  have zero : (1-r.val) * (b.val-a.val) = 0 := by linarith
  rcases mul_eq_zero.mp zero with zero | same
  · simp [(sub_eq_zero.mp zero).symm]
  rw [show b = a from Subtype.ext (sub_eq_zero.mp same)]
  ring

private theorem consistent (f : cantorSet → ℝ) (p q : gaps)
    (same : point p = point q) : mix f p = mix f q := by
  have equal : mix Subtype.val p = mix Subtype.val q := congrArg Subtype.val same
  by_cases member : mix Subtype.val p ∈ cantorSet
  · exact (endpoint f p ⟨_,member⟩ rfl).trans (endpoint f q ⟨_,member⟩ equal.symm).symm
  have interior (r : gaps) (atPoint : mix Subtype.val r = mix Subtype.val p) :
      r.val.1.val < mix Subtype.val p ∧ mix Subtype.val p < r.val.2.1.val := by
    obtain ⟨left,right⟩ := betweenEnds r
    rw [atPoint] at left right
    exact ⟨left.lt_of_ne (fun h => member (h ▸ r.val.1.property)),
      right.lt_of_ne (fun h => member (h.symm ▸ r.val.2.1.property))⟩
  obtain ⟨first,second⟩ := interior p rfl
  obtain ⟨third,fourth⟩ := interior q equal.symm
  have left : p.val.1 = q.val.1 := Subtype.ext (le_antisymm
    ((q.property.2 p.val.1).resolve_right (not_le.mpr (first.trans fourth)))
    ((p.property.2 q.val.1).resolve_right (not_le.mpr (third.trans second))))
  have right : p.val.2.1 = q.val.2.1 := Subtype.ext (le_antisymm
    ((p.property.2 q.val.2.1).resolve_left (not_le.mpr (first.trans fourth)))
    ((q.property.2 p.val.2.1).resolve_left (not_le.mpr (third.trans second))))
  unfold mix at equal ⊢
  rw [left,right] at equal ⊢
  have weights : p.val.2.2.val = q.val.2.2.val := by
    apply mul_right_cancel₀ (sub_pos.mpr (third.trans fourth)).ne'
    linarith
  rw [weights]

theorem interpolate {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (cover : cantorSet → K) (regular : Continuous cover) (onto : Function.Surjective cover) :
    Nonempty (C(K,ℝ) →ₗᵢ[ℝ] C(unitInterval,ℝ)) := by
  haveI : CompactSpace gaps := isCompact_iff_compactSpace.mp compactGaps
  have continuousPoint : Continuous point := by unfold point mix; fun_prop
  have quotient := continuousPoint.isClosedMap.isQuotientMap continuousPoint pointOnto
  obtain ⟨pick,sectionLaw⟩ := pointOnto.hasRightInverse
  let extend : C(K,ℝ) →ₗ[ℝ] C(unitInterval,ℝ) := {
    toFun f := ⟨fun t => mix (f ∘ cover) (pick t),by
      apply quotient.continuous_iff.mpr
      have same : (fun t => mix (f ∘ cover) (pick t)) ∘ point = mix (f ∘ cover) :=
        funext fun p => consistent _ _ _ (sectionLaw (point p))
      rw [same]
      unfold mix
      fun_prop⟩
    map_add' f g := ContinuousMap.ext fun t => by
      simp only [ContinuousMap.coe_mk,mix,Function.comp_apply,ContinuousMap.add_apply]
      ring
    map_smul' a f := ContinuousMap.ext fun t => by
      simp only [ContinuousMap.coe_mk,mix,Function.comp_apply,ContinuousMap.smul_apply,
        smul_eq_mul,RingHom.id_apply]
      ring }
  refine ⟨⟨extend,fun f => le_antisymm ?_ ?_⟩⟩
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖mix (f ∘ cover) (pick t)‖ ≤ ‖f‖
    rcases pick t with ⟨⟨a,b,r⟩,valid⟩
    change ‖(1-r.val)*f (cover a) + r.val*f (cover b)‖ ≤ ‖f‖
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs r.val,
      abs_of_nonneg (sub_nonneg.mpr r.property.2),abs_of_nonneg r.property.1]
    nlinarith [mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (cover a))
      (sub_nonneg.mpr r.property.2),mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (cover b))
        r.property.1]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro k
  obtain ⟨c,rfl⟩ := onto k
  let t : unitInterval := ⟨c.val,cantorSet_subset_unitInterval c.property⟩
  have matchValue : extend f t = f (cover c) :=
    endpoint (f ∘ cover) (pick t) c (congrArg Subtype.val (sectionLaw t))
  rw [← matchValue]
  exact (extend f).norm_coe_le_norm t

end CantorInterpolation

theorem problem_12_4_117_note (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] : Nonempty (E →ₗᵢ[ℝ] C(unitInterval,ℝ)) := by
  haveI : CompactSpace (DualUnitDisc E) := problem_12_4_116_b.1
  haveI : MetrizableSpace (DualUnitDisc E) := problem_12_4_116_b.2
  haveI : Nonempty (DualUnitDisc E) := ⟨⟨0,by simp [DualUnitDisc,p291_l16,Metric.mem_closedBall]⟩⟩
  letI := metrizableSpaceMetric (DualUnitDisc E)
  obtain ⟨curve,regular,onto⟩ := exists_nat_bool_continuous_surjective_of_compact (DualUnitDisc E)
  obtain ⟨extend⟩ := CantorInterpolation.interpolate (curve ∘ cantorSetHomeomorphNatToBool)
    (regular.comp cantorSetHomeomorphNatToBool.continuous)
    (onto.comp cantorSetHomeomorphNatToBool.surjective)
  exact ⟨extend.comp (corollary_12_4_5 E)⟩
abbrev SeparableNormedSpacesEmbedIsometricallyInIntervalFunctions :=
  @problem_12_4_117_note -- 296:25-26

end Wilansky.TopologyForAnalysis.Chapter12
