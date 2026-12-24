import Tao.Analysis2.Chapter08.IncreasingSquares

/-! PDF 200. Apply nonnegative Fubini to the two clamps.
Their inner integrals are finite almost everywhere, so the
real representatives can be subtracted on one common domain. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {f : Plane → ℝ} {u : Plane → ℝ≥0∞}

def innerReal (rev : Bool) (u : Plane → ℝ≥0∞) (x : Line) :=
  (innerIntegral rev univ u x).toReal

theorem finiteSections (rev : Bool) (hm : NonnegativeMeasurable univ u)
    (ht : nonnegativeIntegral univ u < ∞) :
    RealIntegrable univ (innerReal rev u) ∧
    realIntegral univ (innerReal rev u) = (nonnegativeIntegral univ u).toReal ∧
    AlmostEvery univ (fun x =>
      RealIntegrable univ (fun y => (u (pointInOrder rev x y)).toReal) ∧
      realIntegral univ (fun y => (u (pointInOrder rev x y)).toReal) = innerReal rev u x) := by
  have hf := p200_l08 rev hm
  have hi : nonnegativeIntegral univ (innerIntegral rev univ u) < ∞ := hf.value.trans_lt ht
  obtain ⟨hh,he⟩ := finiteNonnegativeIntegral hf.outerMap hi
  have hz := lemma_8_2_14 hf.outerMap hi
  have ha : AlmostEvery univ (fun x => innerIntegral rev univ u x < ∞) := by
    have hs : {x ∈ univ | ¬ innerIntegral rev univ u x < ∞} ⊆
        {x ∈ univ | innerIntegral rev univ u x = ∞} :=
      fun _ hx => ⟨hx.1,top_unique (le_of_not_gt hx.2)⟩
    exact le_antisymm ((lemma_7_2_5_vii hs).trans_eq hz) bot_le
  exact ⟨hh,he.trans (congrArg ENNReal.toReal hf.value),
    aeConsequence (aeAnd hf.sections ha) fun _ _ h => finiteNonnegativeIntegral h.1 h.2⟩

theorem p200_l03 (rev : Bool) (hf : RealIntegrable univ f) :
    ∃ F : Line → ℝ, RealIntegrable univ F ∧ realIntegral univ F = realIntegral univ f ∧
    AlmostEvery univ (fun x =>
      RealIntegrable univ (fun y => f (pointInOrder rev x y)) ∧
      F x = realIntegral univ (fun y => f (pointInOrder rev x y))) := by
  obtain ⟨hu,hu'⟩ := clampFacts hf
  obtain ⟨hv,hv'⟩ := clampFacts (integrableNeg hf)
  obtain ⟨hU,hU',ha⟩ := finiteSections rev hu hu'
  obtain ⟨hV,hV',hb⟩ := finiteSections rev hv hv'
  obtain ⟨hF,hF'⟩ := realIntegralSub hU hV
  refine ⟨_,hF,by rw [hF',hU',hV',realIntegralParts],?_⟩
  refine aeConsequence (aeAnd ha hb) fun x _ h => ?_
  obtain ⟨⟨hp,hp'⟩,⟨hn,hn'⟩⟩ := h
  have he : (fun y => (clamp f (pointInOrder rev x y)).toReal) -
      (fun y => (clamp (-f) (pointInOrder rev x y)).toReal) =
      (fun y => f (pointInOrder rev x y)) := by
    funext y
    simp only [Pi.sub_apply,clamp,Pi.neg_apply,ENNReal.toReal_ofReal']
    have h := le_total 0 (f (pointInOrder rev x y))
    rcases h with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  obtain ⟨hi,hi'⟩ := realIntegralSub hp hn
  rw [he] at hi hi'
  rw [hp',hn'] at hi'
  exact ⟨hi,hi'.symm⟩

abbrev SignedFubiniInEitherOrder := @p200_l03

end

end Tao.Analysis2.Chapter08
