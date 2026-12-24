import Zorich.MathematicalAnalysis1.Chapter02.NeutralGeometry

namespace Zorich.MathematicalAnalysis1.Chapter02.Tarski
noncomputable section
open Set

-- Squared distances give exactly ordinary segment congruence.
def flat : Plane := ⟨univ, separation⟩

private theorem flatExtension (a b : Point) (s : ℝ) :
    separation b (beyond a b s) = s^2 * separation a b := by
  simp only [separation, beyond, mix]
  ring

private theorem flatConstruction : SegmentConstruction flat := by
  intro a _ b _ c _ d _
  by_cases same : a = b
  · subst a
    let e : Point := (b.1 + Real.sqrt (separation c d), b.2)
    refine ⟨e, mem_univ _, ⟨0, left_mem_Icc.mpr zero_le_one, (mix_zero _ _).symm⟩, ?_⟩
    change separation b e = separation c d
    have square := Real.sq_sqrt (separation_nonneg c d)
    unfold separation at *
    dsimp [e, separation]
    linarith
  have positive := separation_pos same
  let s := Real.sqrt (separation c d / separation a b)
  refine ⟨beyond a b s, mem_univ _, extendBet a b (Real.sqrt_nonneg _), ?_⟩
  change separation b (beyond a b s) = separation c d
  rw [flatExtension, show s^2 = separation c d / separation a b from
    Real.sq_sqrt (div_nonneg (separation_nonneg c d) positive.le), div_mul_cancel₀ _ positive.ne']

-- On the continuation of AB, squared distance to D is a quadratic
-- determined by the three squared distances AB, AD, BD.
private theorem flatQuadratic (a b d : Point) (s : ℝ) :
    separation (beyond a b s) d =
      (1+s)*separation b d - s*separation a d + s*(1+s)*separation a b := by
  simp only [separation, beyond, mix]
  ring

private theorem flatFive : FiveSegment flat := by
  intro a _ b _ c _ d _ a' _ b' _ c' _ d' _ ab bc ad bd first second different
  simp only [flat] at ab bc ad bd ⊢
  have pos := separation_pos different
  have other : a' ≠ b' := by
    rintro rfl
    rw [ab] at pos
    simp [separation] at pos
  obtain ⟨s, hs, rfl⟩ := continueFrom first different
  obtain ⟨t, ht, rfl⟩ := continueFrom second other
  rw [flatExtension, flatExtension, ← ab] at bc
  have same := mul_right_cancel₀ pos.ne' bc
  have equal : s = t := by nlinarith
  rw [flatQuadratic, flatQuadratic, ab, ad, bd, equal]

private theorem flatUpper : UpperDimension flat := by
  intro a _ b _ c _ p _ q _ ha hb hc different
  let u := 2*(q.1-p.1)
  let v := 2*(q.2-p.2)
  let w := p.1^2+p.2^2-q.1^2-q.2^2
  have equation (x : Point) : u*x.1 + v*x.2 + w = separation x p - separation x q := by
    simp only [u,v,w,separation]
    ring
  simp only [flat] at ha hb hc
  apply bisector u v w
  · refine ⟨p, ?_⟩
    rw [equation, show separation p p = 0 by simp [separation]]
    linarith [separation_pos different]
  · rw [equation, ha, sub_self]
  · rw [equation, hb, sub_self]
  · rw [equation, hc, sub_self]

theorem flatNeutral : Neutral flat where
  symmetry := by
    intro a _ b _
    simp only [flat, separation]
    ring
  transfer := fun _ _ _ _ _ _ _ _ _ _ _ _ first second => first.symm.trans second
  identity := by
    intro a _ b _ c _ same
    by_contra different
    have positive := separation_pos different
    change separation a b = separation c c at same
    rw [same] at positive
    simp [separation] at positive
  construction := flatConstruction
  five := flatFive
  betweenIdentity := fun _ _ _ _ => betweenIdentity
  pasch := innerPasch (fun _ _ _ _ _ _ => mem_univ _)
  lower := ⟨_, mem_univ _, _, mem_univ _, _, mem_univ _, noncollinear⟩
  upper := flatUpper
  cuts := cuts (fun _ _ _ _ _ _ => mem_univ _)

-- Dilate the segment BC from A by the factor that takes D to T.
theorem flatParallel : ParallelPostulate flat := by
  intro a _ b _ c _ d _ t _ along across different
  obtain ⟨s, pos, rfl⟩ := continueFrom along different
  obtain ⟨u, bounds, rfl⟩ := across
  refine ⟨beyond a b s, mem_univ _, beyond a c s, mem_univ _,
    extendBet a b pos, extendBet a c pos, u, bounds, ?_⟩
  ext <;> simp only [beyond, mix] <;> ring

end
end Zorich.MathematicalAnalysis1.Chapter02.Tarski
