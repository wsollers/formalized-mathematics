import Wilansky.TopologyForAnalysis.Chapter06.Gluing

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Function

private theorem wrapEnds {s t : Icc (0:ℝ) 1} (last : s.val = 1) (first : t.val = 0) :
    wrap s = wrap t := by
  unfold wrap
  rw [last,first,AddCircle.coe_period,AddCircle.coe_zero]

private theorem wrapFiber (s t : Icc (0:ℝ) 1) (equal : wrap s = wrap t) :
    s = t ∨ s.val = 1 ∧ t.val = 0 ∨ t.val = 1 ∧ s.val = 0 := by
  have unique {x y : Icc (0:ℝ) 1} (left : x.val < 1) (right : y.val < 1)
      (same : wrap x = wrap y) : x = y := by
    have matched : (⟨x.val,x.property.1,left⟩ : Ico (0:ℝ) 1) = ⟨y.val,y.property.1,right⟩ :=
      wrapHalfBijective.1 same
    exact Subtype.ext (congrArg (Subtype.val : Ico (0:ℝ) 1 → ℝ) matched)
  let zero : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  rcases s.property.2.eq_or_lt with last | before
  · rcases t.property.2.eq_or_lt with other | earlier
    · exact Or.inl (Subtype.ext (last.trans other.symm))
    have same : t = zero := unique earlier zero_lt_one (equal.symm.trans (wrapEnds last rfl))
    exact Or.inr (Or.inl ⟨last,congrArg Subtype.val same⟩)
  rcases t.property.2.eq_or_lt with last | earlier
  · have same : s = zero := unique before zero_lt_one (equal.trans (wrapEnds last rfl))
    exact Or.inr (Or.inr ⟨last,congrArg Subtype.val same⟩)
  exact Or.inl (unique before earlier equal)

private theorem circleCoordinate (r : ℝ) (positive : 0 < r) :
    ∃ f : Icc (-r) r → Circle, Continuous f ∧ Surjective f ∧
      (∀ x y, x.val = r → y.val = -r → f x = f y) ∧
      ∀ x y, f x = f y → x = y ∨ x.val = r ∧ y.val = -r ∨ y.val = r ∧ x.val = -r := by
  have length : 0 < 2*r := by positivity
  let scale (x : Icc (-r) r) : Icc (0:ℝ) 1 :=
    ⟨(x.val+r)/(2*r),div_nonneg (by linarith [x.property.1]) length.le,
      (div_le_iff₀ length).mpr (by linarith [x.property.2])⟩
  have first (x : Icc (-r) r) : (scale x).val = 0 ↔ x.val = -r := by
    change (x.val+r)/(2*r) = 0 ↔ _
    rw [div_eq_iff length.ne']; constructor <;> intro h <;> linarith
  have last (x : Icc (-r) r) : (scale x).val = 1 ↔ x.val = r := by
    change (x.val+r)/(2*r) = 1 ↔ _
    rw [div_eq_iff length.ne']; constructor <;> intro h <;> linarith
  refine ⟨wrap ∘ scale,wrapContinuous.comp
    ((continuous_subtype_val.add continuous_const).div_const _ |>.subtype_mk _),?_,
    fun x y right left => wrapEnds ((last x).mpr right) ((first y).mpr left),?_⟩
  · apply wrapOnto.comp
    intro t
    refine ⟨⟨2*r*t.val-r,by nlinarith [t.property.1],by nlinarith [t.property.2]⟩,Subtype.ext ?_⟩
    change (2*r*t.val-r+r)/(2*r) = t.val
    rw [div_eq_iff length.ne']; ring
  intro x y same
  rcases wrapFiber (scale x) (scale y) same with equal | ⟨right,left⟩ | ⟨right,left⟩
  · have value : (x.val+r)/(2*r) = (y.val+r)/(2*r) := congrArg Subtype.val equal
    exact Or.inl (Subtype.ext (add_right_cancel ((div_left_inj' length.ne').mp value)))
  · exact Or.inr (Or.inl ⟨(last x).mp right,(first y).mp left⟩)
  exact Or.inr (Or.inr ⟨(last y).mp right,(first x).mp left⟩)

private theorem identifyHorizontal {R : Strip → Strip → Prop}
    (allows : ∀ a b, seam false a b → R a b)
    (x x' : Icc (-3:ℝ) 3) (y : Icc (-1:ℝ) 1)
    (same : x = x' ∨ x.val = 3 ∧ x'.val = -3 ∨ x'.val = 3 ∧ x.val = -3) :
    Quot.mk R (x,y) = Quot.mk R (x',y) := by
  rcases same with rfl | pair | pair
  · rfl
  · exact Quot.sound (allows (x,y) (x',y) ⟨pair.1,pair.2,rfl⟩)
  exact (Quot.sound (allows (x',y) (x,y) ⟨pair.1,pair.2,rfl⟩)).symm

theorem p126_l10 : ∃ f : Cylinder → (ℝ × ℝ) × ℝ, IsEmbedding f := by
  obtain ⟨turn,regular,_,ends,fibers⟩ := circleCoordinate 3 (by norm_num)
  let position (p : Strip) := (((turn p.1 : ℂ).re,(turn p.1 : ℂ).im),p.2.val)
  have respects (a b : Strip) (related : seam false a b) : position a = position b := by
    have same : b.2.val = a.2.val := related.2.2
    simp only [position,ends _ _ related.1 related.2.1,same]
  have varies : Continuous (fun p : Strip => (turn p.1 : ℂ)) :=
    continuous_subtype_val.comp (regular.comp continuous_fst)
  have cont : Continuous position :=
    ((Complex.continuous_re.comp varies).prodMk (Complex.continuous_im.comp varies)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  refine ⟨Quot.lift position respects,((continuous_quot_lift respects cont).isClosedEmbedding ?_).isEmbedding⟩
  intro a b
  induction a using Quot.ind with | mk a =>
  induction b using Quot.ind with | mk b =>
  intro same
  change position a = position b at same
  have turned : turn a.1 = turn b.1 := Subtype.ext (Complex.ext
    (congrArg (fun p => p.1.1) same) (congrArg (fun p => p.1.2) same))
  have height : a.2 = b.2 := Subtype.ext (congrArg Prod.snd same)
  exact (identifyHorizontal (R := seam false) (fun _ _ rel => rel) a.1 b.1 a.2 (fibers _ _ turned)).trans
    (congrArg (fun y => Quot.mk (seam false) (b.1,y)) height)
abbrev CylinderEmbedsInThreeSpace := p126_l10

theorem problem_6_5_104 : Nonempty (TorusRectangle ≃ₜ Circle × Circle) := by
  obtain ⟨turn,regular,onto,ends,fibers⟩ := circleCoordinate 3 (by norm_num)
  obtain ⟨rise,vertical,covers,tips,levels⟩ := circleCoordinate 1 zero_lt_one
  let R (a b : Strip) := seam false a b ∨ rim false a b
  let coordinates (p : Strip) := (turn p.1,rise p.2)
  have respects (a b : Strip) (related : R a b) : coordinates a = coordinates b := by
    rcases related with side | edge
    · exact Prod.ext (ends _ _ side.1 side.2.1) (congrArg rise (Subtype.ext side.2.2).symm)
    exact Prod.ext (congrArg turn (Subtype.ext edge.2.2).symm) (tips _ _ edge.1 edge.2.1)
  let f : TorusRectangle → Circle × Circle := Quot.lift coordinates respects
  have continuous : Continuous f := continuous_quot_lift respects
    ((regular.comp continuous_fst).prodMk (vertical.comp continuous_snd))
  have hits : Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := covers v
    exact ⟨Quot.mk R (x,y),rfl⟩
  have injective : Injective f := by
    intro a b
    induction a using Quot.ind with | mk a =>
    induction b using Quot.ind with | mk b =>
    intro same
    change coordinates a = coordinates b at same
    refine (identifyHorizontal (R := R) (fun _ _ rel => Or.inl rel) a.1 b.1 a.2
      (fibers _ _ (congrArg Prod.fst same))).trans ?_
    rcases levels _ _ (congrArg Prod.snd same) with equal | pair | pair
    · exact congrArg (fun y => Quot.mk R (b.1,y)) equal
    · exact Quot.sound (show R (b.1,a.2) b from Or.inr ⟨pair.1,pair.2,rfl⟩)
    exact (Quot.sound (show R b (b.1,a.2) from Or.inr ⟨pair.1,pair.2,rfl⟩)).symm
  exact ⟨(problem_6_5_5 (theorem_6_5_3 continuous hits) injective).homeomorph f⟩
abbrev RectangleTorusIsCircleProduct := problem_6_5_104

end Wilansky.TopologyForAnalysis.Chapter06
