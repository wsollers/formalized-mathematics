import Kinsey.TopologyOfSurfaces.Chapter04.Sums

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Topology Function Set
noncomputable section

/-- A parametrization from the free edge towards the core. At distance
one the direction vector vanishes, leaving only its unoriented line. -/
def foldBand (p : Cylinder) : Circle × ℂ :=
  (p.1^2,((1-p.2.val : ℝ) : ℂ) * p.1)

lemma fold_cont : Continuous foldBand := by unfold foldBand; fun_prop

lemma fold_fiber (p q : Cylinder) :
    foldBand p = foldBand q ↔ p.2 = q.2 ∧
      (p.1 = q.1 ∨ (p.2 = 1 ∧ p.1 = -q.1)) := by
  have norm (r : Cylinder) : ‖(foldBand r).2‖ = 1-r.2.val := by
    simp only [foldBand,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr r.2.property.2)]
  constructor
  · intro h
    have hn := norm p
    rw [h,norm] at hn
    have ht : p.2 = q.2 := Subtype.ext (by linarith)
    refine ⟨ht,?_⟩
    by_cases e : p.2 = 1
    · exact ((double_fiber _ _).mp (congrArg Prod.fst h)).imp_right (fun he => ⟨e,he⟩)
    left
    have hs := congrArg Prod.snd h
    simp only [foldBand,← ht] at hs
    have hne : ((1-p.2.val : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (fun h => e (Subtype.ext h.symm)))
    exact Circle.coe_injective (mul_left_cancel₀ hne hs)
  · rintro ⟨ht,he | ⟨h₁,he⟩⟩
    · exact congrArg foldBand (Prod.ext he ht)
    · simp [foldBand,← ht,h₁,he]

private def root (s : unitInterval) := Circle.exp (Real.pi * s.val)

private lemma root_sq (s : unitInterval) : root s ^ 2 = loopMap s := by
  unfold root loopMap Wrap p057_l14
  rw [pow_two,← Circle.exp_add]
  congr 1
  ring

private lemma root_fold (s : unitInterval) (p : Cylinder) (h : root s ^ 2 = p.1 ^ 2) :
    foldBand p ∈ range sweep := by
  rcases (double_fiber (root s) p.1).mp h with he | he
  · let y : unitInterval := ⟨1-p.2.val/2,by
      constructor <;> linarith [p.2.property.1,p.2.property.2]⟩
    refine ⟨(s,y),Prod.ext ((root_sq s).symm.trans h) ?_⟩
    change height y * (root s : ℂ) = _
    rw [he]
    simp only [height,y,foldBand]
    push_cast
    ring
  · let y : unitInterval := ⟨p.2.val/2,by
      constructor <;> linarith [p.2.property.1,p.2.property.2]⟩
    refine ⟨(s,y),Prod.ext ((root_sq s).symm.trans h) ?_⟩
    change height y * (root s : ℂ) = _
    rw [he,Circle.coe_neg]
    simp only [height,y,foldBand]
    push_cast
    ring

lemma band_range : range foldBand = range sweep := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    obtain ⟨s,hs⟩ := loop_surj (p.1^2)
    exact root_fold s p ((root_sq s).trans hs)
  · rintro _ ⟨⟨s,y⟩,rfl⟩
    rcases le_total 1 (2*y.val) with h | h
    · let t : unitInterval := ⟨2-2*y.val,by constructor <;> linarith [y.property.2]⟩
      refine ⟨(root s,t),Prod.ext (root_sq s) ?_⟩
      change ((1-t.val : ℝ) : ℂ) * (root s : ℂ) = height y * (root s : ℂ)
      rw [height,show 1-t.val = 2*y.val-1 by dsimp [t]; ring]
    · let t : unitInterval := ⟨2*y.val,by constructor <;> linarith [y.property.1]⟩
      refine ⟨(-root s,t),Prod.ext
        (((double_fiber _ _).mpr (Or.inr rfl)).trans (root_sq s)) ?_⟩
      change ((1-t.val : ℝ) : ℂ) * ((-root s : Circle) : ℂ) = height y * (root s : ℂ)
      rw [Circle.coe_neg,height]
      dsimp [t]
      push_cast
      ring

def band (p : Cylinder) : MobiusBand :=
  ⟨foldBand p,by rw [← band_range]; exact mem_range_self _⟩

lemma band_cont : Continuous band := fold_cont.subtype_mk _

lemma band_surj : Surjective band := by
  rintro ⟨x,hx⟩
  rw [← band_range] at hx
  obtain ⟨p,rfl⟩ := hx
  exact ⟨p,rfl⟩

lemma band_eq (p q : Cylinder) :
    band p = band q ↔ p.2 = q.2 ∧ (p.1 = q.1 ∨ (p.2 = 1 ∧ p.1 = -q.1)) :=
  Subtype.ext_iff.trans (fold_fiber p q)

def freeEdge (z : Circle) := band (z,0)

theorem p072_l15 :
    IsEmbedding freeEdge ∧ range freeEdge =
      mobiusMap '' {p | p.2 = 0 ∨ p.2 = 1} := by
  have hc : Continuous freeEdge := band_cont.comp (continuous_id.prodMk continuous_const)
  constructor
  · apply (hc.isClosedEmbedding ?_).isEmbedding
    intro z w h
    simpa [band_eq,freeEdge] using h
  ext x
  obtain ⟨⟨s,t⟩,rfl⟩ := mobius_surj x
  have norm : ‖(sweep (s,t)).2‖ = |2*t.val-1| := by
    simp only [sweep,height,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs]
  constructor
  · rintro ⟨z,h⟩
    have he : foldBand (z,0) = sweep (s,t) := congrArg Subtype.val h
    rw [← he] at norm
    simp [foldBand,Circle.norm_coe] at norm
    refine ⟨(s,t),?_,rfl⟩
    change t = 0 ∨ t = 1
    rcases le_total 0 (2*t.val-1) with hpos | hneg
    · rw [abs_of_nonneg hpos] at norm
      exact Or.inr (Subtype.ext (show t.val = 1 by linarith))
    · rw [abs_of_nonpos hneg] at norm
      exact Or.inl (Subtype.ext (show t.val = 0 by linarith))
  · rintro ⟨⟨a,b⟩,hb,h⟩
    change b = 0 ∨ b = 1 at hb
    rw [← h]
    rcases hb with rfl | rfl
    · refine ⟨-root a,Subtype.ext (Prod.ext
        (((double_fiber _ _).mpr (Or.inr rfl)).trans (root_sq a)) ?_)⟩
      change ((1-(0 : unitInterval).val : ℝ) : ℂ) * ((-root a : Circle) : ℂ) =
        height 0 * (root a : ℂ)
      simp [height]
    · refine ⟨root a,Subtype.ext (Prod.ext (root_sq a) ?_)⟩
      change ((1-(0 : unitInterval).val : ℝ) : ℂ) * (root a : ℂ) =
        height 1 * (root a : ℂ)
      norm_num [height]
abbrev MobiusFreeSidesOneCircle := p072_l15

theorem p072_l14 :
    (∃ a b : Circle → Cylinder, IsEmbedding a ∧ IsEmbedding b ∧
      Disjoint (range a) (range b) ∧
      range a ∪ range b = cylinderMap '' {p | p.2 = 0 ∨ p.2 = 1}) := by
  let f (t : unitInterval) (z : Circle) := (z,t)
  have emb (t : unitInterval) : IsEmbedding (f t) :=
    ((show Continuous (f t) from continuous_id.prodMk continuous_const).isClosedEmbedding
      (fun _ _ he => congrArg Prod.fst he)).isEmbedding
  refine ⟨f 0,f 1,emb _,emb _,disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    exact one_ne_zero (α := unitInterval) (congrArg Prod.snd he)
  · ext p
    constructor
    · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩) <;> obtain ⟨s,rfl⟩ := loop_surj x
      · exact ⟨(s,0),Or.inl rfl,rfl⟩
      · exact ⟨(s,1),Or.inr rfl,rfl⟩
    · rintro ⟨⟨s,t⟩,ht,rfl⟩
      change t = 0 ∨ t = 1 at ht
      rcases ht with rfl | rfl
      exacts [Or.inl ⟨loopMap s,rfl⟩,Or.inr ⟨loopMap s,rfl⟩]
abbrev CylinderFreeSidesTwoCircles := p072_l14

end
end Kinsey.TopologyOfSurfaces.Chapter04
