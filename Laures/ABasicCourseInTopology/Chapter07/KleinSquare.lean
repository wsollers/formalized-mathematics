import Laures.ABasicCourseInTopology.Chapter07.SurfaceWords
import Laures.ABasicCourseInTopology.Chapter07.TwoArcs
import Laures.ABasicCourseInTopology.Chapter08.Doubles

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07.KleinSquare
open Chapter02 Chapter06 Chapter08 Topology Set
open scoped unitInterval

-- Use just half of the first circle. Moving to the other half reverses
-- the vertical coordinate, exactly the second identification in Fig. 7.17.
def rectangle (p : I × I) : Torus := (Wrap (p.1.val/2),turn p.2)

lemma reflected (t : I) : turn (unitInterval.symm t) = (turn t)⁻¹ := by
  change Wrap (1 - t.val) = (Wrap t.val)⁻¹
  rw [wrap_sub,show Wrap 1 = 1 from p041_l30.2,one_div]

lemma respects : ∀ x y, KleinSeam x y → fold (rectangle x) = fold (rectangle y) := by
  intro x y h
  cases h with
  | parallel t => simp only [rectangle,turn_ends]
  | reversed t =>
    symm
    apply (glide.same _ _).mpr
    right
    change (Wrap (1/2),turn (unitInterval.symm t)) = (-Wrap (0/2),(turn t)⁻¹)
    rw [zero_div,wrap_zero,turns_half,reflected]

private lemma parallel (s : I) {t v : I} (h : turn t = turn v) :
    Quot.mk KleinSeam (s,t) = Quot.mk _ (s,v) :=
  respectsTurn (fun z => Quot.mk KleinSeam (s,z)) (Quot.sound (.parallel s)) h

private lemma opposite {s u : I} (h : Wrap (s.val/2) = -Wrap (u.val/2)) :
    s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0 := by
  have shifted : Wrap (s.val/2) = Wrap (u.val/2 + 1/2) := by
    rw [wrap_add,turns_half,mul_neg_one,h]
  obtain ⟨k,hk⟩ := (p125_l36 _ _).mp shifted
  have lo : -1 ≤ (k : ℝ) := by linarith [s.property.1,u.property.2]
  have hi : (k : ℝ) ≤ 0 := by linarith [s.property.2,u.property.1]
  norm_cast at lo hi
  rcases (show k = -1 ∨ k = 0 by omega) with rfl|rfl
  · norm_num at hk
    left
    constructor
    · exact Subtype.ext (show s.val = 0 by linarith [u.property.2,s.property.1])
    · exact Subtype.ext (show u.val = 1 by linarith [u.property.2,s.property.1])
  · norm_num at hk
    right
    constructor
    · exact Subtype.ext (show s.val = 1 by linarith [s.property.2,u.property.1])
    · exact Subtype.ext (show u.val = 0 by linarith [s.property.2,u.property.1])

lemma kernel (x y : I × I) :
    Quot.mk KleinSeam x = Quot.mk _ y ↔ fold (rectangle x) = fold (rectangle y) := by
  constructor
  · exact fun h => congrArg (Quot.lift (fold ∘ rectangle) respects) h
  intro h
  rcases x with ⟨s,t⟩
  rcases y with ⟨u,v⟩
  rcases (glide.same _ _).mp h with e|e
  · have first : Wrap (s.val/2) = Wrap (u.val/2) := congrArg Prod.fst e
    obtain ⟨k,hk⟩ := (p125_l36 _ _).mp first
    have lo : -1 < (k : ℝ) := by linarith [s.property.1,u.property.2]
    have hi : (k : ℝ) < 1 := by linarith [s.property.2,u.property.1]
    norm_cast at lo hi
    rw [show k = 0 by omega,Int.cast_zero] at hk
    have same : s = u := Subtype.ext (show s.val = u.val by linarith)
    subst u
    exact parallel s (congrArg Prod.snd e)
  · have first : Wrap (s.val/2) = -Wrap (u.val/2) := congrArg Prod.fst e
    have second : turn t = (turn v)⁻¹ := congrArg Prod.snd e
    rcases opposite first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine (Quot.sound (KleinSeam.reversed t)).trans (parallel 1 ?_)
      rw [reflected,second,inv_inv]
    · exact (parallel 1 (second.trans (reflected v).symm)).trans
        (Quot.sound (KleinSeam.reversed v)).symm

lemma onto : Function.Surjective (fold ∘ rectangle) := by
  intro b
  obtain ⟨⟨z,w⟩,rfl⟩ := (show IsQuotientMap fold from isQuotientMap_quotient_mk').surjective b
  obtain ⟨s,rfl⟩ := turn_identification.surjective z
  obtain ⟨t,rfl⟩ := turn_identification.surjective w
  rcases le_total s.val (1/2) with low|high
  · let a : I := ⟨2*s.val,by constructor <;> linarith [s.property.1]⟩
    refine ⟨(a,t),?_⟩
    change fold (Wrap (2*s.val/2),turn t) = fold (Wrap s.val,turn t)
    rw [show 2*s.val/2 = s.val by ring]
  · let a : I := ⟨2*s.val-1,by constructor <;> linarith [s.property.2]⟩
    refine ⟨(a,unitInterval.symm t),(glide.same _ _).mpr (.inr ?_)⟩
    change (Wrap ((2*s.val-1)/2),turn (unitInterval.symm t)) = (-Wrap s.val,(turn t)⁻¹)
    rw [show (2*s.val-1)/2 = s.val - 1/2 by ring,wrap_sub,turns_half,reflected]
    simp [div_eq_mul_inv]

-- The saturation of a closed set adds only its reflected translate.
lemma closedFold : IsClosedMap fold := by
  intro S hS
  apply (show IsQuotientMap fold from isQuotientMap_quotient_mk').isCoinducing.isClosed_preimage.mp
  have sat : fold ⁻¹' (fold '' S) = S ∪ glide.f ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      rcases (glide.same _ _).mp e with rfl|rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (hx|hx)
      · exact ⟨x,hx,rfl⟩
      · exact ⟨glide.f x,hx,(glide.same _ _).mpr (.inr rfl)⟩
  rw [sat]
  exact hS.union (hS.preimage glide.continuousFlip)

theorem model : ∃ e : KleinBottle ≃ₜ Klein, ∀ p, e (Quot.mk _ p) = fold (rectangle p) := by
  have first : Continuous (fun p : I × I => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous rectangle :=
    (Wrap.continuous.comp (first.div_const 2)).prodMk
      (turn_identification.continuous.comp continuous_snd)
  have quotient : IsQuotientMap (fold ∘ rectangle) :=
    (closedFold.comp hc.isClosedMap).isQuotientMap (figure_8_3.1.continuous.comp hc) onto
  exact equalFiberHomeomorph isQuotientMap_quot_mk quotient kernel

end Laures.ABasicCourseInTopology.Chapter07.KleinSquare
