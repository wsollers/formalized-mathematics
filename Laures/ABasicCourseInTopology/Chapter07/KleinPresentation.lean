import Laures.ABasicCourseInTopology.Chapter07.KleinSquare
import Laures.ABasicCourseInTopology.Chapter08.KleinMotions
import Mathlib.Algebra.Group.Semiconj.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter08 Chapter08.KleinMotions

namespace KleinLetters
def a : KleinGroup := PresentedGroup.of false
def b : KleinGroup := PresentedGroup.of true

lemma move (n : ℤ) : a * b^n = b^(-n) * a := by
  have h : a*b*a⁻¹*b = 1 := by
    have rel := PresentedGroup.one_of_mem (Set.mem_singleton kleinWord)
    rw [kleinWord,map_mul,map_mul,map_mul,map_inv] at rel
    exact rel
  have relation : SemiconjBy a b b⁻¹ :=
    mul_inv_eq_iff_eq_mul.mp (mul_eq_one_iff_eq_inv.mp h)
  rw [zpow_neg,← inv_zpow]
  exact (relation.zpow_right n).eq

lemma exchange (m n : ℤ) : ∃ k : ℤ, a^m * b^n = b^k * a^m := by
  induction m using Int.induction_on generalizing n with
  | zero => exact ⟨n,by simp⟩
  | succ i ih =>
    obtain ⟨k,h⟩ := ih (-n)
    exact ⟨k,by rw [zpow_add_one,mul_assoc,move,← mul_assoc,h,mul_assoc]⟩
  | pred i ih =>
    have backwards : a⁻¹ * b^n = b^(-n) * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,move,neg_neg,mul_inv_cancel_right]
    obtain ⟨k,h⟩ := ih (-n)
    exact ⟨k,by rw [zpow_sub_one,mul_assoc,backwards,← mul_assoc,h,mul_assoc]⟩

-- Collect translations on the left. Existence uses only the relation;
-- uniqueness will follow by reading the image of the origin upstairs.
lemma normal (g : KleinGroup) : ∃ n m : ℤ, g = b^n * a^m := by
  let words : Subgroup KleinGroup := {
    carrier := {x | ∃ n m : ℤ, x = b^n * a^m}
    one_mem' := ⟨0,0,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨n,m,rfl⟩ ⟨r,s,rfl⟩
      obtain ⟨k,h⟩ := exchange m r
      refine ⟨n+k,m+s,?_⟩
      rw [mul_assoc,← mul_assoc (a^m),h,zpow_add,zpow_add]
      simp only [mul_assoc]
    inv_mem' := by
      rintro _ ⟨n,m,rfl⟩
      obtain ⟨k,h⟩ := exchange (-m) (-n)
      exact ⟨k,-m,by rw [mul_inv_rev,← zpow_neg,← zpow_neg,h]⟩ }
  refine PresentedGroup.generated_by {kleinWord} words ?_ g
  rintro (_|_)
  · exact ⟨0,1,by simp [a]⟩
  · exact ⟨1,0,by simp [b]⟩

def realize : KleinGroup →* Deck planeProjection :=
  PresentedGroup.toGroup (f := fun i => if i then up else across) (by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    have relation : across * up * across⁻¹ * up = 1 := by
      rw [slide,mul_inv_cancel_right,inv_mul_cancel]
    simpa [kleinWord] using relation)

lemma realizeWord (n m : ℤ) : realize (b ^ n * a ^ m) = up ^ n * across ^ m := by
  simp [realize,b,a]

def presentation : KleinGroup ≃* Deck planeProjection := by
  apply MulEquiv.ofBijective realize
  constructor
  · apply (injective_iff_map_eq_one realize).mpr
    intro g h
    obtain ⟨n,m,rfl⟩ := normal g
    rw [realizeWord] at h
    have coord := readWord n m
    rw [h] at coord
    change ((0 : ℝ),(0 : ℝ)) = ((m : ℝ)/2,(n : ℝ)) at coord
    have hm : (m : ℝ)/2 = 0 := congrArg Prod.fst coord.symm
    have hn : (n : ℝ) = 0 := congrArg Prod.snd coord.symm
    have zero : (m : ℝ) = 0 := by linarith
    norm_cast at zero hn
    simp [zero,hn]
  · intro g
    obtain ⟨n,m,rfl⟩ := KleinMotions.generate g
    exact ⟨_,realizeWord n m⟩

end KleinLetters

-- Supplied proof of Exercise 124 (p. 153) using the later plane cover.
def exercise_7_3_124_group (x : KleinBottle) : FundamentalGroup KleinBottle x ≃* KleinGroup := by
  let e := KleinSquare.model.choose
  exact ((corollary_7_1_17 e.toHomotopyEquiv x).trans (KleinMotions.loops (e x))).trans
    KleinLetters.presentation.symm
abbrev KleinSquarePresentation := exercise_7_3_124_group

end Laures.ABasicCourseInTopology.Chapter07
