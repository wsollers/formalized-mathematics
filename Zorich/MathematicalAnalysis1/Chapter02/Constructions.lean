import Zorich.MathematicalAnalysis1.Chapter02.Notes

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section

namespace Straightedge

abbrev Point := ℝ × ℝ
def lengthSq (p q : Point) := (p.1-q.1)^2 + (p.2-q.2)^2

-- Implicit coordinates avoid a special case for vertical lines.
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ

def through (p q : Point) : Line :=
  ⟨q.2-p.2,p.1-q.1,(q.2-p.2)*p.1 + (p.1-q.1)*p.2⟩

def Line.contains (l : Line) (p : Point) := l.a*p.1 + l.b*p.2 = l.c

-- Mark either intersection when there are two. Radii can be copied
-- from any earlier segment. Coincident curves give no new points.
inductive Marked : Point → Prop
  | origin : Marked (0,0)
  | unit : Marked (1,0)
  | lines {u v w z p : Point} : Marked u → Marked v → Marked w → Marked z →
      (through u v).a * (through w z).b ≠ (through w z).a * (through u v).b →
      (through u v).contains p → (through w z).contains p → Marked p
  | lineCircle {u v o w z p : Point} : Marked u → Marked v → Marked o → Marked w → Marked z →
      u ≠ v → (through u v).contains p → lengthSq p o = lengthSq w z → Marked p
  | circles {o s u v w z p : Point} : Marked o → Marked s → Marked u → Marked v →
      Marked w → Marked z → o ≠ s → lengthSq p o = lengthSq u v →
      lengthSq p s = lengthSq w z → Marked p

private abbrev K := solvableByRad ℚ ℝ
private def Good (p : Point) := p.1 ∈ K ∧ p.2 ∈ K
private def Defined (l : Line) := l.a ∈ K ∧ l.b ∈ K ∧ l.c ∈ K

private theorem join {p q} (h : Good p) (k : Good q) : Defined (through p q) :=
  ⟨K.sub_mem k.2 h.2,K.sub_mem h.1 k.1,K.add_mem
    (K.mul_mem (K.sub_mem k.2 h.2) h.1) (K.mul_mem (K.sub_mem h.1 k.1) h.2)⟩

private theorem segment {p q} (h : Good p) (k : Good q) : lengthSq p q ∈ K :=
  K.add_mem (K.pow_mem (K.sub_mem h.1 k.1) 2) (K.pow_mem (K.sub_mem h.2 k.2) 2)

private theorem solve {x d : ℝ} (hd : d ∈ K) (ne : d ≠ 0) (h : d*x ∈ K) : x ∈ K := by
  simpa [ne] using K.div_mem h hd

private theorem meet {l m : Line} {p : Point} (h : Defined l) (k : Defined m)
    (ne : l.a*m.b ≠ m.a*l.b) (e : l.contains p) (f : m.contains p) : Good p := by
  have D := K.sub_mem (K.mul_mem h.1 k.2.1) (K.mul_mem k.1 h.2.1)
  unfold Line.contains at e f
  constructor
  · apply solve D (sub_ne_zero.mpr ne)
    rw [show (l.a*m.b-m.a*l.b)*p.1 = l.c*m.b-m.c*l.b by rw [← e,← f]; ring]
    exact K.sub_mem (K.mul_mem h.2.2 k.2.1) (K.mul_mem k.2.2 h.2.1)
  apply solve D (sub_ne_zero.mpr ne)
  rw [show (l.a*m.b-m.a*l.b)*p.2 = l.a*m.c-m.a*l.c by rw [← e,← f]; ring]
  exact K.sub_mem (K.mul_mem h.1 k.2.2) (K.mul_mem k.1 h.2.2)

-- Resolve the radius into its normal and tangential components.
-- The line fixes the first and the circle fixes the square of the second.
private theorem chord {l : Line} {p o : Point} (h : Defined l) (k : Good o)
    (ne : l.a ≠ 0 ∨ l.b ≠ 0) (e : l.contains p) (r : lengthSq p o ∈ K) : Good p := by
  let u := p.1-o.1
  let v := p.2-o.2
  have N : l.a*u + l.b*v ∈ K := by
    rw [show l.a*u + l.b*v = l.c-(l.a*o.1+l.b*o.2) by
      unfold Line.contains at e; unfold u v; rw [← e]; ring]
    exact K.sub_mem h.2.2 (K.add_mem (K.mul_mem h.1 k.1) (K.mul_mem h.2.1 k.2))
  have D : l.a^2+l.b^2 ∈ K := K.add_mem (K.pow_mem h.1 2) (K.pow_mem h.2.1 2)
  have d : l.a^2+l.b^2 ≠ 0 := by
    rcases ne with t|t <;> nlinarith [sq_pos_of_ne_zero t,sq_nonneg l.a,sq_nonneg l.b]
  have T : l.b*u - l.a*v ∈ K := by
    apply solvableByRad.rad_mem (by decide : (2:ℕ) ≠ 0)
    rw [show (l.b*u - l.a*v)^2 = (l.a^2+l.b^2)*lengthSq p o - (l.a*u + l.b*v)^2 by
      unfold lengthSq u v; ring]
    exact K.sub_mem (K.mul_mem D r) (K.pow_mem N 2)
  have U : u ∈ K := by
    apply solve D d
    rw [show (l.a^2+l.b^2)*u = l.a*(l.a*u+l.b*v) + l.b*(l.b*u-l.a*v) by ring]
    exact K.add_mem (K.mul_mem h.1 N) (K.mul_mem h.2.1 T)
  have V : v ∈ K := by
    apply solve D d
    rw [show (l.a^2+l.b^2)*v = l.b*(l.a*u+l.b*v) - l.a*(l.b*u-l.a*v) by ring]
    exact K.sub_mem (K.mul_mem h.2.1 N) (K.mul_mem h.1 T)
  exact ⟨by simpa [u] using K.add_mem U k.1,by simpa [v] using K.add_mem V k.2⟩

private theorem coords {p} (h : Marked p) : Good p := by
  induction h with
  | origin => exact ⟨K.zero_mem,K.zero_mem⟩
  | unit => exact ⟨K.one_mem,K.zero_mem⟩
  | lines _ _ _ _ ne e f u v w z => exact meet (join u v) (join w z) ne e f
  | lineCircle _ _ _ _ _ ne e f u v o w z =>
    refine chord (join u v) o ?_ e (f.symm ▸ segment w z)
    simp only [through,ne_eq,sub_eq_zero]
    exact or_iff_not_imp_left.mpr fun a b => ne (Prod.ext b (not_not.mp a).symm)
  | @circles o s u v w z p _ _ _ _ _ _ ne e f O S U V W Z =>
    let l : Line := ⟨s.1-o.1,s.2-o.2,
      (lengthSq u v - lengthSq w z + lengthSq s (0,0) - lengthSq o (0,0))/2⟩
    have zero : Good (0,0) := ⟨K.zero_mem,K.zero_mem⟩
    have L : Defined l :=
      ⟨K.sub_mem S.1 O.1,K.sub_mem S.2 O.2,K.div_mem
        (K.sub_mem (K.add_mem (K.sub_mem (segment U V) (segment W Z)) (segment S zero))
          (segment O zero)) (by simp)⟩
    refine chord L O ?_ ?_ (e.symm ▸ segment U V)
    · simp only [l,ne_eq,sub_eq_zero]
      exact or_iff_not_imp_left.mpr fun a b => ne (Prod.ext (not_not.mp a).symm b.symm)
    unfold Line.contains
    simp only [l,← e,← f]
    simp only [lengthSq]
    ring

end Straightedge

open Straightedge

-- 73:34-37 No marked segment rectifies the unit circle or bounds a
-- square of its area, even when both endpoints are freely constructed.
theorem p073_l34 {p q : Point} (h : Marked p) (k : Marked q) :
    Real.sqrt (lengthSq p q) ≠ 2*Real.pi ∧ lengthSq p q ≠ Real.pi := by
  have H := segment (coords h) (coords k)
  have P := (p073_l34_reduction p073_l15).1
  refine ⟨fun e => P ?_,fun e => P (e ▸ H)⟩
  have J : Real.sqrt (lengthSq p q) ∈ K := by
    apply solvableByRad.rad_mem (by decide : (2:ℕ) ≠ 0)
    rwa [Real.sq_sqrt (by unfold lengthSq; positivity)]
  rw [e] at J
  exact solve (by simp) (by norm_num : (2:ℝ) ≠ 0) J
abbrev CircleConstructionImpossible := @p073_l34

end
end Zorich.MathematicalAnalysis1.Chapter02
