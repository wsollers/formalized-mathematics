import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.MinorPairing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RankLocus
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticRadical

/-!
## The rank locus cannot be cut out by two holomorphic functions

By the analytic Nullstellensatz the proposed equations would generate
the ideal of the three minors up to radical. Raise them to powers so
that they are combinations of the minors. Then powers of the three
minors can be expressed by three rows in the span of just two rows.
Comparing determinants with the diagonal presentation contradicts
the differential obstruction in MinorPairing.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Chapter01
open scoped Topology

namespace MinorObstruction

section Determinant
variable {S : Type} [CommRing S]

structure Row (S : Type) where
  a : S
  b : S
  c : S

def dot (r : Row S) (x y z : S) := r.a*x + r.b*y + r.c*z

def det (r s t : Row S) :=
  r.a * (s.b*t.c - s.c*t.b) + s.a * (t.b*r.c - t.c*r.b) + t.a * (r.b*s.c - r.c*s.b)

lemma expand (r s t : Row S) (x y z : S) :
    x * det r s t = dot r x y z * (s.b*t.c - s.c*t.b) +
      dot s x y z * (t.b*r.c - t.c*r.b) + dot t x y z * (r.b*s.c - r.c*s.b) := by
  unfold det dot
  ring

def cycle (u : Row S) : Row S := ⟨u.b,u.c,u.a⟩

lemma cycleDot (u : Row S) (x y z : S) : dot (cycle u) y z x = dot u x y z := by
  unfold cycle dot
  ring

lemma cycleDet (r s t : Row S) : det (cycle s) (cycle t) (cycle r) = det r s t := by
  unfold det cycle
  ring

/-- Replace a row by another with the same dot product. The first
cofactor term disappears on subtraction. The remaining terms acquire
an extra factor of y or z from the prefactor xyz. -/
lemma replaceRow {r s t u : Row S} {x y z : S} {m : ℕ}
    (eq : dot r x y z = dot u x y z) (b : dot s x y z = y^m) (c : dot t x y z = z^m) :
    ∃ v w : S, x*y*z * (det r s t - det u s t) = y^(m+1)*v + z^(m+1)*w := by
  refine ⟨z * ((t.b*r.c-t.c*r.b) - (t.b*u.c-t.c*u.b)),
    y * ((r.b*s.c-r.c*s.b) - (u.b*s.c-u.c*s.b)),?_⟩
  rw [show x*y*z*(det r s t - det u s t) = y*z*(x*det r s t-x*det u s t) by ring,
    expand,expand,eq,b,c,pow_succ,pow_succ]
  ring

def mix (u v : Row S) (d : S × S) : Row S :=
  ⟨d.1*u.a+d.2*v.a,d.1*u.b+d.2*v.b,d.1*u.c+d.2*v.c⟩

lemma mixDot (u v : Row S) (d : S × S) (x y z : S) :
    dot (mix u v d) x y z = d.1*dot u x y z + d.2*dot v x y z := by
  simp only [mix,dot]
  ring

lemma mixDet (u v : Row S) (d e f : S × S) : det (mix u v d) (mix u v e) (mix u v f) = 0 := by
  simp only [mix,det]
  ring

/-- Replace the three diagonal rows in succession, rotating the
coordinates to apply the same cofactor calculation each time.
The final rows are linear combinations of u and v, so the final
determinant vanishes. -/
lemma obstructionOfTwo (x y z : S) (u v : Row S) (d e f : S × S) (m : ℕ)
    (px : x^(m+1) = d.1*dot u x y z + d.2*dot v x y z)
    (py : y^(m+1) = e.1*dot u x y z + e.2*dot v x y z)
    (pz : z^(m+1) = f.1*dot u x y z + f.2*dot v x y z) :
    ∃ a b c : S, (x*y*z)^(m+1) = x^((m+1)+1)*a + y^((m+1)+1)*b + z^((m+1)+1)*c := by
  let r : Row S := ⟨x^m,0,0⟩
  let s : Row S := ⟨0,y^m,0⟩
  let t : Row S := ⟨0,0,z^m⟩
  let R := mix u v d
  let T := mix u v f
  let B := mix u v e
  have rx : dot r x y z = x^(m+1) := by simp [r,dot,pow_succ]
  have sy : dot s x y z = y^(m+1) := by simp [s,dot,pow_succ]
  have tz : dot t x y z = z^(m+1) := by simp [t,dot,pow_succ]
  have a : dot R x y z = x^(m+1) := (mixDot _ _ _ _ _ _).trans px.symm
  have b : dot B x y z = y^(m+1) := (mixDot _ _ _ _ _ _).trans py.symm
  have c : dot T x y z = z^(m+1) := (mixDot _ _ _ _ _ _).trans pz.symm
  obtain ⟨b₁,c₁,h₁⟩ := replaceRow (rx.trans a.symm) sy tz
  obtain ⟨c₂,a₂,h₂⟩ := replaceRow
    ((cycleDot s x y z).trans (sy.trans (b.symm.trans (cycleDot B x y z).symm)))
    ((cycleDot t x y z).trans tz) ((cycleDot R x y z).trans a)
  have rotate (w : Row S) := (cycleDot (cycle w) y z x).trans (cycleDot w x y z)
  obtain ⟨a₃,b₃,h₃⟩ := replaceRow
    ((rotate t).trans (tz.trans (c.symm.trans (rotate T).symm)))
    ((rotate R).trans a) ((rotate B).trans b)
  have zero : det R B T = 0 := mixDet u v d e f
  have prod : det r s t = (x*y*z)^m := by simp [r,s,t,det,mul_pow,mul_assoc]
  simp only [cycleDet] at h₂ h₃
  rw [prod] at h₁
  rw [zero] at h₃
  refine ⟨a₂+a₃,b₁+b₃,c₁+c₂,?_⟩
  rw [pow_succ (x*y*z)]
  linear_combination h₁ + h₂ + h₃

end Determinant

def minors : Ideal R := Ideal.span {x,y,z}

lemma asRow {f : R} (hf : f ∈ minors) : ∃ u : Row R, f = dot u x y z := by
  obtain ⟨a,b,h,e⟩ := Ideal.mem_span_insert.mp hf
  obtain ⟨c,d,v⟩ := Ideal.mem_span_pair.mp h
  exact ⟨⟨a,c,d⟩,by rw [e,← v]; simp [dot,add_assoc]⟩

/-- The differential obstruction applies even to generators up to radical. -/
lemma notTwo (f g : R) : minors.radical ≠ (Ideal.span {f,g}).radical := by
  intro eq
  have incl : Ideal.span {f,g} ≤ minors.radical := by rw [eq];exact Ideal.le_radical
  obtain ⟨p,a⟩ := Ideal.mem_radical_iff.mp (incl (Ideal.subset_span (show f ∈ ({f,g} : Set R) by simp)))
  obtain ⟨q,b⟩ := Ideal.mem_radical_iff.mp (incl (Ideal.subset_span (show g ∈ ({f,g} : Set R) by simp)))
  obtain ⟨u,hu⟩ := asRow a
  obtain ⟨v,hv⟩ := asRow b
  -- The powers stay inside the ideal of minors and have the same zeros.
  let J : Ideal R := Ideal.span {f^p,g^q}
  have le : minors ≤ J.radical := by
    apply Ideal.le_radical.trans
    rw [eq,Ideal.radical_le_radical_iff,Ideal.span_le]
    rintro _ (rfl|h)
    · exact ⟨p,Ideal.subset_span (by simp)⟩
    · rw [mem_singleton_iff] at h
      exact h.symm ▸ (show g ∈ J.radical from ⟨q,Ideal.subset_span (by simp)⟩)
  obtain ⟨r,i⟩ := Ideal.mem_radical_iff.mp (le (Ideal.subset_span (show x ∈ ({x,y,z} : Set R) by simp)))
  obtain ⟨s,j⟩ := Ideal.mem_radical_iff.mp (le (Ideal.subset_span (show y ∈ ({x,y,z} : Set R) by simp)))
  obtain ⟨t,k⟩ := Ideal.mem_radical_iff.mp (le (Ideal.subset_span (show z ∈ ({x,y,z} : Set R) by simp)))
  -- Take one positive exponent for all three representations.
  let m := r+s+t
  have express (w : R) (l : ℕ) (small : l ≤ m+1) (member : w^l ∈ J) :
      ∃ a : R × R, w^(m+1) = a.1*dot u x y z + a.2*dot v x y z := by
    have h : w^(m+1) ∈ J := by
      rw [← Nat.sub_add_cancel small,pow_add]
      exact J.mul_mem_left _ member
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp h
    exact ⟨(a,b),by rw [← hu,← hv];exact h.symm⟩
  obtain ⟨d,dx⟩ := express x r (by unfold m;omega) i
  obtain ⟨e,ey⟩ := express y s (by unfold m;omega) j
  obtain ⟨h,hz⟩ := express z t (by unfold m;omega) k
  obtain ⟨a,b,c,eq⟩ := obstructionOfTwo x y z u v d e h m dx ey hz
  exact obstruction _ a b c eq

def entry (i : Fin 6) (w : Space 6) := w i - (0 : Space 6) i

-- Cyclic order changes the sign of the middle printed minor.
def triple : Fin 3 → Space 6 → ℂ :=
  ![fun w => minor (fun i => entry i w) 0 1 3 4,
    fun w => minor (fun i => entry i w) 1 2 4 5,
    fun w => minor (fun i => entry i w) 2 0 5 3]

lemma tripleDiff (i) : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ (triple i) w := by
  apply Eventually.of_forall
  intro w
  fin_cases i <;> simp [triple,minor,entry] <;> fun_prop

def presentation : Presentation 0 minors (Fin 3) where
  f := triple
  d := tripleDiff
  span := by
    unfold minors
    congr 1
    ext w
    simp only [mem_range,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false,mem_insert_iff,
      mem_singleton_iff]
    change x = w ∨ y = w ∨ z = w ↔ _
    simp [eq_comm]

lemma presentation_eq : PresentedZeros presentation = rankLocus := by
  ext w
  change (∀ i, triple i w = 0) ↔ _
  simp [rankLocusMinors,triple,Fin.forall_fin_succ,minor,entry,sub_eq_zero]
  simp [eq_comm,and_comm]

end MinorObstruction

open MinorObstruction

/-- Example 6.6.2. Two holomorphic functions cannot cut out
the matrix locus even as a set germ at zero. -/
theorem example_6_6_2_generators :
    ¬ ∃ f g : Space 6 → ℂ, (∀ᶠ w in 𝓝 0, DifferentiableAt ℂ f w) ∧
      (∀ᶠ w in 𝓝 0, DifferentiableAt ℂ g w) ∧
      ∀ᶠ w in 𝓝 0, w ∈ rankLocus ↔ f w = 0 ∧ g w = 0 := by
  rintro ⟨f,g,h,d,agree⟩
  let F : Fin 2 → Space 6 → ℂ := ![f,g]
  have diff (i : Fin 2) : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ (F i) w := by
    fin_cases i
    · exact h
    · exact d
  let J : Ideal R := Ideal.span {germ 0 f h,germ 0 g d}
  have span : Ideal.span (range (fun i => germ 0 (F i) (diff i))) = J := by
    unfold J
    congr 1
    ext w
    simp only [mem_range,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false,mem_insert_iff,
      mem_singleton_iff]
    change germ 0 f h = w ∨ germ 0 g d = w ↔ _
    simp [eq_comm]
  let Q : Presentation 0 J (Fin 2) := ⟨F,diff,span⟩
  have e : rankLocus =ᶠ[𝓝 0] PresentedZeros Q := by
    filter_upwards [agree] with w eq
    apply propext
    change w ∈ rankLocus ↔ ∀ i, F i w = 0
    simp [eq,F,Fin.forall_fin_succ]
  -- Equality of the two set germs would identify their vanishing ideals.
  apply notTwo (germ 0 f h) (germ 0 g d)
  change minors.radical = J.radical
  rw [← p184_l32 presentation,← p184_l32 Q,presentation_eq,p183_l40 e]
abbrev RankLocusNeedsThreeEquations := example_6_6_2_generators

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
