import Laures.ABasicCourseInTopology.Chapter02.Cells
import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Function Metric Set Topology

/-- A compact pushout is recognized by a continuous map with the right fibers. -/
theorem pushModel {A X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    [CompactSpace X] [CompactSpace Y] [T2Space T] {f : A → X} {g : A → Y} (p : C(X,T)) (q : C(Y,T))
    (seam : p ∘ f = q ∘ g) (left : ∀ x x', p x = p x' → pushLeft f g x = pushLeft f g x')
    (right : ∀ y y', q y = q y' → pushRight f g y = pushRight f g y')
    (meet : ∀ x y, p x = q y → pushLeft f g x = pushRight f g y)
    (cover : ∀ t, (∃ x, p x = t) ∨ ∃ y, q y = t) :
    ∃ E : Pushout f g ≃ₜ T, (∀ x, E (pushLeft f g x) = p x) ∧ ∀ y, E (pushRight f g y) = q y := by
  let F := pushDesc f g p q seam
  have inj : Injective F := by
    intro a b h
    induction a using Quot.ind with
    | _ a =>
      induction b using Quot.ind with
      | _ b =>
        rcases a with x|y <;> rcases b with x'|y'
        · exact left x x' h
        · exact meet x y' h
        · exact (meet x' y h.symm).symm
        · exact right y y' h
  have sur : Surjective F := fun t => (cover t).elim (fun ⟨x,h⟩ => ⟨pushLeft f g x,h⟩)
    fun ⟨y,h⟩ => ⟨pushRight f g y,h⟩
  exact ⟨F.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,sur⟩),
    fun _ => rfl,fun _ => rfl⟩

namespace TorusSurgery

lemma one {s : Rn 1} : s ∈ sphere (0 : Rn 1) 1 ↔ s 0 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq,Real.sqrt_eq_one]
  simp
lemma one' {s : Rn 1} : s ∈ closedBall (0 : Rn 1) 1 ↔ s 0 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff,← sq_le_one_iff₀ (norm_nonneg _),EuclideanSpace.norm_sq_eq]
  simp
lemma two {w : Rn 2} : w ∈ sphere (0 : Rn 2) 1 ↔ w 0 ^ 2 + w 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq,Real.sqrt_eq_one]
  simp [Fin.sum_univ_two]
lemma two_sq (w : Rn 2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
lemma two_lt {w : Rn 2} : ‖w‖ < 1 ↔ w 0 ^ 2 + w 1 ^ 2 < 1 := by
  rw [← two_sq,sq_lt_one_iff₀ (norm_nonneg _)]
lemma two' {w : Rn 2} : w ∈ closedBall (0 : Rn 2) 1 ↔ w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff,← two_sq,sq_le_one_iff₀ (norm_nonneg _)]
lemma three {p : Rn 3} : p ∈ UnitSphere 2 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  change ‖p‖ = 1 ↔ _
  rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one]
  simp [Fin.sum_univ_three]

def point (p : Rn 3) (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) : ↥(UnitSphere 2) :=
  ⟨p,three.mpr h⟩

def capPoint (s u v : ℝ) : Rn 3 := !₂[3/5*u,3/5*v,s*√(1-9/25*(u^2+v^2))]

/-- The two polar caps at height at least four fifths. -/
def caps (z : ↥(Rim 1) × ↥(Disk 2)) : ↥(UnitSphere 2) :=
  point (capPoint (z.1.val 0) (z.2.val 0) (z.2.val 1)) (by
    have a := one.mp z.1.property
    have b := two'.mp z.2.property
    change (3/5*z.2.val 0)^2+(3/5*z.2.val 1)^2+
      (z.1.val 0*√(1-9/25*(z.2.val 0^2+z.2.val 1^2)))^2 = 1
    rw [mul_pow,mul_pow,mul_pow,a,Real.sq_sqrt (by linarith)]
    ring)

lemma caps_zero (z) : (caps z).val 0 = 3/5*z.2.val 0 := rfl
lemma caps_one (z) : (caps z).val 1 = 3/5*z.2.val 1 := rfl
lemma caps_two (z) : (caps z).val 2 = z.1.val 0*√(1-9/25*(z.2.val 0^2+z.2.val 1^2)) := rfl

lemma caps_continuous : Continuous caps := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun z : ↥(Rim 1) × ↥(Disk 2) => 3/5*z.2.val 0
    fun_prop
  · change Continuous fun z : ↥(Rim 1) × ↥(Disk 2) => 3/5*z.2.val 1
    fun_prop
  · change Continuous fun z : ↥(Rim 1) × ↥(Disk 2) =>
      z.1.val 0*√(1-9/25*(z.2.val 0^2+z.2.val 1^2))
    fun_prop

lemma caps_embedding : IsEmbedding caps := by
  refine (caps_continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  have h0 := congrArg (fun p : ↥(UnitSphere 2) => p.val 0) h
  have h1 := congrArg (fun p : ↥(UnitSphere 2) => p.val 1) h
  have h2 := congrArg (fun p : ↥(UnitSphere 2) => p.val 2) h
  simp only [caps_zero,caps_one,caps_two] at h0 h1 h2
  have e : z.2 = w.2 := Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · change z.2.val 0 = w.2.val 0; linarith
    · change z.2.val 1 = w.2.val 1; linarith)
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) e
  rw [e] at h2
  rw [Subsingleton.elim i 0]
  refine mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr ?_) h2
  have := two'.mp w.2.property
  linarith

/-- The point of a given cap above a given height. -/
lemma caps_onto (s : ↥(Rim 1)) (p : ↥(UnitSphere 2)) (h : 4/5 ≤ s.val 0*p.val 2) :
    ∃ w : ↥(Disk 2), caps (s,w) = p ∧ w.val 0^2+w.val 1^2 = 25/9*(1-p.val 2^2) := by
  have a := one.mp s.property
  have b := three.mp p.property
  have c : 16/25 ≤ p.val 2^2 := by
    have : (4/5:ℝ)^2 ≤ (s.val 0*p.val 2)^2 := by gcongr
    rw [mul_pow,a] at this; linarith
  let w : Rn 2 := !₂[5/3*p.val 0,5/3*p.val 1]
  have v : w 0^2+w 1^2 = 25/9*(1-p.val 2^2) := by
    change (5/3*p.val 0)^2+(5/3*p.val 1)^2 = _
    linear_combination 25/9*b
  refine ⟨⟨w,two'.mpr (by rw [v]; linarith)⟩,Subtype.ext (PiLp.ext fun i => ?_),v⟩
  fin_cases i
  · change 3/5*(5/3*p.val 0) = p.val 0; ring
  · change 3/5*(5/3*p.val 1) = p.val 1; ring
  · change s.val 0*√(1-9/25*(w 0^2+w 1^2)) = p.val 2
    rw [v,show 1-9/25*(25/9*(1-p.val 2^2)) = (s.val 0*p.val 2)^2 by rw [mul_pow,a]; ring,
      Real.sqrt_sq (by linarith),← mul_assoc,← pow_two,a,one_mul]

lemma caps_high (z) : 4/5 ≤ z.1.val 0*(caps z).val 2 := by
  have a := one.mp z.1.property
  have b := two'.mp z.2.property
  rw [caps_two,← mul_assoc,← pow_two,a,one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  linarith

def sign (b : Bool) : ↥(Rim 1) := ⟨!₂[if b then 1 else -1],one.mpr (by
  change (if b then (1:ℝ) else -1)^2 = 1
  cases b <;> norm_num)⟩

lemma remains : surgeryRemainder caps = {p | p.val 2^2 ≤ 16/25} := by
  ext p
  constructor
  · intro h
    by_contra k
    have k : 16/25 < p.val 2^2 := not_le.mp k
    obtain ⟨s,hs⟩ : ∃ s : ↥(Rim 1), 4/5 ≤ s.val 0*p.val 2 := by
      rcases le_total 0 (p.val 2) with q|q
      · refine ⟨sign true,?_⟩
        change 4/5 ≤ (1:ℝ)*p.val 2
        nlinarith
      · refine ⟨sign false,?_⟩
        change 4/5 ≤ (-1:ℝ)*p.val 2
        nlinarith
    obtain ⟨w,hw,v⟩ := caps_onto s p hs
    exact h ⟨(s,w),two_lt.mpr (by rw [v]; linarith),hw⟩
  · rintro h ⟨z,hz,rfl⟩
    have a := one.mp z.1.property
    have b := two_lt.mp hz
    have h : (caps z).val 2^2 ≤ 16/25 := h
    have c := two'.mp z.2.property
    rw [caps_two,mul_pow,a,Real.sq_sqrt (by linarith)] at h
    linarith

/-- A point of the circle with given coordinates. -/
def at' (a b : ℝ) (h : a^2+b^2 = 1) : Circle := ⟨⟨a,b⟩,by
  refine mem_sphere_zero_iff_norm.mpr ?_
  rw [Complex.norm_def,Complex.normSq_mk,← pow_two,← pow_two,h,Real.sqrt_one]⟩

lemma at_continuous {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x, a x^2+b x^2 = 1) : Continuous fun x => at' (a x) (b x) (h x) :=
  (Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)).subtype_mk _

lemma at_onto (z : Circle) : ∃ h, at' (z:ℂ).re (z:ℂ).im h = z := by
  have : (z:ℂ).re^2+(z:ℂ).im^2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this; linarith
  exact ⟨this,Circle.ext rfl⟩

lemma low (x : ↥(surgeryRemainder caps)) : x.val.val 2^2 ≤ 16/25 :=
  remains.subset x.property

/-- The sphere without its caps wraps the outer half of the torus. -/
def outer : C(↥(surgeryRemainder caps),Circle × Circle) :=
  ⟨fun x => (at' (x.val.val 0/√(1-x.val.val 2^2)) (x.val.val 1/√(1-x.val.val 2^2)) (by
      have := low x
      have b := three.mp x.val.property
      have c : 0 < 1-x.val.val 2^2 := by linarith
      rw [div_pow,div_pow,Real.sq_sqrt c.le,← add_div,div_eq_one_iff_eq c.ne']; linarith),
    at' (√(1-(5/4*x.val.val 2)^2)) (5/4*x.val.val 2) (by
      have := low x
      rw [Real.sq_sqrt (by nlinarith)]; ring)),by
    have h (x : ↥(surgeryRemainder caps)) : √(1-x.val.val 2^2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [low x])
    refine (at_continuous ?_ ?_ _).prodMk (at_continuous (by fun_prop) (by fun_prop) _)
    · exact Continuous.div (by fun_prop) (by fun_prop) h
    · exact Continuous.div (by fun_prop) (by fun_prop) h⟩

/-- The tube wraps the inner half. -/
def inner : C(↥(Disk 1) × ↥(Rim 2),Circle × Circle) :=
  ⟨fun x => (at' (x.2.val 0) (x.2.val 1) (two.mp x.2.property),
    at' (-√(1-x.1.val 0^2)) (x.1.val 0) (by
      rw [neg_sq,Real.sq_sqrt (by linarith [one'.mp x.1.property])]; ring)),
    (at_continuous (by fun_prop) (by fun_prop) _).prodMk
      (at_continuous (by fun_prop) (by fun_prop) fun x => by
        rw [neg_sq,Real.sq_sqrt (by linarith [one'.mp x.1.property])]; ring)⟩

lemma outer_eq {x : ↥(surgeryRemainder caps)} {a b c d : ℝ} {h k}
    (e : outer x = (at' a b h,at' c d k)) :
    x.val.val 0/√(1-x.val.val 2^2) = a ∧ x.val.val 1/√(1-x.val.val 2^2) = b ∧
      √(1-(5/4*x.val.val 2)^2) = c ∧ 5/4*x.val.val 2 = d :=
  ⟨congrArg (fun z : Circle × Circle => (z.1:ℂ).re) e,
    congrArg (fun z : Circle × Circle => (z.1:ℂ).im) e,
    congrArg (fun z : Circle × Circle => (z.2:ℂ).re) e,
    congrArg (fun z : Circle × Circle => (z.2:ℂ).im) e⟩

lemma inner_eq {x : ↥(Disk 1) × ↥(Rim 2)} {a b c d : ℝ} {h k}
    (e : inner x = (at' a b h,at' c d k)) :
    x.2.val 0 = a ∧ x.2.val 1 = b ∧ -√(1-x.1.val 0^2) = c ∧ x.1.val 0 = d :=
  ⟨congrArg (fun z : Circle × Circle => (z.1:ℂ).re) e,
    congrArg (fun z : Circle × Circle => (z.1:ℂ).im) e,
    congrArg (fun z : Circle × Circle => (z.2:ℂ).re) e,
    congrArg (fun z : Circle × Circle => (z.2:ℂ).im) e⟩

lemma rim_height (z : ↥(Rim 1) × ↥(Rim 2)) :
    (retainedSeam caps caps_embedding z).val.val 2 = z.1.val 0*(4/5) := by
  change z.1.val 0*√(1-9/25*(z.2.val 0^2+z.2.val 1^2)) = _
  rw [two.mp z.2.property,show 1-9/25*(1:ℝ) = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]

lemma rim_wide (z : ↥(Rim 1) × ↥(Rim 2)) :
    √(1-(retainedSeam caps caps_embedding z).val.val 2^2) = 3/5 := by
  rw [rim_height,mul_pow,one.mp z.1.property,show 1-1*(4/5:ℝ)^2 = (3/5)^2 by norm_num,
    Real.sqrt_sq (by norm_num)]

instance sphereCompact : CompactSpace ↥(UnitSphere 2) := isCompact_iff_compactSpace.mp (by
    rw [show UnitSphere 2 = sphere (0 : Rn 3) 1 from
      Set.ext fun p => (mem_sphere_zero_iff_norm (a := p)).symm]
    exact isCompact_sphere _ _)

end TorusSurgery
open TorusSurgery

/-- Replacing the two polar caps of the sphere by a tube gives a torus. -/
theorem figure_2_10 :
    ∃ (e : ↥(Rim 1) × ↥(Disk 2) → ↥(UnitSphere 2)) (he : IsEmbedding e),
      (∀ s, range (fun w => e (s,w)) = {p | 4/5 ≤ s.val 0*p.val 2}) ∧
      Nonempty (Surgery e he ≃ₜ Circle × Circle) := by
  refine ⟨caps,caps_embedding,fun s => ?_,?_⟩
  · ext p
    exact ⟨by rintro ⟨w,rfl⟩; exact caps_high (s,w),
      fun h => (caps_onto s p h).imp fun _ k => k.1⟩
  letI : CompactSpace ↥(surgeryRemainder caps) := isCompact_iff_compactSpace.mp (by
    rw [remains]
    exact (isClosed_le (by fun_prop) continuous_const).isCompact)
  have seam : outer ∘ retainedSeam caps caps_embedding =
      inner ∘ fun z : ↥(Rim 1) × ↥(Rim 2) => (rimIn 1 z.1,z.2) := by
    funext z
    have a := one.mp z.1.property
    refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Circle.ext (Complex.ext ?_ ?_))
    · change (retainedSeam caps caps_embedding z).val.val 0/
        √(1-(retainedSeam caps caps_embedding z).val.val 2^2) = _
      rw [rim_wide]
      change 3/5*z.2.val 0/(3/5) = z.2.val 0; field_simp
    · change (retainedSeam caps caps_embedding z).val.val 1/
        √(1-(retainedSeam caps caps_embedding z).val.val 2^2) = _
      rw [rim_wide]
      change 3/5*z.2.val 1/(3/5) = z.2.val 1; field_simp
    · change √(1-(5/4*(retainedSeam caps caps_embedding z).val.val 2)^2) = _
      rw [rim_height]
      change _ = -√(1-z.1.val 0^2)
      rw [show 5/4*(z.1.val 0*(4/5)) = z.1.val 0 by ring,a]; simp
    · change 5/4*(retainedSeam caps caps_embedding z).val.val 2 = _
      rw [rim_height]
      change _ = z.1.val 0; ring
  refine (pushModel outer inner seam (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => ?_) fun t => ?_).elim fun E _ => ⟨E⟩
  · refine congrArg _ (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_)))
    obtain ⟨h0,h1,_,h2⟩ := outer_eq h
    have e : x.val.val 2 = y.val.val 2 := by linarith
    have r : √(1-y.val.val 2^2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [low y])
    rw [e] at h0 h1
    fin_cases i
    · exact (div_left_inj' r).mp h0
    · exact (div_left_inj' r).mp h1
    · exact e
  · obtain ⟨h0,h1,_,h2⟩ := inner_eq h
    refine congrArg _ (Prod.ext (Subtype.ext (PiLp.ext fun i => ?_))
      (Subtype.ext (PiLp.ext fun i => ?_)))
    · rw [Subsingleton.elim i 0]; exact h2
    · fin_cases i
      · exact h0
      · exact h1
  · obtain ⟨h0,h1,g,h2⟩ := outer_eq h
    have z : √(1-y.1.val 0^2) = 0 := le_antisymm
      (by linarith [Real.sqrt_nonneg (1-(5/4*x.val.val 2)^2)]) (Real.sqrt_nonneg _)
    have s : y.1.val 0^2 = 1 := by
      have := Real.sqrt_eq_zero'.mp z
      linarith [one'.mp y.1.property]
    let a : ↥(Rim 1) × ↥(Rim 2) := (⟨y.1.val,one.mpr s⟩,y.2)
    have w : √(1-x.val.val 2^2) = 3/5 := by
      rw [show x.val.val 2 = y.1.val 0*(4/5) by linarith]
      exact (congrArg (fun t => √(1-t^2)) (rim_height a)).symm.trans (rim_wide a)
    rw [w] at h0 h1
    have e : retainedSeam caps caps_embedding a = x :=
      Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i
        · change 3/5*y.2.val 0 = x.val.val 0; linarith
        · change 3/5*y.2.val 1 = x.val.val 1; linarith
        · refine (rim_height a).trans ?_
          change y.1.val 0*(4/5) = x.val.val 2; linarith))
    rw [← e]
    exact pushCommutes _ _ a
  · obtain ⟨u,v⟩ := t
    obtain ⟨hu,eu⟩ := at_onto u
    obtain ⟨hv,ev⟩ := at_onto v
    generalize (u:ℂ).re = a at hu eu
    generalize (u:ℂ).im = b at hu eu
    generalize (v:ℂ).re = c at hv ev
    generalize (v:ℂ).im = d at hv ev
    subst eu ev
    rcases le_total 0 c with k|k
    · left
      have l : 0 < 1-(4/5*d)^2 := by nlinarith [sq_nonneg c]
      let p : Rn 3 := !₂[√(1-(4/5*d)^2)*a,√(1-(4/5*d)^2)*b,4/5*d]
      have hp : p ∈ UnitSphere 2 := three.mpr (by
        change (√(1-(4/5*d)^2)*a)^2+(√(1-(4/5*d)^2)*b)^2+(4/5*d)^2 = 1
        rw [mul_pow (√_) a,mul_pow (√_) b,Real.sq_sqrt l.le]
        linear_combination (1-(4/5*d)^2)*hu)
      refine ⟨⟨⟨p,hp⟩,by
        rw [remains]
        change (4/5*d)^2 ≤ 16/25
        nlinarith [sq_nonneg c]⟩,Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Circle.ext (Complex.ext ?_ ?_))⟩
      · change √(1-(4/5*d)^2)*a/√(1-(4/5*d)^2) = a
        exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr l)
      · change √(1-(4/5*d)^2)*b/√(1-(4/5*d)^2) = b
        exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr l)
      · change √(1-(5/4*(4/5*d))^2) = c
        rw [show 1-(5/4*(4/5*d))^2 = c^2 by linear_combination -hv,Real.sqrt_sq k]
      · change 5/4*(4/5*d) = d; ring
    · right
      refine ⟨(⟨!₂[d],one'.mpr (by change d^2 ≤ 1; nlinarith [sq_nonneg c])⟩,
        ⟨!₂[a,b],two.mpr hu⟩),Prod.ext rfl (Circle.ext (Complex.ext ?_ rfl))⟩
      change -√(1-d^2) = c
      rw [show 1-d^2 = (-c)^2 by linear_combination -hv,Real.sqrt_sq (by linarith),neg_neg]
abbrev SphereSurgeryIsTorus := figure_2_10

end Laures.ABasicCourseInTopology.Chapter02
