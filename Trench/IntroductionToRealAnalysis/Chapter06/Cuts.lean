import Trench.IntroductionToRealAnalysis.Chapter06.Arguments

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Function Filter Real Matrix
open scoped Topology
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (coord axis sameAngle polarLength polarRepresentation
  normSquarePlane complexSquare)

def wedge (a b : ℝ) := {z : E 2 | 0 < z 0 ∧ z 1 ∈ Ioo a b}
def half (v : E 2) := {z : E 2 | 0 < v 0*z 0 + v 1*z 1}
def halfRoot (b : ℝ) (u : E 2) := polar !₂[√‖u‖,principal b u 1/2]

lemma half_open (v : E 2) : IsOpen (half v) :=
  isOpen_lt continuous_const (by fun_prop)

lemma wedgeChart {a b : ℝ} (l : b ≤ a+2*π) :
    ArgChart (principal a) (polar '' wedge a b) := by
  have s : wedge a b ⊆ sector a := fun z h => ⟨h.1,h.2.1.le,h.2.2.trans_le l⟩
  have m : LeftInvOn (principal a) polar (wedge a b) :=
    fun _ h => (p408_l13 a).injOn.leftInvOn_invFunOn (s h)
  have o : IsOpen (wedge a b) := (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_Ioo.preimage (coord 1).continuous)
  refine ⟨⟨_,⟨o,(p408_l13 a).injOn.mono s,
    (Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_a 1).contDiffOn,?_⟩,rfl,m⟩,?_⟩
  · intro z h; rw [(exercise_6_2_14_a z).2]; exact h.1.ne'
  · rintro _ ⟨z,h,rfl⟩; rw [m h]; exact h.1

theorem p423_l131 :
    (∀ z : E 2, 0 < z 0 → p410_l03 polar z) ∧
    ∀ x : E 2, x ≠ 0 → ∃ T ∈ 𝓝 x, ∃ G, ArgChart G T := by
  have m (z : E 2) (p : 0 < z 0) : z ∈ wedge (z 1-π) (z 1+π) :=
    ⟨p,by constructor <;> linarith [pi_pos]⟩
  constructor
  · intro z p
    let S := wedge (z 1-π) (z 1+π)
    have o : IsOpen S := (isOpen_lt continuous_const (coord 0).continuous).inter
      (isOpen_Ioo.preimage (coord 1).continuous)
    exact ⟨S,o.mem_nhds (m z p),(p408_l13 (z 1-π)).injOn.mono
      (show S ⊆ sector (z 1-π) from fun _ h => ⟨h.1,h.2.1.le,by linarith [h.2.2]⟩)⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := polarRepresentation x h
    have a := wedgeChart (a := z 1-π) (b := z 1+π) (by linarith)
    exact ⟨_,(argProperties a).1.1.mem_nhds (mem_image_of_mem polar (m z hz.1)),_,a⟩

lemma rayCut (a : ℝ) :
    polar '' wedge a (a+2*π) = {x | ∃ r : ℝ, 0 ≤ r ∧ x = polar !₂[r,a]}ᶜ := by
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩ ⟨r,p,e⟩
    have l : ‖polar z‖ = z 0 := (polarLength z).trans (abs_of_pos h.1)
    have w : ‖polar !₂[r,a]‖ = r := (polarLength !₂[r,a]).trans (abs_of_nonneg p)
    have q : 0 < r := by rw [← w,← e,l]; exact h.1
    have b := (p408_l13 a).injOn (show z ∈ sector a from ⟨h.1,h.2.1.le,h.2.2⟩)
      (show !₂[r,a] ∈ sector a from ⟨q,le_rfl,by simp; linarith [pi_pos]⟩) e
    exact h.2.1.ne (congrArg (fun z : E 2 => z 1) b.symm)
  · intro h
    have n : x ≠ 0 := by rintro rfl; exact h ⟨0,le_rfl,by ext i; fin_cases i <;> simp [polar]⟩
    obtain ⟨z,m,rfl⟩ := (p408_l13 a).surjOn n
    exact ⟨z,⟨m.1,lt_of_le_of_ne m.2.1 (fun t => h ⟨z 0,m.1.le,
      congrArg polar (samePair rfl t.symm)⟩),m.2.2⟩,rfl⟩

theorem example_6_3_7 (k j : ℤ) :
    let T := {x : E 2 | ¬(0 ≤ x 0 ∧ x 1 = 0)}
    ArgChart (principal (2*π*k)) T ∧
      ∀ x ∈ T, principal (2*π*k) x 1-principal (2*π*j) x 1 = 2*π*(k-j) := by
  intro T
  have t (l : ℤ) : polar '' wedge (2*π*l) (2*π*l+2*π) = T := by
    have sl : sin (l*(2*π)) = 0 := by simpa using sin_add_int_mul_two_pi 0 l
    rw [rayCut]; ext x
    change (¬ ∃ r : ℝ, 0 ≤ r ∧ x = polar !₂[r,2*π*l]) ↔ ¬(0 ≤ x 0 ∧ x 1 = 0)
    apply not_congr
    constructor
    · rintro ⟨r,p,rfl⟩; simpa [polar,mul_comm (2*π) (l:ℝ),sl] using p
    · rintro ⟨p,q⟩; exact ⟨x 0,p,samePair (by simp [polar,mul_comm (2*π) (l:ℝ),sl])
        (by simp [polar,q,mul_comm (2*π) (l:ℝ),sl])⟩
  refine ⟨by rw [← t k]; exact wedgeChart le_rfl,fun x hx => ?_⟩
  rw [← t j] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have v : principal (2*π*j) (polar z) = z :=
    (p408_l13 _).injOn.leftInvOn_invFunOn ⟨hz.1,hz.2.1.le,hz.2.2⟩
  let d : ℝ := z 1+((k-j:ℤ):ℝ)*(2*π)
  have b : d ∈ Ico (2*π*k) (2*π*k+2*π) := by
    dsimp [d]; push_cast; constructor <;> linarith [hz.2.1,hz.2.2]
  have e : polar !₂[z 0,d] = polar z := by
    ext i; fin_cases i <;> simp [polar,d,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi,-Int.cast_sub]
  rw [v,polar_val hz.1 b e]; simp [d]; ring

lemma sectorHalf {r β : ℝ} (p : 0 < r) :
    half (polar !₂[r,β]) = polar '' wedge (β-π/2) (β+π/2) := by
  have e (z : E 2) : polar z ∈ half (polar !₂[r,β]) ↔ 0 < r*z 0*cos (z 1-β) := by
    simp [half,polar,cos_sub]; ring_nf
  ext y
  constructor
  · intro h
    have n : y ≠ 0 := by rintro rfl; simp [half] at h
    obtain ⟨z,m,rfl⟩ := (p408_l13 (β-π/2)).surjOn n
    have c := pos_of_mul_pos_right ((e z).mp h) (mul_pos p m.1).le
    refine ⟨z,⟨m.1,?_,?_⟩,rfl⟩
    · apply lt_of_le_of_ne m.2.1
      intro l; rw [← l,show β-π/2-β=-(π/2) by ring] at c; simp at c
    · by_contra! l
      exact (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [m.2.2])).not_gt c
  · rintro ⟨z,m,rfl⟩; exact (e z).mpr (mul_pos (mul_pos p m.1)
      (cos_pos_of_mem_Ioo (by constructor <;> linarith [m.2.1,m.2.2])))

theorem example_6_3_4 (S : Set (E 2)) :
    (∀ z, complexSquare (-z) = complexSquare z) ∧
    (InjOn complexSquare S ↔ ∀ z ∈ S, -z ∈ S → z = 0) ∧
    ∀ v : E 2, InjOn complexSquare (half v) := by
  have e (z : E 2) : complexSquare (-z) = complexSquare z := by
    ext i; fin_cases i <;> simp [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane]
  have a (x y : E 2) (h : complexSquare x = complexSquare y) : x = y ∨ x = -y := by
    by_cases p : complexSquare y = 0
    · have t (z : E 2) (hz : complexSquare z = 0) : z = 0 := by
        by_contra ne; exact (Lebl.BasicAnalysis2.Chapter08.example_8_5_4.1 z ne).1 hz
      exact .inl ((t x (h.trans p)).trans (t y p).symm)
    obtain ⟨z,_,q⟩ := Lebl.BasicAnalysis2.Chapter08.example_8_5_4.2 _ p
    rcases (q x).mp h with e₁|e₁ <;> rcases (q y).mp rfl with e₂|e₂ <;> simp [e₁,e₂]
  refine ⟨e,⟨fun i z m n => ?_,fun h x m y n k => ?_⟩,fun v x m y n k => ?_⟩
  · have w := i n m (e z)
    ext j; have b := congrArg (fun x : E 2 => x j) w; simp at b ⊢; linarith
  · rcases a x y k with r|r; exact r
    rw [r,h y n (r ▸ m),neg_zero]
  · rcases a x y k with r|r; exact r
    rw [r] at m; simp [half] at m n; linarith

theorem p411_l30 (z : E 2) :
    complexSquare (polar z) = polar !₂[z 0^2,2*z 1] := by
  ext i; fin_cases i <;>
    simp [complexSquare,Lebl.BasicAnalysis2.Chapter08.plane,polar,cos_two_mul,sin_two_mul] <;>
    nlinarith [congrArg (z 0^2*·) (sin_sq_add_cos_sq (z 1))]

theorem exercise_6_3_7 {r β : ℝ} (p : 0 < r) :
    let v := polar !₂[r,β]; let T := polar '' wedge (2*β-π) (2*β+π)
    let g := halfRoot (2*β-π)
    complexSquare '' half v = T ∧ complexSquare '' half (-v) = T ∧
    LeftInvOn g complexSquare (half v) ∧ LeftInvOn (fun y => -g y) complexSquare (half (-v)) ∧
    RightInvOn g complexSquare T ∧ RightInvOn (fun y => -g y) complexSquare T := by
  intro v T g
  have neg (z) := (example_6_3_4 univ).1 z
  have opp (z : E 2) : z ∈ half (-v) ↔ -z ∈ half v := by simp [half]
  have i : complexSquare '' half v = T := by
    unfold v; rw [sectorHalf p]
    ext y
    constructor
    · rintro ⟨_,⟨z,m,rfl⟩,rfl⟩
      exact ⟨!₂[z 0^2,2*z 1],⟨sq_pos_of_pos m.1,by simp; linarith [m.2.1],
        by simp; linarith [m.2.2]⟩,(p411_l30 z).symm⟩
    · rintro ⟨z,m,rfl⟩
      refine ⟨_,⟨!₂[√(z 0),z 1/2],⟨sqrt_pos.mpr m.1,by simp; linarith [m.2.1],
        by simp; linarith [m.2.2]⟩,rfl⟩,?_⟩
      rw [p411_l30]; congr 1; exact samePair (sq_sqrt m.1.le) (by simp;ring)
  have w : complexSquare '' half (-v) = T := by
    rw [← i]; ext y
    constructor
    · rintro ⟨z,h,rfl⟩; exact ⟨-z,(opp z).mp h,neg z⟩
    · rintro ⟨z,h,rfl⟩; exact ⟨-z,(opp _).mpr (by simpa),neg z⟩
  have l : LeftInvOn g complexSquare (half v) := by
    unfold v; rw [sectorHalf p]; rintro _ ⟨z,m,rfl⟩
    have n : ‖polar !₂[z 0^2,2*z 1]‖ = z 0^2 :=
      (polarLength _).trans (abs_of_nonneg (sq_nonneg _))
    have a : 2*z 1 ∈ Ico (2*β-π) (2*β-π+2*π) := by
      constructor <;> linarith [m.2.1,m.2.2]
    unfold g halfRoot
    rw [p411_l30,n,sqrt_sq m.1.le,principal_eval (sq_pos_of_pos m.1) a]
    congr 1; exact samePair rfl (by simp)
  have f : LeftInvOn (fun y => -g y) complexSquare (half (-v)) := by
    intro z h; simpa [neg] using congrArg Neg.neg (l ((opp z).mp h))
  refine ⟨i,w,l,f,?_,?_⟩
  · rw [← i]; rintro _ ⟨z,h,rfl⟩; rw [l h]
  · rw [← w]; rintro _ ⟨z,h,rfl⟩; exact congrArg complexSquare (f h)

theorem p411_l19 : complexSquare '' {x : E 2 | 0 < x 0} =
    {y : E 2 | ¬(y 0 ≤ 0 ∧ y 1 = 0)} := by
  have a := (exercise_6_3_7 (β := 0) one_pos).1
  have h : half (polar !₂[1,0]) = {x : E 2 | 0 < x 0} := by ext; simp [half,polar]
  rw [← h,a,show 2*(0:ℝ)+π=2*0-π+2*π by ring,rayCut]
  ext x; apply not_congr
  constructor
  · rintro ⟨r,p,rfl⟩; simpa [polar] using p
  · rintro ⟨m,e⟩; exact ⟨-x 0,neg_nonneg.mpr m,samePair (by simp [polar]) (by simp [polar,e])⟩

theorem p412_l33 {x : E 2} (h : ¬(x 0 ≤ 0 ∧ x 1 = 0)) :
    principal (-π) x 1 ∈ Ioo (-π) π ∧ principal π x 1 ∈ Ioo π (3*π) ∧
    halfRoot π x = -halfRoot (-π) x ∧ complexSquare (halfRoot π x) = x := by
  have m : x ∈ polar '' wedge (-π) π := by
    have e := (exercise_6_3_7 (r := 1) (β := 0) one_pos).1
    have a : half (polar !₂[1,0]) = {z : E 2 | 0 < z 0} := by ext; simp [half,polar]
    rw [a,p411_l19] at e
    simp only [mul_zero,zero_sub,zero_add] at e
    rw [← e]; exact h
  obtain ⟨z,m,rfl⟩ := m
  have a : principal (-π) (polar z) = z :=
    (p408_l13 _).injOn.leftInvOn_invFunOn ⟨m.1,m.2.1.le,by linarith [m.2.2]⟩
  have b : principal π (polar z) = !₂[z 0,z 1+2*π] := by
    apply polar_val m.1 (by constructor <;> linarith [m.2.1,m.2.2])
    ext i; fin_cases i <;> simp [polar]
  have w : ‖polar z‖ = z 0 := (polarLength z).trans (abs_of_pos m.1)
  have t : halfRoot π (polar z) = -halfRoot (-π) (polar z) := by
    unfold halfRoot
    rw [b,a]
    ext i; fin_cases i <;> simp [polar,show (z 1+2*π)/2 = z 1/2+π by ring]
  refine ⟨by rw [a]; exact m.2,?_,t,?_⟩
  · rw [b]; change z 1+2*π ∈ Ioo π (3*π); constructor <;> linarith [m.2.1,m.2.2]
  rw [t,(example_6_3_4 univ).1,halfRoot,p411_l30,w,a]
  congr 1
  exact samePair (sq_sqrt m.1.le) (by simp;ring)

abbrev OppositeRootsFromAdjacentArgumentIntervals := @p412_l33 -- 412:3-47
abbrev LocalPolarInversesAroundEveryNonzeroPoint := @p423_l131 -- 423:131-424:5
abbrev AllTurnsAboveThePositiveSlit := @example_6_3_7 -- 421:3-22
abbrev SquareFibersAndHalfPlaneInjectivity := @example_6_3_4 -- 410:5-411:11
abbrev DoubleAngleAndSquareRadius := @p411_l30 -- 411:30-40
abbrev HalfPlaneSquaresAndOppositeRoots := @exercise_6_3_7 -- 424:37-56
abbrev RightHalfPlaneOmitsNegativeAxis := @p411_l19 -- 411:19-412:47

end Trench.IntroductionToRealAnalysis.Chapter06
