import Trench.IntroductionToRealAnalysis.Chapter07.DenseLevels

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Set MeasureTheory Lebl.BasicAnalysis2.Chapter10
open Lebl.BasicAnalysis1.Chapter03 (rationals)
open Lebl.BasicAnalysis1.Chapter05 (Has proposition_5_2_10)
open scoped Classical

def oddSite (m : ℕ) (x : ℝ) := ∃ k : ℤ, x*2^m = 2*(k:ℝ)+1

lemma siteUnique {m n : ℕ} {x : ℝ} (a : oddSite m x) (b : oddSite n x) : m = n := by
  have aux {i j : ℕ} (p : oddSite i x) (q : oddSite j x) : j ≤ i := by
    by_contra! h
    obtain ⟨k,r⟩ := p
    obtain ⟨l,s⟩ := q
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
    rw [e,pow_add,pow_succ,← mul_assoc,← mul_assoc,r] at s
    have w : (2*k+1)*2*(2:ℤ)^d = 2*l+1 := by exact_mod_cast s
    have v : 2*((2*k+1)*(2:ℤ)^d) = 2*l+1 := by linarith
    omega
  exact (aux b a).antisymm (aux a b)

def sharedSite (x y : ℝ) := ∃ m, oddSite m x ∧ oddSite m y
def dyadicGate (x y : ℝ) : ℝ := if sharedSite x y then 0 else 1

lemma dyadicRow (x : ℝ) {c d : ℝ} (h : c ≤ d) : Has (dyadicGate x) c d (d-c) := by
  have f : {y | y ∈ Icc c d ∧ sharedSite x y}.Finite := by
    by_cases e : ∃ m, oddSite m x
    · obtain ⟨m,hm⟩ := e
      apply ((finite_Icc ⌊c*2^m⌋ ⌊d*2^m⌋).image (fun k : ℤ => (k:ℝ)/2^m)).subset
      rintro y ⟨hy,n,p,q⟩
      have z := siteUnique hm p
      subst n
      obtain ⟨k,hk⟩ := q
      have V : y*2^m = ((2*k+1:ℤ) : ℝ) := by push_cast; exact hk
      refine ⟨⌊y*2^m⌋,⟨Int.floor_mono (mul_le_mul_of_nonneg_right hy.1 (by positivity)),
        Int.floor_mono (mul_le_mul_of_nonneg_right hy.2 (by positivity))⟩,?_⟩
      rw [div_eq_iff (by positivity),V,Int.floor_intCast]
    apply finite_empty.subset
    rintro y ⟨_,m,u,_⟩
    exact e ⟨m,u⟩
  have k := constant h 1
  have z := proposition_5_2_10 k.1 f (g := dyadicGate x) (fun y hy => by
    simp [dyadicGate,show ¬ sharedSite x y from fun p => hy.2 ⟨hy.1,p⟩])
  simpa only [k.2,one_mul] using z

lemma denseSite {m : ℕ} {a b : ℝ} (h : 2 < (b-a)*2^m) :
    ∃ x ∈ Icc a b, oddSite m x := by
  let k := ⌊(a*2^m+1)/2⌋
  have l : (k:ℝ) ≤ (a*2^m+1)/2 := Int.floor_le _
  have u : (a*2^m+1)/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have p : 0 < (2:ℝ)^m := by positivity
  refine ⟨(2*(k:ℝ)+1)/2^m,⟨(le_div_iff₀ p).mpr (by linarith),
    (div_le_iff₀ p).mpr (by linarith)⟩,k,div_mul_cancel₀ _ p.ne'⟩

def onGate (F : ℝ → ℝ → ℝ) (x : Plane) := F (x 0) (x 1)

theorem exercise_7_2_6 {a b c d : ℝ} (h : a < b) (p : c < d) :
    ¬Riemann (planeBox a b c d) (onGate dyadicGate) ∧
    twice a b (fun _ => c) (fun _ => d) dyadicGate ((b-a)*(d-c)) ∧
    twice c d (fun _ => a) (fun _ => b) (fun y x => dyadicGate x y) ((b-a)*(d-c)) := by
  have s : (fun y x => dyadicGate x y) = dyadicGate := by
    funext y x
    simp [dyadicGate,sharedSite,and_comm]
  rw [s]
  refine ⟨?_,rows (fun _ => d-c) (fun x _ => dyadicRow x p.le)
    (by simpa [mul_comm] using constant h.le (d-c)),
    rows (fun _ => b-a) (fun y _ => dyadicRow y h.le) (constant p.le _)⟩
  have k (x) (_ : x ∈ planeBox a b c d) : onGate dyadicGate x ∈ Icc 0 1 := by
    unfold onGate dyadicGate; split <;> norm_num
  have w := denseExtremes k (by
    intro u v _ r
    let L := min (v 0-u 0) (v 1-u 1)
    have e : 0 < L := lt_min (sub_pos.mpr (r 0)) (sub_pos.mpr (r 1))
    obtain ⟨m,j⟩ := exists_pow_lt_of_lt_one (half_pos e) (show (1:ℝ)/2 < 1 by norm_num)
    rw [one_div_pow,div_lt_iff₀ (by positivity)] at j
    have w (i : Fin 2) (l : L ≤ v i-u i) : 2 < (v i-u i)*2^m := by
      linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ (2:ℝ)^m by positivity)]
    obtain ⟨x,hx,X⟩ := denseSite (w 0 (min_le_left _ _))
    obtain ⟨y,hy,Y⟩ := denseSite (w 1 (min_le_right _ _))
    obtain ⟨z,hz,Z⟩ := (bothKinds (r 0)).2
    have N : ¬sharedSite z y := by
      rintro ⟨n,⟨t,U⟩,_⟩
      apply Z
      refine ⟨(2*t+1:ℚ)/2^n,?_⟩
      push_cast
      exact (div_eq_iff (by positivity)).mpr U.symm
    exact ⟨⟨![x,y],by simp [Pi.le_def,Fin.forall_fin_two,hx.1,hx.2,hy.1,hy.2],
      by simp [onGate,dyadicGate,show sharedSite x y from ⟨m,X,Y⟩]⟩,
      ![z,y],by simp [Pi.le_def,Fin.forall_fin_two,hz.1,hz.2,hy.1,hy.2],by simp [onGate,dyadicGate,N]⟩)
  intro R
  have t := R.2.2
  have l : (![a,c] : Plane) ≤ ![b,d] := by simp [Pi.le_def,Fin.forall_fin_two,h.le,p.le]
  rw [w.1,w.2,(volumes l).1,zero_mul,one_mul] at t
  exact (mul_pos (sub_pos.mpr h) (sub_pos.mpr p)).ne (by
    simpa [BoxVolume,p091_l17,Fin.prod_univ_two] using t)

abbrev CommonDyadicLevelBreaksJointIntegrability := @exercise_7_2_6 -- 491:49-72
end Trench.IntroductionToRealAnalysis.Chapter07
