import Lebl.BasicAnalysis1.Chapter06.Picard
import Lebl.BasicAnalysis1.Chapter04.Roots

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Chapter04

def cubeRoot (x : ℝ) := if 0 ≤ x then root 3 x else -root 3 (-x)
def cubeLaw : Law := fun t => cubeRoot t.2*t.1

theorem cubeIdentity (x : ℝ) : (cubeRoot x)^3 = x := by
  unfold cubeRoot
  split
  · exact (p178_l03 (by decide : 0 < 3) (by assumption)).2.1
  · rename_i i
    rw [neg_pow, (p178_l03 (by decide : 0 < 3) (neg_nonneg.mpr (not_le.mp i).le)).2.1]
    norm_num

theorem cubeInverse (x : ℝ) : cubeRoot (x^3) = x :=
  (show Odd 3 by decide).strictMono_pow.injective (cubeIdentity _)

theorem exercise_6_3_8_a :
    PicardBox cubeLaw (win 1 (1/2)) 1 1 (1/2) 3 2 ∧
    GuaranteedRadius (1/2) 3 2 = 1/8 ∧
    UniqueIVP cubeLaw (win 1 (1/8)) (win 1 (1/2)) 1 1 := by
  let J := win 1 (1/2)
  have m (x : ℝ) (hx : x ∈ J) : 1/2 ≤ x ∧ x ≤ 3/2 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j : J ⊆ Ioi (0:ℝ) := fun _ hx => lt_of_lt_of_le (by norm_num) (m _ hx).1
  have l (x : ℝ) (hx : x ∈ J) : 1/2 ≤ cubeRoot x ∧ cubeRoot x ≤ 2 := by
    have t : StrictMono (fun x : ℝ => x^3) := (show Odd 3 by decide).strictMono_pow
    constructor <;> apply t.le_iff_le.mp <;> rw [cubeIdentity] <;>
      linarith [(m _ hx).1,(m _ hx).2]
  have d : ContinuousOn cubeRoot J := by
    have u := HasDerivWithinAt.continuousOn (corollary_4_4_3 (by decide : 0 < 3)).2.2.1
    exact (u.mono j).congr fun _ hx => if_pos (le_of_lt (j hx))
  have B : PicardBox cubeLaw J 1 1 (1/2) 3 2 := by
    refine ⟨by norm_num,by norm_num,by norm_num,Subset.rfl,
      (d.comp continuous_snd.continuousOn fun _ h => h.2).mul continuous_fst.continuousOn,
      fun z hz => ?_,fun x hx y hy u hu => ?_⟩
    · rw [cubeLaw,abs_of_nonneg (mul_nonneg (by linarith [(l _ hz.2).1]) (mem_Ioi.mp (j hz.1)).le)]
      nlinarith [(l _ hz.2).2,(m _ hz.1).2,(mem_Ioi.mp (j hz.1)).le]
    · have a := (l _ hy).1
      have b := (l _ hu).1
      have w : 3/4 ≤ cubeRoot y^2+cubeRoot y*cubeRoot u+cubeRoot u^2 := by
        nlinarith
      have z : |y-u| = |cubeRoot y-cubeRoot u| * (cubeRoot y^2+cubeRoot y*cubeRoot u+cubeRoot u^2) := by
        conv => lhs; rw [← cubeIdentity y,← cubeIdentity u]
        rw [show cubeRoot y^3-cubeRoot u^3 = (cubeRoot y-cubeRoot u)*
          (cubeRoot y^2+cubeRoot y*cubeRoot u+cubeRoot u^2) by ring,abs_mul,
          abs_of_pos (show 0 < cubeRoot y^2+cubeRoot y*cubeRoot u+cubeRoot u^2 by linarith)]
      simp only [cubeLaw,← sub_mul,abs_mul,abs_of_pos (show 0 < x from j hx),z]
      rw [mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [(m _ hx).2]) (abs_nonneg _)
  have e : GuaranteedRadius (1/2) 3 2 = 1/8 := by norm_num [GuaranteedRadius,p247_l59]
  obtain ⟨f,_,s,k⟩ := p249_l131 B
  exact ⟨B,e,by rw [← e]; exact ⟨f,s,k⟩⟩
abbrev CubeRootRegularBox := exercise_6_3_8_a

theorem exercise_6_3_8_b {I J : Set ℝ} (i : (1:ℝ) ∈ I) (j : (0:ℝ) ∈ interior J) :
    ¬∃ L, Vertical cubeLaw I J L := by
  rintro ⟨L,k⟩
  obtain ⟨δ,p,w⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp j)
  obtain ⟨t,a,b⟩ := exists_between (lt_min (lt_min p one_pos)
    (one_div_pos.mpr (show 0 < |L|+1 by positivity)))
  obtain ⟨h,l⟩ := lt_min_iff.mp b
  obtain ⟨u,v⟩ := lt_min_iff.mp h
  have q : t^3 ∈ J := w (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (pow_pos a _)]
    exact (pow_le_of_le_one a.le v.le (by decide : 3 ≠ 0)).trans_lt u)
  have s := k 1 i (t^3) q 0 (interior_subset j)
  have z : cubeRoot 0 = 0 := by simpa using cubeInverse 0
  simp only [cubeLaw,cubeInverse,z,mul_one,sub_zero,abs_of_pos a,abs_of_pos (pow_pos a 3)] at s
  have g := (lt_div_iff₀ (by positivity : 0 < |L|+1)).mp l
  have e : L*t < 1 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L) a.le]
  nlinarith [mul_lt_mul_of_pos_right e (pow_pos a 2)]
abbrev CubeRootSingularAtZero := @exercise_6_3_8_b

theorem exercise_6_3_8_c : Solves cubeLaw univ univ 1 0 (fun _ => 0) := by
  refine ⟨fun _ _ => trivial,rfl,fun x _ => ?_⟩
  have z : cubeRoot 0 = 0 := by simpa using cubeInverse 0
  simpa [cubeLaw,along,z] using (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := univ)
abbrev CubeRootZeroSolution := exercise_6_3_8_c

theorem exercise_6_3_9_a (C x : ℝ) :
    HasDerivAt (fun t => C*t^2) (2*C*x) x ∧ x*(2*C*x) = 2*(C*x^2) := by
  refine ⟨?_,by ring⟩
  convert! ((hasDerivAt_id' x).fun_pow 2).const_mul C using 1
  norm_num; ring
abbrev QuadraticFamily := exercise_6_3_9_a

def divided : Law := fun t => 2*t.2/t.1
theorem exercise_6_3_9_b {c : ℝ} (i : c ≠ 0) (y : ℝ) :
    ∃ h : ℝ, 0 < h ∧ 0 ∉ win c h ∧ UniqueIVP divided (win c h) (win y 1) c y ∧
    ∀ f, Solves divided (win c h) (win y 1) c y f →
      ∀ x ∈ win c h, ∃ v, HasDerivWithinAt f v (win c h) x ∧ x*v = 2*f x := by
  let r := |c|/2
  have p : 0 < r := half_pos (abs_pos.mpr i)
  have w (x : ℝ) (hx : x ∈ win c r) : r ≤ |x| := by
    have t := abs_sub_le c x 0
    rw [sub_zero,sub_zero,abs_sub_comm] at t
    linarith [winIff.mp hx,show r = |c|/2 from rfl]
  have z (x : ℝ) (hx : x ∈ win c r) := abs_pos.mp (p.trans_le (w x hx))
  have a : ContinuousOn divided (win c r ×ˢ win y 1) :=
    (continuousOn_const.mul continuous_snd.continuousOn).div
      continuous_fst.continuousOn fun _ hx => z _ hx.1
  have b : Vertical divided (win c r) (win y 1) (2/r) := by
    intro x hx u _ v _
    simp only [divided,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) p (w x hx)
  obtain ⟨h,l,t,k⟩ := theorem_6_3_2 (show c ∈ Ioo (c-r) (c+r) from ⟨by linarith,by linarith⟩)
    (show y ∈ Ioo (y-1) (y+1) from ⟨by linarith,by linarith⟩) a ⟨_,b⟩
  exact ⟨h,l,fun j => z 0 (t j) rfl,k,fun f s x j => ⟨_,s.2.2 x j,
    by simp only [along,divided]; field_simp [z x (t j)]⟩⟩
abbrev DivideAwayFromZero := @exercise_6_3_9_b

theorem exercise_6_3_9_c (y : ℝ) :
    (∃ f v : ℝ → ℝ, f 0 = y ∧ ∀ x, HasDerivAt f (v x) x ∧ x*v x = 2*f x) ↔ y = 0 := by
  constructor
  · rintro ⟨f,v,rfl,h⟩
    linarith [(h 0).2]
  rintro rfl
  exact ⟨fun x => 1*x^2,fun x => 2*1*x,by norm_num,exercise_6_3_9_a 1⟩
abbrev SingularInitialValue := exercise_6_3_9_c

end Lebl.BasicAnalysis1.Chapter06
