import Bridger.RealAnalysisConstructive.Chapter05.Linearity

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Chapter04

variable {a b c d e B : ℝ} {S : Set ℝ} {f g : ℝ → ℝ}

abbrev p193_l26 := area
abbrev Primitive := @p193_l26

theorem p193_l35 (s : OrdConnected S) (k : UC f S) (i : c ∈ S)
    (h : ∀ x ∈ S, |f x| ≤ B) : Lip (Primitive f c) S B := by
  intro y t x j
  have aux {u v} (o : u ≤ v) (r : Icc u v ⊆ S) :
      |area f u v| ≤ B*(v-u) := by
    obtain ⟨l,m⟩ := summary_5_1_13_1 o (restrictUC k r) (L := -B) (U := B)
      (fun x j => abs_le.mp (h x (r j)))
    exact abs_le.mpr ⟨by rwa [← neg_mul],m⟩
  rw [show Primitive f c y-Primitive f c x = area f x y from corollary_5_2_3 s k i j t]
  rcases le_total x y with o|o
  · rw [abs_of_nonneg (sub_nonneg.mpr o)]; exact aux o (s.out j t)
  · rw [areaFlip f y x,abs_neg,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr o)]
    exact aux o (s.out t j)
abbrev PrimitiveLipschitz := @p193_l35

theorem p193_l50_counterexample : (∀ x ∈ Icc (0:ℝ) 1, |(fun _ => (0:ℝ)) x| ≤ 0) ∧
    ¬ 0 < (1:ℝ)/0 := by simp
abbrev ZeroBoundFailure := @p193_l50_counterexample

theorem p193_l50_corrected (s : OrdConnected S) (k : UC f S) (i : c ∈ S)
    (h : ∀ x ∈ S, |f x| ≤ B) (p : 0 < B) (q : 0 < e) :
    Radius (Primitive f c) S e (e/B) := by
  refine ⟨div_pos q p,fun y t x j z => (p193_l35 s k i h y t x j).trans ?_⟩
  rw [mul_comm]; exact ((lt_div_iff₀ p).mp z).le
abbrev PositiveBoundModulus := @p193_l50_corrected

theorem proposition_5_3_1_corrected (s : OrdConnected S) (k : UC f S) (i : c ∈ S)
    (h : ∀ x ∈ S, |f x| ≤ B) : UC (Primitive f c) S :=
  fun _ q => ⟨_,p193_l50_corrected s k i (B := |B|+1)
    (fun x j => by linarith [h x j,le_abs_self B]) (by positivity) q⟩
abbrev BoundedPrimitiveUniform := @proposition_5_3_1_corrected

theorem proposition_5_3_1_counterexample :
    UC (fun x => x) univ ∧ (0:ℝ) ∈ univ ∧ ¬ UC (Primitive (fun x => x) 0) univ := by
  refine ⟨p156_l04.mpr (uniformContinuousOn_univ.mpr uniformContinuous_id),mem_univ _,?_⟩
  intro h
  obtain ⟨d,p,k⟩ := h 1 one_pos
  have t := k (4/d+d/2) (mem_univ _) (4/d) (mem_univ _) (by
    rw [add_sub_cancel_left,abs_of_pos (half_pos p)]; exact half_lt_self p)
  simp only [Primitive,p193_l26,exercise_5_1_4_id] at t
  have z : ((4/d+d/2)^2-(0:ℝ)^2)/2-((4/d)^2-0^2)/2 = 2+d^2/8 := by field_simp; ring
  rw [z] at t; nlinarith [(abs_le.mp t).2,sq_nonneg d]
abbrev UnboundedPrimitiveFailure := @proposition_5_3_1_counterexample

theorem p193_l33 (k : UC f S) (sub : S ⊆ Icc a b) :
    ∃ B > 0, ∀ x ∈ S, |f x| ≤ B := by
  obtain ⟨d,p,r⟩ := k 1 one_pos
  by_cases z : S.Nonempty
  · obtain ⟨c,i⟩ := z
    have o := (sub i).1.trans (sub i).2
    obtain ⟨m,_,_,_,cover⟩ := p161_l26 o (half_pos p)
    let T (j : ℕ) := {x | x ∈ S ∧ |x-grid a b m j| < d/2}
    have sample (j : ℕ) : ∃ x ∈ S, (T j).Nonempty → x ∈ T j := by
      by_cases h : (T j).Nonempty
      · obtain ⟨x,s⟩ := h; exact ⟨x,s.1,fun _ => s⟩
      · exact ⟨c,i,fun l => (h l).elim⟩
    choose x X Y using sample
    obtain ⟨_,_,j,_,M⟩ := lemma_4_1_19 (fun l => |f (x l)|) m one_pos
    refine ⟨|f (x j)|+2,by positivity,fun y u => ?_⟩
    obtain ⟨l,k,h⟩ := cover _ (sub u)
    have v := (Y l ⟨y,u,h⟩).2
    have A := r y u _ (X l) (by
      rw [abs_sub_comm] at v
      linarith [abs_sub_le y (grid a b m l) (x l)])
    linarith [(M l k).2,abs_sub_abs_le_abs_sub (f y) (f (x l))]
  · exact ⟨1,one_pos,fun x h => (z ⟨x,h⟩).elim⟩
abbrev UniformBoundFiniteInterval := @p193_l33

theorem p193_l32 (s : OrdConnected S) (k : UC f S) (i : c ∈ S) (sub : S ⊆ Icc a b) :
    UC (Primitive f c) S := by
  obtain ⟨_,_,h⟩ := p193_l33 k sub
  exact proposition_5_3_1_corrected s k i h
abbrev FinitePrimitiveUniform := @p193_l32

theorem p193_l51 (o : a < b) (k : UC f (Ioo a b)) : Extension f (Ioo a b) (Icc a b) :=
  theorem_4_2_11 k (example_4_2_10_open o)
abbrev ExtendBeforeIntegrating := @p193_l51

theorem proposition_5_3_2 (i : c ∈ Ioo a b) (k : UC f (Ioo a b))
    (u : UC g (Icc a b)) (r : EqOn g f (Ioo a b)) :
    UC (Primitive g c) (Icc a b) ∧ EqOn (Primitive g c) (Primitive f c) (Ioo a b) ∧
    ∀ G, UC G (Icc a b) → EqOn G (Primitive f c) (Ioo a b) →
      EqOn G (Primitive g c) (Icc a b) := by
  have v := p193_l32 ordConnected_Icc u (Ioo_subset_Icc_self i) (Subset.refl _)
  have t : EqOn (Primitive g c) (Primitive f c) (Ioo a b) := by
    intro x j
    have sub : uIcc c x ⊆ Ioo a b := by
      rcases le_total c x with z|z
      · rw [uIcc_of_le z]; exact ordConnected_Ioo.out i j
      · rw [uIcc_of_ge z]; exact ordConnected_Ioo.out j i
    change area g c x = area f c x
    rw [areaEqUnordered
      ((p156_l04.mp u).continuousOn.mono (sub.trans Ioo_subset_Icc_self)),
      areaEqUnordered ((p156_l04.mp k).continuousOn.mono sub)]
    exact intervalIntegral.integral_congr (r.mono sub)
  exact ⟨v,t,fun G w z => p168_l04 (example_4_2_10_open (i.1.trans i.2)) w v (z.trans t.symm)⟩
abbrev ExtendPrimitiveUniquely := @proposition_5_3_2

theorem example_5_3_3_counterexample : (0:ℝ) ∈ Ico 0 2 ∧
    ((0:ℝ)^2-4)/(0-4) ≠ 0+2 ∧ (0:ℝ)-4 ≠ 0 := by norm_num
abbrev MismatchedHole := @example_5_3_3_counterexample

theorem example_5_3_3_corrected : Continuous (fun t : ℝ => t+2) ∧
    EqOn (fun t : ℝ => (t^2-4)/(t-2)) (fun t => t+2) (Ico 0 2) := by
  refine ⟨by fun_prop,fun t i => ?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr i.2.ne)).mpr (by ring)
abbrev RemoveHoleAtTwo := @example_5_3_3_corrected

lemma affineArea (o : a ≤ b) :
    area (fun t => t+2) a b = b^2/2+2*b-(a^2/2+2*a) := by
  have t := proposition_5_2_10 o (f := fun x => x) (g := fun _ => 1)
    continuousOn_id continuousOn_const 1 2
  have e : lin 1 2 (fun x => x) (fun _ => 1) = fun t => t+2 := by
    funext; simp [lin]
  rw [← e,t,exercise_5_1_4_id,exercise_5_1_4_one]; ring

theorem p194_l05_corrected (p : 0 ≤ a) (o : a ≤ b) (r : b < 2) :
    area (fun t => (t^2-4)/(t-2)) a b = b^2/2+2*b-(a^2/2+2*a) := by
  rw [← affineArea o]
  exact (areaCongr o example_5_3_3_corrected.1.continuousOn
    (example_5_3_3_corrected.2.symm.mono (show Icc a b ⊆ Ico 0 2 from fun _ j => ⟨p.trans j.1,j.2.trans_lt r⟩))).symm
abbrev IntegralAfterCancellation := @p194_l05_corrected

theorem p194_l05_counterexample :
    area (fun t => (t^2-4)/(t-4)) 0 1 < 1^2/2+2*1-(0^2/2+2*0) := by
  have w : ContinuousOn (fun t : ℝ => (t^2-4)/(t-4)) (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => t^2-4) _).div (by fun_prop)
      (fun x i => by linarith [i.2])
  have t := areaMono zero_le_one w (g := fun _ => 2) continuousOn_const
    (fun x i => (div_le_iff_of_neg (by linarith [i.2] : x-4 < 0)).mpr
      (by nlinarith [i.2,sq_nonneg x]))
  rw [areaConst] at t; linarith
abbrev WrongIntegrandArea := @p194_l05_counterexample

theorem p194_l18_counterexample :
    ¬ Tendsto (area (fun t => (t^2-4)/(t-4)) 0) (𝓝[<] 2) (𝓝 6) := by
  intro t
  have inside : ∀ᶠ x in 𝓝[<] (2:ℝ), x ∈ Ioo 0 2 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨x,i,j⟩ := (inside.and (t.eventually (lt_mem_nhds (by norm_num : (4:ℝ) < 6)))).exists
  have h : ContinuousOn (fun y : ℝ => (y^2-4)/(y-4)) (Icc 0 x) :=
    (by fun_prop : ContinuousOn (fun y : ℝ => y^2-4) _).div (by fun_prop)
      (fun y k => by linarith [i.2,k.2])
  have z := areaMono i.1.le h (g := fun _ => 2) continuousOn_const
    (fun y k => (div_le_iff_of_neg (by linarith [k.2,i.2] : y-4 < 0)).mpr
      (by nlinarith [sq_nonneg (y-1)]))
  rw [areaConst] at z; linarith [i.2]
abbrev WrongIntegrandLimit := @p194_l18_counterexample

theorem p194_l18 (i : a ∈ Ico 0 2) :
    Tendsto (area (fun t => (t^2-4)/(t-2)) a) (𝓝[<] 2) (𝓝 (6-(a^2/2+2*a))) ∧
    area (fun t => t+2) a 2 = 6-(a^2/2+2*a) := by
  have e : (2:ℝ)^2/2+2*2 = 6 := by norm_num
  refine ⟨?_,by rw [affineArea i.2.le,e]⟩
  have t : Continuous (fun x : ℝ => x^2/2+2*x-(a^2/2+2*a)) := by fun_prop
  rw [← e]
  apply (t.continuousWithinAt (x := 2) (s := Iio 2)).tendsto.congr'
  filter_upwards [Ioo_mem_nhdsLT i.2] with x h
  exact (p194_l05_corrected i.1 h.1.le h.2).symm
abbrev AffineEndpointLimit := @p194_l18

end
end Bridger.RealAnalysisConstructive.Chapter05
