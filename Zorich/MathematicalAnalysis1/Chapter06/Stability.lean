import Zorich.MathematicalAnalysis1.Chapter06.MotionProblems

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real
variable {a b x : ℝ} {F U : ℝ → ℝ}

-- Unit mass. All derivatives, including those at departure and arrival, use the time interval.
def orbit (F : ℝ → ℝ) (T : ℝ) (s v : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt s (v t) (Icc 0 T) t ∧
    HasDerivWithinAt v (F (s t)) (Icc 0 T) t

private lemma inverseClock {T V : ℝ → ℝ} (h : x < b)
    (P : ∀ y ∈ Icc x b, 0 < V y)
    (D : ∀ y ∈ Icc x b, HasDerivWithinAt T (V y)⁻¹ (Icc x b) y)
    (Z : T x = 0) :
    0 < T b ∧ ∃ s : ℝ → ℝ, s 0 = x ∧ s (T b) = b ∧ MapsTo s (Icc 0 (T b)) (Icc x b) ∧
      ∀ t ∈ Icc 0 (T b), HasDerivWithinAt s (V (s t)) (Icc 0 (T b)) t := by
  have C : ContinuousOn T (Icc x b) := fun y hy => (D y hy).continuousWithinAt
  have M : StrictMonoOn T (Icc x b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C
    rw [interior_Icc]
    intro y hy
    have m := Ioo_subset_Icc_self hy
    rw [((D y m).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv]
    exact inv_pos.mpr (P y m)
  have B : 0 < T b := Z ▸ M (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  have H := intermediate_value_Icc h.le C
  rw [Z] at H
  choose! s L E using fun t (ht : t ∈ Icc 0 (T b)) =>
    (show ∃ y ∈ Icc x b, T y = t from H ht)
  have A := left_mem_Icc.mpr B.le
  have R := right_mem_Icc.mpr B.le
  refine ⟨B,s,M.injOn (L 0 A) (left_mem_Icc.mpr h.le) ((E 0 A).trans Z.symm),
    M.injOn (L _ R) (right_mem_Icc.mpr h.le) (E _ R),fun _ ht => L _ ht,?_⟩
  intro t ht
  have c : ContinuousWithinAt s (Icc 0 (T b)) t := by
    apply tendsto_def.mpr
    intro W hW
    obtain ⟨G,GW,o,g⟩ := mem_nhds_iff.mp hW
    have K := (isCompact_Icc.inter_right o.isClosed_compl).image_of_continuousOn
      (C.mono inter_subset_left)
    have N : t ∉ T '' (Icc x b ∩ Gᶜ) := by
      rintro ⟨y,⟨hy,ny⟩,e⟩
      exact ny ((M.injOn (L t ht) hy ((E t ht).trans e.symm)) ▸ g)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (K.isClosed.isOpen_compl.mem_nhds N)] with u hu nu
    apply GW
    by_contra n
    exact nu ⟨s u,⟨L u hu,n⟩,E u hu⟩
  have J : Tendsto s (𝓝[Icc 0 (T b) \ {t}] t) (𝓝[Icc x b \ {s t}] (s t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨c.mono_left (nhdsWithin_mono _ sdiff_subset),?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine ⟨L _ hu.1,fun e => hu.2 ?_⟩
    exact (E u hu.1).symm.trans ((congrArg T (show s u = s t from e)).trans (E t ht))
  have Q := ((hasDerivWithinAt_iff_tendsto_slope.mp (D _ (L _ ht))).comp J).inv₀
    (inv_ne_zero (P _ (L _ ht)).ne')
  rw [inv_inv] at Q
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply,slope_def_field,E u hu.1,E t ht,inv_div]

-- 411:42-44 exercise StableWell | A sufficiently small phase neighborhood works uniformly in the duration of motion.
theorem exercise_6_4_1_c_dynamics (h : a < x) (k : x < b)
    (D : ∀ y ∈ Icc a b, HasDerivAt U (-F y) y) (z : F x = 0)
    (L : ∀ y ∈ Ioo a x, 0 < F y) (P : ∀ y ∈ Ioo x b, F y < 0)
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), ∀ T : ℝ, 0 ≤ T → ∀ s v, s 0 = p.1 → v 0 = p.2 →
      orbit F T s v → (∀ t ∈ Icc 0 T, HasDerivAt U (-F (s t)) (s t)) →
        |s T-x| < ε ∧ |v T| < ε := by
  obtain ⟨_,A,B⟩ := exercise_6_4_1_a h k D z L P
  obtain ⟨l,al,lo⟩ := exists_between (max_lt h (sub_lt_self x e))
  obtain ⟨r,hi,rb⟩ := exists_between (lt_min k (lt_add_of_pos_right x e))
  have S := exercise_6_4_1_c lo hi (A.mono (Icc_subset_Icc_left (max_lt_iff.mp al).1.le))
    (B.mono (Icc_subset_Icc_right (lt_min_iff.mp rb).1.le))
  let E := fun p : ℝ × ℝ => p.2^2/2+U p.1
  have C : ContinuousAt E (x,0) := ((continuousAt_snd.pow 2).div_const 2).add
    ((D x ⟨h.le,k.le⟩).continuousAt.comp continuousAt_fst)
  have H : E (x,0) < min (min (U l) (U r)) (U x+ε^2/2) := by
    simp only [E,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add]
    exact lt_min S.1 (lt_add_of_pos_right _ (by positivity))
  have X : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (x,0) := continuousAt_fst
  filter_upwards [X.eventually (Ioo_mem_nhds lo hi),C.eventually (gt_mem_nhds H)]
    with p hp q
  intro T t s v s₀ v₀ O M
  have cons (u : ℝ) (hu : u ∈ Icc 0 T) : (v u)^2/2+U (s u) = E p := by
    have i : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
    have R := example_6_4_9 (s := s) (v := v) (z := F ∘ s) (m := 1) (f := F)
      (U := U) hu.1 (fun w hw => ⟨(O w (i hw)).1.mono i,(O w (i hw)).2.mono i,
        one_mul _,M w (i hw)⟩)
    simpa [E,s₀,v₀] using R
  have V : ContinuousOn s (Icc 0 T) := fun u hu => (O u hu).1.continuousWithinAt
  have avoid (u) (hu : u ∈ Icc 0 T) :=
    S.2.2 (s u) (E p) (v u^2/2) (lt_min_iff.mp q).1 (by positivity) (cons u hu)
  have J : s T ∈ Ioo l r := by
    constructor
    · by_contra! n
      obtain ⟨u,hu,e'⟩ := intermediate_value_Icc' t V
        (show l ∈ Icc (s T) (s 0) from ⟨n,s₀.symm ▸ hp.1.le⟩)
      exact (avoid u hu).1 e'
    by_contra! n
    obtain ⟨u,hu,e'⟩ := intermediate_value_Icc t V
      (show r ∈ Icc (s 0) (s T) from ⟨s₀.symm ▸ hp.2.le,n⟩)
    exact (avoid u hu).2 e'
  have N : U x ≤ U (s T) := by
    have w : s T ∈ Icc a b :=
      ⟨((max_lt_iff.mp al).1.trans J.1).le,(J.2.trans (lt_min_iff.mp rb).1).le⟩
    rcases le_total (s T) x with g|g
    · exact A.antitoneOn ⟨w.1,g⟩ (right_mem_Icc.mpr h.le) g
    exact B.monotoneOn (left_mem_Icc.mpr k.le) ⟨g,w.2⟩ g
  constructor
  · rw [abs_lt]
    constructor <;> linarith [(max_lt_iff.mp al).2,(lt_min_iff.mp rb).2,J.1,J.2]
  nlinarith [cons T (right_mem_Icc.mpr t),(lt_min_iff.mp q).2,sq_abs (v T)]
abbrev StableWell := @exercise_6_4_1_c_dynamics

-- 411:42-44 exercise UnstableCrest | Start exactly at the crest with any positive, arbitrarily small velocity. Invert the clock up to the fixed exit b.
theorem exercise_6_4_1_c_exit (h : x < b)
    (D : ∀ y ∈ Icc x b, HasDerivAt U (-F y) y)
    (P : StrictMonoOn U (Icc x b)) (δ : ℝ) (d : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s v, s 0 = x ∧ 0 < v 0 ∧ v 0 < δ ∧
      s T = b ∧ orbit (fun y => -F y) T s v := by
  let W := fun y => (δ/2)^2+2*(U y-U x)
  let V := fun y => √(W y)
  have A (y) (hy : y ∈ Icc x b) : 0 < W y := by
    unfold W
    nlinarith [P.monotoneOn (left_mem_Icc.mpr h.le) hy hy.1]
  have B (y) (hy : y ∈ Icc x b) : 0 < V y := sqrt_pos.mpr (A y hy)
  have J (y) (hy : y ∈ Icc x b) : HasDerivAt V (-F y/V y) y := by
    have N : HasDerivAt W (2*(-F y)) y :=
      (((D y hy).sub_const (U x)).const_mul 2).const_add _
    convert! N.sqrt (A y hy).ne' using 1
    have : 0 < √(W y) := B y hy
    unfold V
    field_simp <;> ring
  have C : ContinuousOn (fun y => (V y)⁻¹) (Icc x b) :=
    (show ContinuousOn V (Icc x b) from fun y hy =>
      (J y hy).continuousAt.continuousWithinAt).inv₀ (fun y hy => (B y hy).ne')
  let T := p380_l77 (fun y => (V y)⁻¹) x
  obtain ⟨p,s,z,e,M,L⟩ := inverseClock (T := T) h B (theorem_6_3_1 h.le C).1
    (by simp [T,p380_l77])
  have H : (V ∘ s) 0 = δ/2 := by simp [V,W,z,sqrt_sq (half_pos d).le]
  refine ⟨T b,p,s,V ∘ s,z,H.symm ▸ half_pos d,H.symm ▸ half_lt_self d,e,fun t ht => ⟨L t ht,?_⟩⟩
  convert! (J _ (M ht)).comp_hasDerivWithinAt t (L t ht) using 1
  exact (div_mul_cancel₀ _ (B _ (M ht)).ne').symm
abbrev UnstableCrest := @exercise_6_4_1_c_exit

-- 422:57-62 claim PendulumStability | Measure time in units of √(L/g). At the top even a tiny positive kick reaches a fixed angle.
theorem p422_l57_dynamics :
    let F := fun t => -sin t
    (∀ T, orbit F T (fun _ => 0) (fun _ => 0) ∧ orbit F T (fun _ => π) (fun _ => 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ T : ℝ, 0 ≤ T → ∀ s v,
      s 0 = p.1 → v 0 = p.2 → orbit F T s v → |s T| < ε ∧ |v T| < ε) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ s v, s 0 = π ∧ 0 < v 0 ∧ v 0 < δ ∧
      s T = 2*π ∧ orbit F T s v) := by
  intro F
  have D (y : ℝ) : HasDerivAt (fun t => 1-cos t) (-F y) y := (hasDerivAt_cos y).const_sub 1
  refine ⟨?_,?_,?_⟩
  · intro T
    constructor <;> intro t ht <;> constructor <;>
      simp only [F,sin_zero,sin_pi,neg_zero] <;> exact (hasDerivAt_const _ _).hasDerivWithinAt
  · intro ε e
    have S := exercise_6_4_1_c_dynamics (F := F) (neg_lt_zero.mpr pi_pos) pi_pos
      (fun y _ => D y) (by simp [F])
      (fun y hy => neg_pos.mpr (sin_neg_of_neg_of_neg_pi_lt hy.2 hy.1))
      (fun y hy => neg_neg_of_pos (sin_pos_of_pos_of_lt_pi hy.1 hy.2)) ε e
    filter_upwards [S] with p hp
    intro T ht s v l r O
    simpa using hp T ht s v l r O (fun t _ => D _)
  intro δ d
  have P : StrictMonoOn cos (Icc π (2*π)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_cos.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(hasDerivAt_cos t).deriv,← sin_sub_pi]
    exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (by linarith [ht.2])
  exact exercise_6_4_1_c_exit (F := sin) (by linarith [pi_pos] : π < 2*π)
    (fun t _ => hasDerivAt_cos t) P δ d
abbrev PendulumStability := @p422_l57_dynamics
end
end Zorich.MathematicalAnalysis1.Chapter06
