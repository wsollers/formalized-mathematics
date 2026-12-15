import Bridger.RealAnalysisConstructive.Chapter04.Equations

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Filter Set Chapter01 Chapter02 Chapter03
open scoped Topology

variable {S T : Set ℝ} {f : ℝ → ℝ} {x y e d : ℝ} {s : SeqR}

theorem p165_l10 {N : ℝ → ℕ} (m : PairMod s N) (i : ∀ n, s n ∈ S)
    {r : ℝ → ℝ} (h : ∀ e > 0, Radius f S e (r e)) :
    PairMod (f ∘ s) (fun e => N (r e/2)) := by
  intro e p
  have q := (h e p).1
  obtain ⟨u,v⟩ := m _ (half_pos q)
  exact ⟨u,fun a l b k => (h e p).2 _ (i a) _ (i b) ((v a l b k).trans_lt (half_lt_self q))⟩

theorem proposition_4_2_1_1 (h : UC f S) (i : ∀ n, s n ∈ S) (l : Lim s x) :
    CauchySeq (f ∘ s) := by
  choose! r u using h
  obtain ⟨N,v⟩ := pair_iff.mpr l.cauchySeq
  exact pair_iff.mp ⟨_,p165_l10 v i u⟩

theorem p165_l16 (r : Radius f S e d) (i : ∀ n, s n ∈ S) (l : Lim s x)
    (m : Lim (f ∘ s) y) {z : ℝ} (j : z ∈ S) (w : |z-x| < d/2) : |f z-y| ≤ e := by
  apply le_of_tendsto ((tendsto_const_nhds (x := f z)).sub m).abs
  filter_upwards [Metric.tendsto_nhds.mp l _ (half_pos r.1)] with n t
  rw [Real.dist_eq] at t
  apply r.2 _ j _ (i n)
  obtain ⟨a,b⟩ := abs_lt.mp t
  obtain ⟨c,d⟩ := abs_lt.mp w
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem proposition_4_2_1_2 (h : UC f S) (i : ∀ n, s n ∈ S) (l : Lim s x) :
    ∃ Y : Number, Lim (f ∘ s) (val Y) ∧ Tendsto f (𝓝[S] x) (𝓝 (val Y)) := by
  obtain ⟨_,m⟩ := pair_iff.mpr (proposition_4_2_1_1 h i l)
  obtain ⟨Y,_,t⟩ := theorem_3_1_14 m
  refine ⟨Y,t,Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro e p
  obtain ⟨d,r⟩ := h _ (half_pos p)
  refine ⟨d/2,half_pos r.1,fun z j w => ?_⟩
  rw [Real.dist_eq] at w ⊢
  exact (p165_l16 r i l t j w).trans_lt (half_lt_self p)

theorem proposition_4_2_1_3 (h : UC f S) (i : ∀ n, s n ∈ S) (l : Lim s x)
    (j : x ∈ S) (m : Lim (f ∘ s) y) : y = f x :=
  tendsto_nhds_unique m (((exercise_4_1_13_b h) x j).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall i⟩))

theorem corollary_4_2_2 (h : UC f S) (i : x ∈ S) :
    Tendsto f (𝓝[S] x) (𝓝 (f x)) := exercise_4_1_13_b h _ i

theorem example_4_2_3 :
    Lim (fun n => 1/((n:ℝ)+1)^3) 0 ∧
    (∀ k : ℕ, 0 < k → signedRoot 3 (1/(k:ℝ)^3) = 1/k) ∧
    Lim (fun n => 1/((n:ℝ)+1)) 0 ∧ Tendsto (signedRoot 3) (𝓝 0) (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have r : ∀ x : ℝ, signedRoot 3 (x^3) = x :=
    fun x => (definition_2_2_9 (by decide : 0 < 3) (by decide) x).2
  refine ⟨by simpa [div_pow] using h.pow 3,fun k _ => by simpa [div_pow] using r (1/k),h,?_⟩
  have z : signedRoot 3 0 = 0 := by simpa using r 0
  simpa [z] using corollary_4_2_2 exercise_4_1_14.1 (show (0:ℝ) ∈ univ from trivial)

def holed (x : ℝ) := (x^2-4)/(x-2)
theorem p166_l05 (u : x ≠ 2) : holed x = x+2 := by
  rw [holed,div_eq_iff (sub_ne_zero.mpr u)]; ring

theorem example_4_2_4_counterexample : holed (2+1/1) ≠ 4+4/1 := by norm_num [holed]
theorem example_4_2_4_corrected (k : ℕ) (p : 0 < k) :
    holed (2+1/(k:ℝ)) = 4+1/k := by
  have hk : (0:ℝ) < 1/k := by positivity
  rw [p166_l05 (by linarith)]
  ring
theorem p165_l42 : Lim (fun n => 2+1/((n:ℝ)+1)) 2 ∧
    Lim (fun n => holed (2+1/((n:ℝ)+1))) 4 ∧ At holed 2 4 := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t (n : ℕ) : holed (2+1/((n:ℝ)+1)) = 4+1/((n:ℝ)+1) := by
    simpa using example_4_2_4_corrected (n+1) (Nat.succ_pos n)
  exact ⟨by simpa using (tendsto_const_nhds (x := (2:ℝ))).add h,
    by simp_rw [t]; simpa using (tendsto_const_nhds (x := (4:ℝ))).add h,p128_l25⟩

theorem p165_l52 (x : ℝ) : (if x ≠ 2 then holed x else 4) = x+2 := by
  split
  · exact p166_l05 ‹_›
  · have : x = 2 := not_not.mp ‹_›; linarith

theorem p165_l64 (splitAtTwo : ∀ x : ℝ, x = 2 ∨ 0 < |x-2|) (A : Number) :
    A ≈ 0 ∨ A < 0 ∨ 0 < A := by
  rcases splitAtTwo (val A+2) with t|t
  · left; rw [realEq,valZero]; linarith
  · right; rw [add_sub_cancel_right,abs_pos,ne_iff_lt_or_gt] at t
    simpa only [realLt,valZero] using t

def rootFamily (r : ℚ) (n : ℕ) : Fam := {I | 0 ≤ I.fst ∧ encloses (· ^ n) r I}
theorem example_4_2_5 {n : ℕ} (p : 0 < n) {r : ℚ} (h : 0 ≤ r) :
    good (rootFamily r n) ∧
    ∀ I ∈ rootFamily r n, brackets I (root n r) := by
  have t : 0 ≤ (r:ℝ) := by exact_mod_cast h
  have k : 0 ≤ root n r := Real.rpow_nonneg t _
  have w : root n r ^ n = (r:ℝ) := Real.rpow_inv_natCast_pow t p.ne'
  have v : ∀ I ∈ rootFamily r n, brackets I (root n r) := by
    rintro I ⟨i,u,z⟩
    constructor
    · by_contra! l
      have q := pow_lt_pow_left₀ l k p.ne'
      rw [w] at q; exact q.not_ge (by exact_mod_cast u)
    · by_contra! l
      have q := pow_lt_pow_left₀ l (by exact_mod_cast i.trans I.fst_le_snd) p.ne'
      rw [w] at q; exact q.not_ge (by exact_mod_cast z)
  refine ⟨⟨?_,?_⟩,v⟩
  · intro e q
    rcases h.eq_or_lt with u|u
    · subst r; exact ⟨pt 0,⟨le_rfl,by simp [encloses,pt,p.ne']⟩,by simpa [width,pt]⟩
    · obtain ⟨I,⟨i,j⟩,l⟩ := (exercise_1_4_3 p u).1 e q
      exact ⟨I,⟨i.le,j⟩,l⟩
  · intro I i J j
    exact proposition_1_2_2.mpr ⟨by exact_mod_cast (v I i).1.trans (v J j).2,
      by exact_mod_cast (v J j).1.trans (v I i).2⟩

abbrev p166_l11 := @exercise_2_2_5
theorem example_4_2_6 (h : 0 < x) (r : ℤ) (s : ℕ) (p : 0 < s) :
    qPower x (r/s : ℚ) = root s (x^r) := by
  rw [qPower_eq h,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_eq_mul_inv,
    Real.rpow_intCast_mul h.le]; rfl

abbrev ImagePairThreshold := @p165_l10
abbrev ImageCauchy := @proposition_4_2_1_1
abbrev LimitHalfRadius := @p165_l16
abbrev ImageAndRelativeLimit := @proposition_4_2_1_2
abbrev LimitAtMember := @proposition_4_2_1_3
abbrev UniformRelativeLimit := @corollary_4_2_2
abbrev CubicSamples := @example_4_2_3
abbrev CancelAwayFromTwo := @p166_l05
abbrev SampleTypo := @example_4_2_4_counterexample
abbrev CorrectedSample := @example_4_2_4_corrected
abbrev RemovableLimit := @p165_l42
abbrev PiecewiseComparison := @p165_l52
abbrev HoleTestImpliesTrichotomy := @p165_l64
abbrev NonnegativeRootFamily := @example_4_2_5
abbrev RealRootInversion := @p166_l11
abbrev RationalPowerRoot := @example_4_2_6
end
end Bridger.RealAnalysisConstructive.Chapter04
