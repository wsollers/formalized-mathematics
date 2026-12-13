import Abbott.UnderstandingAnalysis.Chapter05.MeanValue

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
variable {u : ℕ → ℝ} {M : ℝ}

theorem exercise_5_3_4_a (h : HasDerivWithinAt f d A 0) (hu : Tendsto u atTop (𝓝 0))
    (ha : ∀ n, u n ∈ A) (hn : ∀ n, u n ≠ 0) (hz : ∀ n, f (u n) = 0) : f 0 = 0 ∧ d = 0 := by
  have t : Tendsto u atTop (𝓝[A] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall ha⟩
  have e : f 0 = 0 := tendsto_nhds_unique (h.continuousWithinAt.tendsto.comp t)
    (tendsto_const_nhds.congr fun n => (hz n).symm)
  have v : Tendsto u atTop (𝓝[A \ {0}] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hu,Eventually.of_forall fun n => ⟨ha n,hn n⟩⟩
  exact ⟨e,tendsto_nhds_unique ((definition_5_2_1.mp h).comp v)
    (tendsto_const_nhds.congr fun n => by simp [hz,e])⟩
abbrev AccumulatingZeros := @exercise_5_3_4_a

theorem exercise_5_3_4_b [OrdConnected A] (h : OnInterval f D A) (hd : HasDerivWithinAt D d A 0)
    (h0 : 0 ∈ A) (hu : Tendsto u atTop (𝓝 0)) (ha : ∀ n, u n ∈ A)
    (hn : ∀ n, u n ≠ 0) (hz : ∀ n, f (u n) = 0) : d = 0 := by
  have e := (exercise_5_3_4_a (h 0 h0) hu ha hn hz).1
  have aux : ∀ n, ∃ y ∈ A, y ≠ 0 ∧ D y = 0 ∧ |y| ≤ |u n| := by
    intro n
    rcases lt_or_gt_of_ne (hn n) with p|p
    · have s := ordConnected_iff.mp (inferInstance : OrdConnected A) _ (ha n) _ h0 p.le
      obtain ⟨y,hy,k⟩ := theorem_5_3_1 p ((intervalContinuous h).mono s) ((intervalInterior h) s) ((hz n).trans e.symm)
      exact ⟨y,s (Ioo_subset_Icc_self hy),hy.2.ne,k,by
        rw [abs_of_neg hy.2,abs_of_neg p]; exact neg_le_neg hy.1.le⟩
    have s := ordConnected_iff.mp (inferInstance : OrdConnected A) _ h0 _ (ha n) p.le
    obtain ⟨y,hy,k⟩ := theorem_5_3_1 p ((intervalContinuous h).mono s) ((intervalInterior h) s) (e.trans (hz n).symm)
    exact ⟨y,s (Ioo_subset_Icc_self hy),hy.1.ne',k,by
      rw [abs_of_pos hy.1,abs_of_pos p]; exact hy.2.le⟩
  choose v hv hv' hvz hvb using aux
  have t : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hu ⊢
    intro ε he
    obtain ⟨n,hx⟩ := hu ε he
    refine ⟨n,fun m hm => ?_⟩
    rw [Real.dist_eq,sub_zero]
    exact (hvb m).trans_lt (by simpa [Real.dist_eq] using hx m hm)
  exact (exercise_5_3_4_a hd t hv hv' hvz).2
abbrev AccumulatingSecondZeros := @exercise_5_3_4_b

theorem derivativeMajorant (h : OnInterval f D (Icc 0 a)) (h0 : f 0 = 0)
    (k : ∀ t, HasDerivAt g (G t) t) (k0 : g 0 = 0)
    (hb : ∀ t ∈ Icc 0 a, |D t| ≤ G t) (x : ℝ) (hx : x ∈ Icc 0 a) : |f x| ≤ g x := by
  rcases hx.1.eq_or_lt with e|p
  · simp [← e,h0,k0]
  have s := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (k t).continuousAt
  obtain ⟨y,hy,u⟩ := theorem_5_3_2 p (hc.continuousOn.sub ((intervalContinuous h).mono s))
    (D := fun t => G t-D t) (fun t ht => (k t).sub ((intervalInterior h) s t ht))
  obtain ⟨z,hz,v⟩ := theorem_5_3_2 p (hc.continuousOn.add ((intervalContinuous h).mono s))
    (D := fun t => G t+D t) (fun t ht => (k t).add ((intervalInterior h) s t ht))
  simp [h0,k0] at u v
  have l := (eq_div_iff p.ne').mp u
  have r := (eq_div_iff p.ne').mp v
  exact abs_le.mpr ⟨by nlinarith [(abs_le.mp (hb z (s (Ioo_subset_Icc_self hz)))).1],
    by nlinarith [(abs_le.mp (hb y (s (Ioo_subset_Icc_self hy)))).2]⟩

theorem exercise_5_3_6_a (h : OnInterval f D (Icc 0 a)) (h0 : f 0 = 0) (hb : ∀ t ∈ Icc 0 a, |D t| ≤ M) :
    ∀ x ∈ Icc 0 a, |f x| ≤ M*x :=
  derivativeMajorant h h0 (G := fun _ => M) (g := fun t => M*t)
    (fun t => by simpa using (hasDerivAt_id' t).const_mul M) (mul_zero _) hb
abbrev LinearMajorant := @exercise_5_3_6_a

theorem exercise_5_3_6_b (h : OnInterval f D (Icc 0 a)) (h0 : f 0 = 0)
    (k : OnInterval D G (Icc 0 a)) (k0 : D 0 = 0) (hb : ∀ t ∈ Icc 0 a, |G t| ≤ M) :
    ∀ x ∈ Icc 0 a, |f x| ≤ M*x^2/2 :=
  derivativeMajorant h h0 (G := fun t => M*t) (g := fun t => M*t^2/2)
    (fun t => by convert! ((hasDerivAt_pow 2 t).const_mul M).div_const 2 using 1; norm_num; ring)
    (by simp) (exercise_5_3_6_a k k0 hb)
abbrev QuadraticMajorant := @exercise_5_3_6_b

theorem exercise_5_3_6_c (h : OnInterval f D (Icc 0 a)) (h0 : f 0 = 0)
    (k : OnInterval D G (Icc 0 a)) (k0 : D 0 = 0) (l : OnInterval G g (Icc 0 a))
    (l0 : G 0 = 0) (hb : ∀ t ∈ Icc 0 a, |g t| ≤ M) :
    ∀ x ∈ Icc 0 a, |f x| ≤ M*x^3/6 :=
  derivativeMajorant h h0 (G := fun t => M*t^2/2) (g := fun t => M*t^3/6)
    (fun t => by convert! ((hasDerivAt_pow 3 t).const_mul M).div_const 6 using 1; norm_num; ring)
    (by simp) (exercise_5_3_6_b k k0 l l0 hb)
abbrev CubicMajorant := @exercise_5_3_6_c

end Abbott.UnderstandingAnalysis.Chapter05
