import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
def segments (F : ℝ → ℝ) (a : ℝ) : ℕ → ℝ → Prop
  | 0,b => a = b
  | n+1,b => ∃ c ∈ Ico a b, segments F a n c ∧
      ∃ m : ℝ, ∀ y ∈ Icc c b, F y = F c + m*(y-c)
def Polygonal (F : ℝ → ℝ) (a b : ℝ) := ∃ n, segments F a n b
theorem segmentsAgree {n : ℕ} (h : segments F a n b) (e : EqOn G F (Icc a b)) :
    segments G a n b := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,hz,t,m,q⟩ := h
    refine ⟨z,hz,ih t (e.mono (Icc_subset_Icc_right hz.2.le)),m,fun y hy => ?_⟩
    rw [e ⟨hz.1.trans hy.1,hy.2⟩,e ⟨hz.1,hz.2.le⟩,q y hy]

theorem definition_6_7_2 (h : Polygonal F a b) : ContinuousOn F (Icc a b) := by
  obtain ⟨n,t⟩ := h
  induction n generalizing b with
  | zero =>
    change a = b at t
    rw [t,Icc_self]; exact continuousOn_singleton _ _
  | succ n ih =>
    obtain ⟨z,hz,k,m,q⟩ := t
    have u : ContinuousOn F (Icc z b) :=
      (show ContinuousOn (fun y => F z + m*(y-z)) (Icc z b) by fun_prop).congr (fun y hy => q y hy)
    rw [← Icc_union_Icc_eq_Icc hz.1 hz.2.le]
    exact (ih k).union_of_isClosed u isClosed_Icc isClosed_Icc
abbrev PolygonalContinuity := @definition_6_7_2

theorem interpolate {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε)
    (u : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |y-z| ≤ δ → |F y-F z| < ε)
    (n : ℕ) (hc : c ∈ Icc a b) (k : c-a ≤ n*δ) :
    ∃ G, Polygonal G a c ∧ G c = F c ∧ ∀ y ∈ Icc a c, |G y-F y| < ε := by
  induction n generalizing c with
  | zero =>
    have h : a = c := by simp at k; linarith [hc.1]
    exact ⟨F,⟨0,h⟩,rfl,fun _ _ => by simpa⟩
  | succ n ih =>
    rcases hc.1.eq_or_lt with t|t
    · exact ⟨F,⟨0,t⟩,rfl,fun _ _ => by simpa⟩
    let z := max a (c-δ)
    have az : a ≤ z := le_max_left _ _
    have zc : z < c := max_lt t (by linarith)
    have dz : c-z ≤ δ := by linarith [show c-δ ≤ z from le_max_right _ _]
    have hz : z ∈ Icc a b := ⟨az,zc.le.trans hc.2⟩
    have l : z-a ≤ n*δ := by
      rw [Nat.cast_succ] at k
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [show 0 ≤ (n:ℝ)*δ by positivity]) (by linarith)
    obtain ⟨G,⟨j,s⟩,gz,w⟩ := ih hz l
    let m := (F c-F z)/(c-z)
    let H := fun y => if y ≤ z then G y else F z + m*(y-z)
    have r (y : ℝ) (hy : z ≤ y) : H y = F z + m*(y-z) := by
      rcases hy.eq_or_lt with rfl|v
      · simp [H,gz]
      · simp [H,v.not_ge]
    have p : H c = F c := by rw [r _ zc.le]; unfold m; field_simp [sub_ne_zero.mpr zc.ne']; ring
    refine ⟨H,⟨j+1,z,⟨az,zc⟩,segmentsAgree s (fun y hy => if_pos hy.2),
      m,fun y hy => by rw [r _ hy.1,r z le_rfl]; ring⟩,p,fun y hy => ?_⟩
    by_cases v : y ≤ z
    · simpa [H,v] using w y ⟨hy.1,v⟩
    have yb : y ∈ Icc a b := ⟨hy.1,hy.2.trans hc.2⟩
    have q := abs_lt.mp (u z hz y yb (abs_le.mpr ⟨by linarith [hy.2],by linarith⟩))
    have f := abs_lt.mp (u c hc y yb (abs_le.mpr ⟨by linarith [hy.2],by linarith⟩))
    rw [r _ zc.le] at p
    rw [r _ (le_of_not_ge v),abs_lt]
    rcases le_total m 0 with i|i <;> constructor <;> nlinarith [hy.2]

theorem theorem_6_7_3 {ε : ℝ} (ab : a ≤ b) (h : ContinuousOn F (Icc a b)) (e : 0 < ε) :
    ∃ G, Polygonal G a b ∧ ∀ y ∈ Icc a b, |G y-F y| < ε := by
  obtain ⟨δ,d,u⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous h) ε e
  obtain ⟨n,k⟩ := exists_nat_gt ((b-a)/(δ/2))
  obtain ⟨G,p,_,q⟩ := interpolate (F := F) (a := a) (b := b) (half_pos d) e
    (fun y hy z hz t => by rw [← Real.dist_eq]; exact u _ hy _ hz (by rw [Real.dist_eq]; linarith))
    n (right_mem_Icc.mpr ab) ((div_lt_iff₀ (half_pos d)).mp k).le
  exact ⟨G,p,q⟩
abbrev PolygonalApproximation := @theorem_6_7_3

theorem exercise_6_7_2 {ε : ℝ} (ab : a ≤ b) (h : ContinuousOn F (Icc a b)) (e : 0 < ε) :
    ∃ G, Polygonal G a b ∧ ∀ y ∈ Icc a b, |G y-F y| < ε :=
  theorem_6_7_3 ab h e
abbrev InterpolationProof := @exercise_6_7_2

end Abbott.UnderstandingAnalysis.Chapter06
