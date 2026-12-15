import Zorich.MathematicalAnalysis1.Chapter06.Envelopes

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Topology Filter MeasureTheory
variable {a b ε : ℝ} {f : ℝ → ℝ}

def persist (f : ℝ → ℝ) (a b ε : ℝ) :=
  {x ∈ Icc a b | ∀ U : Set ℝ, IsOpen U → x ∈ U →
    ∃ y ∈ U ∩ Icc a b, ∃ z ∈ U ∩ Icc a b, ε < |f y-f z|}

def largeOscillation (f : ℝ → ℝ) (a b ε : ℝ) :=
  {x | ∃ η > ε, x ∈ persist f a b η}

def finiteCovers (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ (u v : ℕ → ℝ) (S : Finset ℕ),
    largeOscillation f a b ε ⊆ ⋃ i ∈ S, Ioo (u i) (v i) ∧
    (∑ i ∈ S, ENNReal.ofReal (v i-u i)) < ENNReal.ofReal δ

lemma compact_persist : IsCompact (persist f a b ε) := by
  apply isCompact_Icc.of_isClosed_subset _ (fun _ hx => hx.1)
  apply isClosed_iff_frequently.mpr
  intro x hx
  refine ⟨isClosed_iff_frequently.mp isClosed_Icc x (hx.mono fun t ht => ht.1),?_⟩
  intro U o h
  obtain ⟨t,p,q⟩ := (hx.and_eventually (o.mem_nhds h)).exists
  exact p.2 U o q

lemma regular_covers (h : Regular f a b) : finiteCovers f a b := by
  intro ε δ u v
  have P : volume (persist f a b ε) = 0 := by
    suffices H : ∀ᵐ x ∂volume, x ∉ persist f a b ε by simpa using ae_iff.mp H
    filter_upwards [h,Measure.ae_ne volume a] with x c n hx
    obtain ⟨U,o,e,k⟩ := mem_nhdsWithin.mp
      ((c ⟨hx.1.1.lt_of_ne n.symm,hx.1.2⟩) (Metric.ball_mem_nhds (f x) (half_pos u)))
    obtain ⟨y,hy,z,hz,w⟩ := hx.2 U o e
    have Y : dist (f y) (f x) < ε/2 := k hy
    have Z : dist (f z) (f x) < ε/2 := k hz
    rw [← Real.dist_eq] at w
    linarith [dist_triangle_right (f y) (f z) (f x)]
  obtain ⟨l,r,L,T⟩ := p364_l18.mpr P _ (half_pos v)
  obtain ⟨S,K⟩ := compact_persist.elim_finite_subcover (fun i => Ioo (l i) (r i))
    (fun _ => isOpen_Ioo) L
  refine ⟨l,r,S,?_,((ENNReal.sum_le_tsum S).trans T).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff v).mpr (half_lt_self v))⟩
  rintro x ⟨η,hη,hx⟩
  apply K
  refine ⟨hx.1,fun U o e => ?_⟩
  obtain ⟨y,hy,z,hz,k⟩ := hx.2 U o e
  exact ⟨y,hy,z,hz,hη.trans k⟩

lemma covers_regular (h : finiteCovers f a b) : Regular f a b := by
  have N (ε : ℝ) (u : 0 < ε) : volume (largeOscillation f a b ε) = 0 := by
    by_contra! ne
    obtain ⟨δ,_,v,k⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ne)
    obtain ⟨l,r,S,s,t⟩ := h ε δ u (ENNReal.ofReal_pos.mp v)
    have B := (measure_mono (μ := volume) s).trans (measure_biUnion_finset_le S (fun i => Ioo (l i) (r i)))
    simp only [Real.volume_Ioo] at B
    exact k.not_ge (B.trans t.le)
  have P : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∉ largeOscillation f a b (1/(n+1:ℝ)) :=
    ae_all_iff.mpr fun n => ae_iff.mpr (by simpa using N (1/(n+1:ℝ)) (by positivity))
  filter_upwards [P] with x hx u
  have U := Ioc_subset_Icc_self u
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  obtain ⟨n,hN⟩ := exists_nat_one_div_lt (half_pos e)
  by_contra! D
  apply hx n
  refine ⟨ε/2,hN,U,fun V o hV => ?_⟩
  obtain ⟨δ,v,K⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hV)
  obtain ⟨y,hy,r,k⟩ := D δ v
  exact ⟨y,⟨K r,hy⟩,x,⟨hV,U⟩,by rw [← Real.dist_eq]; linarith⟩

-- 368:32-35 exercise DuBoisReymond | The strict oscillation level lies inside a compact persistent level. A finite subcover retains its length budget; the converse uses countably many thresholds.
theorem exercise_6_1_3_c (hab : a < b) :
    Proper f a b ↔ Bounded f a b ∧ finiteCovers f a b := by
  constructor
  · intro h; exact ⟨proposition_6_1_1 h,regular_covers (spread_reg h)⟩
  rintro ⟨B,K⟩
  exact ⟨hab,_,(stair_limit hab B (covers_regular K)).2⟩

-- 368:36-37 exercise LebesgueViaFiniteCovers | Use 3(c), not a restatement of the integral test. A null discontinuity set yields finite covers by compactness, and conversely.
theorem exercise_6_1_3_d (hab : a < b) : Proper f a b ↔ Bounded f a b ∧ Regular f a b := by
  rw [exercise_6_1_3_c hab]
  exact and_congr_right fun _ => ⟨covers_regular,regular_covers⟩

-- 366:12-14 open p366_l12 | A cell touching the jump only at an endpoint may stay on the constant side. The assertion requires neighborhoods relative to the full domain.
-- 366:12-14 counterexample OneSidedJumpCell | Closed cells [0,h] can shrink to a discontinuity with zero oscillation, even for a bounded monotone step.
theorem p366_l12_obstruction :
    ∃ g : ℝ → ℝ, Proper g (-1) 1 ∧ ¬ ContinuousWithinAt g (Icc (-1) 1) 0 ∧
      ∀ δ : ℝ, 0 < δ → ∃ h ∈ Ioo 0 δ, h ≤ 1 ∧ ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, g x = g y := by
  let g := fun x : ℝ => if x < 0 then (0:ℝ) else 1
  have M : Monotone g := by intro x y l; unfold g; split_ifs <;> linarith
  refine ⟨g,corollary_6_1_3 (by norm_num) (.inl (M.monotoneOn _)),?_,?_⟩
  · intro C
    obtain ⟨δ,v,K⟩ := Metric.continuousWithinAt_iff.mp C 1 one_pos
    let h := min δ 1 / 2
    have p : 0 < h := half_pos (lt_min v one_pos)
    have d : h < δ := (half_lt_self (lt_min v one_pos)).trans_le (min_le_left _ _)
    have l : h < 1 := (half_lt_self (lt_min v one_pos)).trans_le (min_le_right _ _)
    have Q := K (show -h ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)
      (by simpa [Real.dist_eq,abs_of_pos p] using d)
    norm_num [Real.dist_eq,g,neg_lt_zero.mpr p] at Q
  intro δ v
  have p := lt_min v (zero_lt_one : (0:ℝ) < 1)
  refine ⟨min δ 1/2,⟨half_pos p,(half_lt_self p).trans_le (min_le_left _ _)⟩,
    (half_lt_self p).le.trans (min_le_right _ _),fun x hx y hy => ?_⟩
  simp [g,not_lt.mpr hx.1,not_lt.mpr hy.1]

abbrev OneSidedJumpCell := @p366_l12_obstruction

-- 366:12-14 correction PersistentOscillation | Insist on neighborhoods in the domain, not cells with the point on one edge.
theorem p366_l12_corrected {x : ℝ} (hx : x ∈ Icc a b) :
    ¬ ContinuousWithinAt f (Icc a b) x ↔ ∃ ε > 0, x ∈ persist f a b ε := by
  constructor
  · intro H
    rw [Metric.continuousWithinAt_iff] at H
    push_neg at H
    obtain ⟨ε,hε,K⟩ := H
    refine ⟨ε/2,half_pos hε,hx,fun U o e => ?_⟩
    obtain ⟨δ,d,L⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds e)
    obtain ⟨y,hy,m,u⟩ := K δ d
    exact ⟨y,⟨L m,hy⟩,x,⟨e,hx⟩,by rw [← Real.dist_eq]; exact (half_lt_self hε).trans_le u⟩
  rintro ⟨ε,hε,_,K⟩ c
  obtain ⟨U,o,e,L⟩ := mem_nhdsWithin.mp (c (Metric.ball_mem_nhds (f x) (half_pos hε)))
  obtain ⟨y,hy,z,hz,w⟩ := K U o e
  have Y : dist (f y) (f x) < ε/2 := L hy
  have Z : dist (f z) (f x) < ε/2 := L hz
  rw [← Real.dist_eq] at w
  linarith [dist_triangle_right (f y) (f z) (f x)]
abbrev PersistentOscillation := @p366_l12_corrected

abbrev DuBoisReymond := @exercise_6_1_3_c
abbrev LebesgueViaFiniteCovers := @exercise_6_1_3_d
end
end Zorich.MathematicalAnalysis1.Chapter06
