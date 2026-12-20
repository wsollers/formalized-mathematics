import Trench.IntroductionToRealAnalysis.Chapter02.CompactIntervals

/-! §2.2. Finite defects and a maximum with a moving right endpoint. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real
variable {a b c : ℝ} {f : ℝ → ℝ}

def stepped (x : ℝ) := if x = 0 then 1 else if x = 1 then 2 else if x ≤ 2 then x
  else if x < 3 then -1 else 0

-- @65:41-59 FourBoundaryDefects
theorem example_2_2_4 :
    definition_2_2_4 stepped 0 3 ∧
    ∀ x, p065_l39 stepped 0 3 x ↔ x ∈ ({0,1,2,3} : Set ℝ) := by
  have r (x : ℝ) (hx : x ∈ Ico (0:ℝ) 3) :
      Tendsto stepped (𝓝[>] x) (𝓝 (if x < 2 then x else -1)) := by
    split
    next h =>
      refine (theorem_2_1_6.mp (approach x)).2.congr' ?_
      by_cases j : x < 1
      · filter_upwards [Ioo_mem_nhdsGT j] with y ⟨p,q⟩
        simp [stepped,(hx.1.trans_lt p).ne',q.ne,show y ≤ 2 by linarith]
      · filter_upwards [Ioo_mem_nhdsGT h] with y ⟨p,q⟩
        simp [stepped,(hx.1.trans_lt p).ne',show y ≠ 1 by linarith,q.le]
    next h =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y ⟨p,q⟩
      simp [stepped,show y ≠ 0 by linarith,show y ≠ 1 by linarith,show ¬ y ≤ 2 by linarith,q]
  have l (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 3) :
      Tendsto stepped (𝓝[<] x) (𝓝 (if x ≤ 2 then x else -1)) := by
    split
    next h =>
      refine (theorem_2_1_6.mp (approach x)).1.congr' ?_
      by_cases j : 1 < x
      · filter_upwards [Ioo_mem_nhdsLT j] with y ⟨p,q⟩
        simp [stepped,show y ≠ 0 by linarith,p.ne',q.le.trans h]
      · filter_upwards [Ioo_mem_nhdsLT hx.1] with y ⟨p,q⟩
        simp [stepped,p.ne',show y ≠ 1 by linarith,q.le.trans h]
    next h =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (lt_of_not_ge h)] with y ⟨p,q⟩
      simp [stepped,show y ≠ 0 by linarith,show y ≠ 1 by linarith,p.not_ge,q.trans_le hx.2]
  have good (x) (hx : x ∈ Ioo (0:ℝ) 3) (h : x ∉ ({1,2} : Set ℝ)) :
      ContinuousAt stepped x := by
    simp at h
    apply exercise_2_2_2.mpr
    have e : stepped x = if x ≤ 2 then x else -1 := by simp [stepped,hx.1.ne',h.1,hx.2]
    rw [e]
    simp only [le_iff_lt_or_eq,h.2,or_false]
    exact ⟨by simpa [le_iff_lt_or_eq,h.2] using l x ⟨hx.1,hx.2.le⟩,r x ⟨hx.1.le,hx.2⟩⟩
  refine ⟨⟨fun x h => ⟨_,r x h⟩,fun x h => ⟨_,l x h⟩,
    (show ({1,2} : Set ℝ).Finite by simp).subset (fun x h => by
      by_contra q; exact h.2 (good x h.1 q))⟩,fun x => ?_⟩
  constructor
  · rintro ⟨⟨p,q⟩,_,_,n⟩
    by_contra bad
    simp at bad
    exact n (good x ⟨p.lt_of_ne (Ne.symm bad.1),q.lt_of_ne bad.2.2.2⟩
      (by simp [bad.2.1,bad.2.2.1])).continuousWithinAt
  · intro h
    have m : x ∈ Icc (0:ℝ) 3 := by simp at h; rw [mem_Icc]; grind
    refine ⟨m,fun p => ⟨_,l x ⟨p,m.2⟩⟩,fun p => ⟨_,r x ⟨m.1,p⟩⟩,fun t => ?_⟩
    by_cases q : x < 3
    · have v := tendsto_nhds_unique (r x ⟨m.1,q⟩) (t.tendsto.mono_left
        (nhdsWithin_le_iff.mpr ((eventually_mem_set.mpr (Ioo_mem_nhdsGT q)).mono
          fun _ e => ⟨m.1.trans e.1.le,e.2.le⟩)))
      simp at h
      rcases h with rfl|rfl|rfl|rfl <;> first | (norm_num [stepped] at v; done) | norm_num at q
    · have e := m.2.antisymm (not_lt.mp q)
      subst x
      have v := tendsto_nhds_unique (l 3 (by norm_num)) (t.tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 3))
          Ioo_subset_Icc_self)))
      norm_num [stepped] at v

def arcWave (x : ℝ) := exp (x*(x-1))*sin (1/(x*(x-1)))

-- @70:46-58 BothOpenEndpointEnvelopes
theorem example_2_2_11 :
    (∀ r > 0, r < 1 → ∀ y ∈ Icc (-1:ℝ) 1, ∃ x ∈ Ioo 0 r,
      1-x ∈ Ioo (1-r) 1 ∧ arcWave x = exp (x*(x-1))*y ∧ arcWave (1-x) = arcWave x) ∧
    arcWave '' Ioo 0 1 ⊆ Ioo (-1) 1 ∧
    IsLUB (arcWave '' Ioo 0 1) 1 ∧ IsGLB (arcWave '' Ioo 0 1) (-1) := by
  have visit (r : ℝ) (p : 0 < r) (q : r < 1) (y) (hy : y ∈ Icc (-1:ℝ) 1) :
      ∃ x ∈ Ioo 0 r, 1-x ∈ Ioo (1-r) 1 ∧
        arcWave x = exp (x*(x-1))*y ∧ arcWave (1-x) = arcWave x := by
    obtain ⟨z,hz,e⟩ := example_2_1_6.2.2 (-y) (by constructor <;> linarith [hy.1,hy.2])
      _ (Ioo_mem_nhdsGT (mul_pos p (sub_pos.mpr q)))
    obtain ⟨x,hx,k⟩ := intermediate_value_Ioo p.le
      (show ContinuousOn (fun t : ℝ => t*(1-t)) (Icc 0 r) by fun_prop)
      (show z ∈ Ioo (0*(1-0)) (r*(1-r)) by simpa using hz)
    refine ⟨x,hx,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_,?_⟩
    · change x*(1-x) = z at k
      rw [arcWave,show x*(x-1) = -z by linarith,div_neg,sin_neg,e,neg_neg]
    · simp only [arcWave,show (1-x)*(1-x-1) = x*(x-1) by ring]
  have inside : arcWave '' Ioo 0 1 ⊆ Ioo (-1) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    apply abs_lt.mp
    rw [arcWave,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans_lt
      (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hx.1 (sub_neg.mpr hx.2)))
  have near (b : ℝ) (h : b < 1) (y) (hy : y ∈ Icc (-1:ℝ) 1) :
      ∃ x ∈ Ioo (0:ℝ) 1, b < exp (x*(x-1)) ∧ arcWave x = exp (x*(x-1))*y := by
    have t : ContinuousAt (fun x : ℝ => exp (x*(x-1))) 0 := by fun_prop
    obtain ⟨r,p,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((t.continuousWithinAt (s := Ioi 0)).tendsto.eventually (lt_mem_nhds (by simpa using h :
        b < exp (0*(0-1)))))
    obtain ⟨x,hx,_,e,_⟩ := visit (min r (1/2)) (lt_min (mem_Ioi.mp p) (by norm_num))
      ((min_le_right ..).trans_lt (by norm_num)) y hy
    obtain ⟨m,n⟩ := lt_min_iff.mp hx.2
    exact ⟨x,⟨hx.1,by linarith⟩,s ⟨hx.1,m⟩,e⟩
  refine ⟨visit,inside,⟨fun _ h => (inside h).2.le,fun b hb => ?_⟩,
    ⟨fun _ h => (inside h).1.le,fun b hb => ?_⟩⟩
  · by_contra! h
    obtain ⟨x,hx,m,e⟩ := near b h 1 (by norm_num)
    linarith [hb (mem_image_of_mem arcWave hx)]
  · by_contra! h
    obtain ⟨x,hx,m,e⟩ := near (-b) (by linarith) (-1) (by norm_num)
    linarith [hb (mem_image_of_mem arcWave hx)]

-- @80:6-8 MonotonePiecewiseCriterion
theorem exercise_2_2_17 (p : a ≤ b) (m : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    definition_2_2_4 f a b ↔ {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Finite := by
  let r := fun x => min b (max a x)
  have h (x) : r x ∈ Icc a b := ⟨le_min p (le_max_left ..),min_le_left ..⟩
  have e (x) (hx : x ∈ Icc a b) : r x = x := by simp [r,max_eq_right hx.1,min_eq_right hx.2]
  have w : Monotone r := fun _ _ t => min_le_min le_rfl (max_le_max le_rfl t)
  have v : MonotoneOn (f ∘ r) univ ∨ AntitoneOn (f ∘ r) univ :=
    m.imp (fun k _ _ _ _ q => k (h _) (h _) (w q)) (fun k _ _ _ _ q => k (h _) (h _) (w q))
  constructor
  · intro t
    apply ((t.2.2.insert b).insert a).subset
    rintro x ⟨⟨l,u⟩,z⟩
    rcases l.eq_or_lt with k|k
    · exact Or.inl k.symm
    rcases u.eq_or_lt with j|j
    · exact Or.inr (.inl j)
    exact Or.inr (.inr ⟨⟨k,j⟩,fun q => z q.continuousWithinAt⟩)
  · intro t
    refine ⟨fun x hx => ?_,fun x hx => ?_,t.subset ?_⟩
    · obtain ⟨_,l,_,q,_⟩ := theorem_2_1_9_c (c := x) univ_mem v
      refine ⟨l,q.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact congrArg f (e y ⟨hx.1.trans hy.1.le,hy.2.le⟩)
    · obtain ⟨l,_,q,_⟩ := theorem_2_1_9_c (c := x) univ_mem v
      refine ⟨l,q.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
      exact congrArg f (e y ⟨hy.1.le,hy.2.le.trans hx.2⟩)
    · rintro x ⟨hx,u⟩
      exact ⟨Ioo_subset_Icc_self hx,fun k => u (k.continuousAt (Icc_mem_nhds hx.1 hx.2))⟩

def runningMax (f : ℝ → ℝ) (a x : ℝ) := sSup (f '' Icc a x)

-- @81:11-16 ContinuousRunningMaximum
theorem exercise_2_2_27 (c : ContinuousOn f (Ico a b)) :
    (∀ x ∈ Ico a b, IsGreatest (f '' Icc a x) (runningMax f a x)) ∧
    ContinuousOn (runningMax f a) (Ico a b) := by
  have sub {x} (hx : x < b) : Icc a x ⊆ Ico a b :=
    fun _ m => ⟨m.1,m.2.trans_lt hx⟩
  have max (x) (hx : x ∈ Ico a b) : IsGreatest (f '' Icc a x) (runningMax f a x) := by
    have k := isCompact_Icc.image_of_continuousOn (c.mono (sub hx.2))
    exact k.isClosed.isGreatest_csSup ((nonempty_Icc.mpr hx.1).image _) k.bddAbove
  refine ⟨max,fun x hx => Metric.continuousWithinAt_iff.mpr fun ε he => ?_⟩
  obtain ⟨u,l,r⟩ := exists_between hx.2
  obtain ⟨δ,p,t⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (c.mono (sub r))) ε he
  have aux (y z) (hy : y ∈ Icc a u) (hz : z ∈ Icc a u) (d : dist y z < δ) :
      runningMax f a y-runningMax f a z < ε := by
    obtain ⟨v,hv,q⟩ := (max y (sub r hy)).1
    let w := min v z
    have m : w ∈ Icc a z := ⟨le_min hv.1 hz.1,min_le_right ..⟩
    have n := (max z (sub r hz)).2 (mem_image_of_mem f m)
    have i : dist v w < δ := by
      rw [Real.dist_eq,abs_lt] at d ⊢
      unfold w; rcases le_total v z with h|h
      · rw [min_eq_left h]; constructor <;> linarith
      · rw [min_eq_right h]; constructor <;> linarith [d.2,hv.2]
    have j := t v ⟨hv.1,hv.2.trans hy.2⟩ w ⟨m.1,m.2.trans hz.2⟩ i
    rw [Real.dist_eq,abs_lt] at j
    linarith [j.2]
  refine ⟨min δ (u-x),lt_min p (sub_pos.mpr l),?_⟩
  intro y hy d
  obtain ⟨s,w⟩ := lt_min_iff.mp d
  rw [Real.dist_eq,abs_lt] at w ⊢
  have mx : x ∈ Icc a u := ⟨hx.1,l.le⟩
  have my : y ∈ Icc a u := ⟨hy.1,by linarith [w.2]⟩
  exact ⟨by linarith [aux x y mx my (by rwa [dist_comm])],aux y x my mx s⟩

-- @79:33-34 LogTraceAtOne
theorem exercise_2_2_11_a : Tendsto log (𝓝[≠] 1) (𝓝 0) := by
  simpa using continuousAt_iff_punctured_nhds.mp (continuousAt_log (x := 1) one_ne_zero)

-- @79:35-36 PositiveLogProduct
theorem exercise_2_2_11_b (p : 0 < a) (q : 0 < b) : log a + log b = log (a*b) :=
  (log_mul p.ne' q.ne').symm

-- @79:40-41 ScaledExponentialTrace
theorem exercise_2_2_12_a (a : ℝ) : Tendsto (fun x => exp (a*x)) (𝓝[≠] 0) (𝓝 1) := by
  simpa [Function.comp_def] using (continuous_exp.tendsto _).comp ((approach 0).const_mul a)

-- @79:42-44 ScaledExponentialAddition
theorem exercise_2_2_12_b (a x y : ℝ) : exp (a*(x+y)) = exp (a*x)*exp (a*y) := by
  rw [mul_add,exp_add]

-- @79:52-53 CosineTrace
theorem exercise_2_2_14_a : Tendsto cos (𝓝[≠] 0) (𝓝 1) := by
  simpa using continuousAt_iff_punctured_nhds.mp (continuous_cos.continuousAt (x := 0))

-- @79:54-56 CosineSubtractionIdentity
abbrev exercise_2_2_14_b := Real.cos_sub

-- @79:57-59 CircularNormalization
abbrev exercise_2_2_14_c := Real.sin_sq_add_cos_sq

abbrev FourBoundaryDefects := @example_2_2_4
abbrev BothOpenEndpointEnvelopes := @example_2_2_11
abbrev MonotonePiecewiseCriterion := @exercise_2_2_17
abbrev ContinuousRunningMaximum := @exercise_2_2_27
abbrev LogTraceAtOne := @exercise_2_2_11_a
abbrev PositiveLogProduct := @exercise_2_2_11_b
abbrev ScaledExponentialTrace := @exercise_2_2_12_a
abbrev ScaledExponentialAddition := @exercise_2_2_12_b
abbrev CosineTrace := @exercise_2_2_14_a
abbrev CosineSubtractionIdentity := @exercise_2_2_14_b
abbrev CircularNormalization := @exercise_2_2_14_c

end
end Trench.IntroductionToRealAnalysis.Chapter02
