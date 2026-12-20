import Lebl.BasicAnalysis2.Chapter11.Moments

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory Metric
open scoped Topology NNReal

theorem p178_l04 :
    ∃ (H : ℝ × ℝ → ℝ) (u v : ℝ → ℝ), Continuous H ∧ u 0 = v 0 ∧
      (∀ t, HasDerivAt u (H (t,u t)) t) ∧ (∀ t, HasDerivAt v (H (t,v t)) t) ∧
      ∀ t ≠ 0, u t ≠ v t := by
  refine ⟨fun p => 3*Real.sqrt |p.1*p.2|,fun _ => 0,fun t => t^3,by fun_prop,by simp,
    fun t => ?_,fun t => ?_,fun t ht => (pow_ne_zero 3 ht).symm⟩
  · simpa using hasDerivAt_const t (0:ℝ)
  have e : Real.sqrt |t*t^3| = t^2 := by
    rw [show t*t^3 = (t^2)^2 by ring,abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)]
  dsimp only
  rw [e]
  simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 3
abbrev PeanoWithoutUniqueness := p178_l04 -- 178:3-5 The zero and cubic trajectories share initial data for a continuous non-Lipschitz field.

/- Translate the initial point to (0,0) and scale the time interval to [0,1].
   The field includes the time scale, including its sign for a backward solution. -/
def pathAt (s : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, s u
def grid (n j : ℕ) := j * precision n

structure Polygon (F : ℝ × ℝ → ℝ) (M : ℝ) (n k : ℕ) (s : ℝ → ℝ) : Prop where
  initial : s 0 = F (0,0)
  integrable : IntervalIntegrable s volume 0 (grid n k)
  bound : ∀ x ∈ Icc 0 (grid n k), |s x| ≤ M
  step : ∀ j < k, ∀ x ∈ Ioc (grid n j) (grid n (j+1)),
    s x = F (grid n j,pathAt s (grid n j))

variable {F : ℝ × ℝ → ℝ} {M : ℝ} {s : ℝ → ℝ} {n k : ℕ}
private theorem gridEnd (n : ℕ) : grid n (n+1) = 1 := by
  simp [grid,precision]; field_simp
private theorem gridMono (n : ℕ) : StrictMono (grid n) :=
  fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (sharp n)
private theorem gridPos (n i : ℕ) : 0 ≤ grid n i := mul_nonneg (Nat.cast_nonneg _) (sharp n).le
private theorem gridUnit (n : ℕ) {i : ℕ} (h : i ≤ n+1) : grid n i ∈ Icc (0:ℝ) 1 :=
  ⟨gridPos ..,((gridMono n).monotone h).trans_eq (gridEnd n)⟩
private theorem size (p : Polygon F M n k s) {t : ℝ} (h : t ∈ Icc 0 (grid n k)) :
    |pathAt s t| ≤ M*t := by
  simpa [pathAt,abs_of_nonneg h.1] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := s) (a := 0) (b := t) (C := M) (fun u hu => by
      rw [uIoc_of_le h.1] at hu; exact p.bound _ ⟨hu.1.le,hu.2.trans h.2⟩)

private theorem prefixPath (j : ℕ) (b : j ≤ k) (p : Polygon F M n (k+1) s)
    (t : ℝ) (ht : t ∈ Ioc (grid n j) (grid n (j+1))) :
    pathAt s t = pathAt s (grid n j) + (t-grid n j)*F (grid n j,pathAt s (grid n j)) := by
  have l := gridPos n j
  have r := ht.2.trans ((gridMono n).monotone (Nat.succ_le_succ b))
  have i : IntervalIntegrable s volume 0 (grid n j) := p.integrable.mono_set (by
    rw [uIcc_of_le l,uIcc_of_le (gridPos ..)]; exact Icc_subset_Icc_right (ht.1.le.trans r))
  have a : IntervalIntegrable s volume (grid n j) t := p.integrable.mono_set (by
    rw [uIcc_of_le ht.1.le,uIcc_of_le (gridPos ..)]; exact Icc_subset_Icc l r)
  unfold pathAt
  rw [← intervalIntegral.integral_add_adjacent_intervals i a]
  congr 1
  trans ∫ _u in grid n j..t, F (grid n j,pathAt s (grid n j))
  · exact intervalIntegral.integral_congr_Ioo_of_le ht.1.le
      (fun u hu => p.step _ (by omega) _ ⟨hu.1,hu.2.le.trans ht.2⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  rfl

theorem exercise_11_6_11_a (m : 0 < M)
    (h : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ Icc (-M) M, |F z| ≤ M) (n : ℕ) :
    ∃ s, Polygon F M n (n+1) s ∧ ∀ j ≤ n, ∀ t ∈ Ioc (grid n j) (grid n (j+1)),
      pathAt s t = pathAt s (grid n j) + (t-grid n j)*F (grid n j,pathAt s (grid n j)) := by
  have ext (k : ℕ) (hk : k ≤ n+1) : ∃ s, Polygon F M n k s := by
    induction k with
    | zero =>
      exact ⟨fun _ => F (0,0),rfl,intervalIntegrable_const,fun _ _ => h (0,0)
        ⟨⟨le_rfl,zero_le_one⟩,⟨neg_nonpos.mpr m.le,m.le⟩⟩,fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨s,p⟩ := ih (by omega)
      let b := grid n k
      let v := F (b,pathAt s b)
      let u := fun t => if t ≤ b then s t else v
      have hb : b ∈ Icc (0:ℝ) 1 := gridUnit n (by omega)
      have l := (gridMono n) (Nat.lt_succ_self k)
      have w : |v| ≤ M := h _ ⟨hb,abs_le.mp ((size p ⟨hb.1,le_rfl⟩).trans
        (mul_le_of_le_one_right m.le hb.2))⟩
      have e (t : ℝ) (ht : t ∈ Icc 0 b) : pathAt u t = pathAt s t := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht.1
        exact fun y hy => if_pos (hy.2.le.trans ht.2)
      refine ⟨u,(if_pos hb.1).trans p.initial,?_,fun t ht => ?_,?_⟩
      · have a : IntervalIntegrable u volume 0 b := p.integrable.congr_uIoo (by
          rw [uIoo_of_le hb.1]; exact fun t ht => (if_pos ht.2.le).symm)
        refine a.trans ((intervalIntegrable_const (c := v)).congr_uIoo ?_)
        rw [uIoo_of_le l.le]
        exact fun t ht => (if_neg ht.1.not_ge).symm
      · unfold u
        split
        · exact p.bound _ ⟨ht.1,by assumption⟩
        exact w
      intro j hj t ht
      have q : grid n j ≤ b := (gridMono n).monotone (by omega)
      rw [e _ ⟨gridPos ..,q⟩]
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|r
      · exact if_neg ht.1.not_ge
      exact (if_pos (ht.2.trans ((gridMono n).monotone r))).trans (p.step j r t ht)
  obtain ⟨s,p⟩ := ext (n+1) le_rfl
  exact ⟨s,p,fun j b => prefixPath j b p⟩
abbrev EulerConstruction := @exercise_11_6_11_a -- 178:13-47 Append a constant slope on each right-closed cell; integrating the step function produces the affine polygon.

private theorem deltaPath (p : Polygon F M n (n+1) s) (x y : Segment) :
    dist (pathAt s x) (pathAt s y) ≤ M*dist x y := by
  have it := p.integrable
  rw [gridEnd] at it
  have a : IntervalIntegrable s volume 0 y.val := it.mono_set (by
    rw [uIcc_of_le y.property.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right y.property.2)
  have q : uIcc y.val x.val ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc y.property x.property
  have b : IntervalIntegrable s volume y.val x.val := it.mono_set (by rwa [uIcc_of_le zero_le_one])
  rw [Real.dist_eq,pathAt,pathAt,← intervalIntegral.integral_add_adjacent_intervals a b,
    add_sub_cancel_left,Subtype.dist_eq,Real.dist_eq]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := y.val) (b := x.val) (C := M) (f := s) (fun t ht => by
      rw [Real.norm_eq_abs]; exact p.bound _ (by rw [gridEnd]; exact q (uIoc_subset_uIcc ht)))

variable {S : ℕ → ℝ → ℝ}
theorem exercise_11_6_11_b (m : 0 < M) (p : ∀ n, Polygon F M n (n+1) (S n)) :
    (∀ n, LipschitzWith ⟨M,m.le⟩ (fun x : Segment => pathAt (S n) x)) ∧
    (∀ n (x : Segment), |pathAt (S n) x| ≤ M) ∧
    ∃ g : C(Segment,ℝ), ∃ r : ℕ → ℕ, StrictMono r ∧
      TendstoUniformly (fun n (t : Segment) => pathAt (S (r n)) t) g atTop := by
  have l (n) : LipschitzWith ⟨M,m.le⟩ (fun x : Segment => pathAt (S n) x) :=
    LipschitzWith.of_dist_le_mul (deltaPath (p n))
  have b (n) (x : Segment) : |pathAt (S n) x| ≤ M :=
    (size (p n) (t := x.val) (by rw [gridEnd]; exact x.property)).trans
      (mul_le_of_le_one_right m.le x.property.2)
  let G (n) : C(Segment,ℝ) := ⟨_,(l n).continuous⟩
  exact ⟨l,b,(theorem_11_6_9 G (fun x => ⟨M,fun n => b n x⟩)
    (LipschitzWith.uniformEquicontinuous _ _ l)).2⟩
abbrev CompactPolygons := @exercise_11_6_11_b -- 178:48-52 A common speed and height bound give a uniformly convergent subsequence.

private theorem tag (p : Polygon F M n (n+1) s) (t : Segment) :
    ∃ u : Segment, dist u t ≤ precision n ∧ s t = F (u,pathAt s u) := by
  by_cases h : t.val = 0
  · exact ⟨t,by simp [(sharp n).le],by simp [h,p.initial,pathAt]⟩
  have a : ∃ k, t.val ≤ grid n k := ⟨n+1,by rw [gridEnd]; exact t.property.2⟩
  have b := Nat.find_spec a
  have c := Nat.find_min' a (show t.val ≤ grid n (n+1) by rw [gridEnd]; exact t.property.2)
  generalize e : Nat.find a = j at b c
  cases j with
  | zero => exact (h (le_antisymm (by simpa [grid] using b) t.property.1)).elim
  | succ i =>
    have l : grid n i < t.val := lt_of_not_ge (Nat.find_min a (show i < Nat.find a by omega))
    refine ⟨⟨_,gridUnit n (i := i) (by omega)⟩,?_,p.step i (by omega) _ ⟨l,b⟩⟩
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr l)]
    unfold grid at b ⊢; push_cast at b; linarith

variable {r : ℕ → ℕ} {g : C(Segment,ℝ)}
theorem p178_l66_field {a b c d : ℝ} (h : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    UniformContinuousOn F (Icc a b ×ˢ Icc c d) :=
  (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h
abbrev UniformRectangleField := @p178_l66_field -- 178:66-66 The field has a single modulus on the whole initial rectangle.

theorem p178_l66 (m : 0 < M) (p : ∀ n, Polygon F M n (n+1) (S n))
    (c : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (-M) M)) (hr : StrictMono r)
    (h : TendstoUniformly (fun n (t : Segment) => pathAt (S (r n)) t) g atTop) :
    (∀ t, |g t| ≤ M) ∧ TendstoUniformly (fun n (t : Segment) => S (r n) t)
      (fun t => F (t,g t)) atTop := by
  have b := (exercise_11_6_11_b m p).2.1
  have k (t) : |g t| ≤ M :=
    le_of_tendsto (h.tendsto_at t).abs (Eventually.of_forall fun n => b (r n) t)
  refine ⟨k,Metric.tendstoUniformly_iff.mpr fun ε e => ?_⟩
  obtain ⟨δ,d,w⟩ := Metric.uniformContinuousOn_iff.mp
    (p178_l66_field c) ε e
  obtain ⟨η,j,a⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (δ/2) (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp h (δ/2) (by positivity),
    (fade.comp hr.tendsto_atTop).eventually (gt_mem_nhds (lt_min d j))] with n hn l t
  obtain ⟨u,hu,z⟩ := tag (p (r n)) t
  rw [z]
  apply w _ ⟨t.property,abs_le.mp (k t)⟩ _ ⟨u.property,abs_le.mp (b _ u)⟩
  rw [Prod.dist_eq,max_lt_iff]
  have v := lt_min_iff.mp (hu.trans_lt l)
  refine ⟨by simpa [Subtype.dist_eq,dist_comm] using v.1,?_⟩
  exact (dist_triangle _ (g u) _).trans_lt (by linarith [a v.2,dist_comm (g u) (g t),hn u])
abbrev ConvergingFrozenSlopes := @p178_l66 -- 178:66-66 Compact uniform continuity and vanishing mesh turn polygon convergence into uniform convergence of slopes.

theorem exercise_11_6_11_c (m : 0 < M) (p : ∀ n, Polygon F M n (n+1) (S n))
    (c : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (-M) M)) (hr : StrictMono r)
    (h : TendstoUniformly (fun n (t : Segment) => pathAt (S (r n)) t) g atTop) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ ∀ x : Segment,
      Tendsto (fun n => pathAt (S (r n)) x) atTop (𝓝 (∫ t in (0:ℝ)..x.val, F (t,G t))) ∧
      G x = g x ∧ HasDerivAt G (F (x,G x)) x := by
  obtain ⟨b,t⟩ := p178_l66 m p c hr h
  let v := fun y : ℝ => F ((clamp y).val,g (clamp y))
  have a : Continuous v :=
    c.comp_continuous (continuous_projIcc.subtype_val.prodMk (g.continuous.comp continuous_projIcc))
      (fun y => ⟨(clamp y).property,abs_le.mp (b _)⟩)
  have eq (x : Segment) : pathAt v x = g x := by
    apply tendsto_nhds_unique _ (h.tendsto_at x)
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp t (ε/2) (by positivity)] with n hn
    have j := (p (r n)).integrable
    rw [gridEnd] at j
    have i : IntervalIntegrable (S (r n)) volume 0 x.val := j.mono_set (by
      rw [uIcc_of_le x.property.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right x.property.2)
    rw [dist_comm,dist_eq_norm,pathAt,pathAt,← intervalIntegral.integral_sub
      (a.intervalIntegrable _ _) i]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans_lt ?_
    · intro y hy
      rw [uIoc_of_le x.property.1] at hy
      have w : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2.trans x.property.2⟩
      simpa [dist_eq_norm,v,clamp,Set.projIcc_of_mem _ w] using (hn ⟨y,w⟩).le
    rw [sub_zero,abs_of_nonneg x.property.1]; nlinarith [x.property.2]
  have w (x : Segment) : v x = F (x,pathAt v x) := by simp [v,eq,clamp]
  refine ⟨pathAt v,by simp [pathAt],fun x => ⟨?_,eq x,?_⟩⟩
  · rw [intervalIntegral.integral_congr_Ioo_of_le x.property.1 (g := v)
      (fun y hy => (w ⟨y,hy.1.le,hy.2.le.trans x.property.2⟩).symm)]
    change Tendsto _ _ (𝓝 (pathAt v x))
    rw [eq]; exact h.tendsto_at x
  rw [← w]
  exact intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable _ _)
    a.aestronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt
abbrev EulerLimitEquation := @exercise_11_6_11_c -- 178:53-66 Integrate the uniform slope error and use a continuous extension of the limiting field for endpoint derivatives.

private theorem unitSolution (m : 0 < M) (c : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc (-M) M))
    (b : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ Icc (-M) M, |F z| ≤ M) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M ∧ HasDerivAt f (F (t,f t)) t := by
  choose S p _ using exercise_11_6_11_a m b
  obtain ⟨g,r,hr,h⟩ := (exercise_11_6_11_b m p).2.2
  obtain ⟨G,z,k⟩ := exercise_11_6_11_c m p c hr h
  refine ⟨G,z,fun t ht => ⟨?_,(k ⟨t,ht⟩).2.2⟩⟩
  simpa only [(k ⟨t,ht⟩).2.1] using (p178_l66 m p c hr h).1 ⟨t,ht⟩

theorem exercise_11_6_11_d {a b c d x y : ℝ} (i : x ∈ Ioo a b) (j : y ∈ Ioo c d)
    (u : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ∃ h : ℝ, 0 < h ∧ Icc (x-h) (x+h) ⊆ Icc a b ∧ ∃ f : ℝ → ℝ, f x = y ∧
      ∀ t ∈ Icc (x-h) (x+h), f t ∈ Icc c d ∧ HasDerivAt f (F (t,f t)) t := by
  obtain ⟨B,k⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image u.norm
  let A := min (x-a) (b-x)
  let R := min (y-c) (d-y)
  have ra : 0 < A := lt_min (sub_pos.mpr i.1) (sub_pos.mpr i.2)
  have rr : 0 < R := lt_min (sub_pos.mpr j.1) (sub_pos.mpr j.2)
  let h := min A (R/(|B|+1))
  have hp : 0 < h := lt_min ra (by positivity)
  have ha : h ≤ A := min_le_left ..
  have hb : h*(|B|+1) ≤ R := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have xwin (t : ℝ) (ht : |t-x| ≤ h) : t ∈ Icc a b := by
    have w := le_min_iff.mp ha
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,w.1,w.2]
  have ywin (z : ℝ) (hz : |z| ≤ R) : y+z ∈ Icc c d := by
    have w := le_min_iff.mp hz
    constructor <;> linarith [w.1,w.2,neg_le_abs z,le_abs_self z]
  have branch (s : ℝ) (e : |s| = h) :
      ∃ q : ℝ → ℝ, q x = y ∧ ∀ t : ℝ, (t-x)/s ∈ Icc (0:ℝ) 1 →
        q t ∈ Icc c d ∧ HasDerivAt q (F (t,q t)) t := by
    let L := fun w : ℝ × ℝ => (x+s*w.1,y+w.2)
    have l : MapsTo L (Icc (0:ℝ) 1 ×ˢ Icc (-R) R) (Icc a b ×ˢ Icc c d) := by
      intro w hw
      refine ⟨xwin _ ?_,ywin _ (abs_le.mpr hw.2)⟩
      change |x+s*w.1-x| ≤ h
      rw [add_sub_cancel_left,abs_mul,e,abs_of_nonneg hw.1.1]
      exact mul_le_of_le_one_right hp.le hw.1.2
    obtain ⟨v,v0,hv⟩ := unitSolution (F := fun w => s*F (L w)) rr
      (continuousOn_const.mul (u.comp (by unfold L; fun_prop) l)) (fun w hw => by
        have t : |F (L w)| ≤ B := k (mem_image_of_mem _ (l hw))
        rw [abs_mul,e]
        nlinarith [t.trans (le_abs_self B)])
    have ne : s ≠ 0 := abs_pos.mp (by rwa [e])
    refine ⟨fun t => y+v ((t-x)/s),by simp [v0],fun t ht => ⟨ywin _ (hv _ ht).1,?_⟩⟩
    have z := ((hv _ ht).2.comp t (((hasDerivAt_id' t).sub_const x).div_const s)).const_add y
    simpa [L,mul_div_cancel₀ _ ne,ne,Function.comp_def,mul_assoc,mul_left_comm,show ∀ w, s*(w*s⁻¹) = w by intro w; field_simp] using z
  obtain ⟨f,z,hf⟩ := branch h (abs_of_pos hp)
  obtain ⟨g,w,hg⟩ := branch (-h) (by rw [abs_neg,abs_of_pos hp])
  let q := fun t => if t < x then g t else f t
  have eq : q x = y := by simp [q,z]
  refine ⟨h,hp,fun t ht => xwin _ (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩),
    q,eq,fun t ht => ?_⟩
  rcases lt_trichotomy t x with r|r|r
  · obtain ⟨b₁,b₂⟩ := hg t ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
      (div_le_iff_of_neg (by linarith)).mpr (by linarith [ht.1])⟩
    rw [show q t = g t from if_pos r]
    exact ⟨b₁,b₂.congr_of_eventuallyEq ((gt_mem_nhds r : ∀ᶠ u in 𝓝 t, u < x).mono
      fun _ hu => if_pos hu)⟩
  · subst t
    have l := (hg x (by simp)).2
    have r := (hf x (by simp)).2
    rw [w] at l
    rw [z] at r
    rw [eq]
    refine ⟨⟨j.1.le,j.2.le⟩,?_⟩
    have a₁ : HasDerivWithinAt q (F (x,y)) (Iio x) x :=
      l.hasDerivWithinAt.congr (fun _ ht => if_pos ht) (eq.trans w.symm)
    have a₂ : HasDerivWithinAt q (F (x,y)) (Ici x) x :=
      r.hasDerivWithinAt.congr (fun _ ht => if_neg (not_lt.mpr ht)) (eq.trans z.symm)
    simpa [hasDerivWithinAt_univ] using a₁.union a₂
  obtain ⟨b₁,b₂⟩ := hf t ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith [ht.2])⟩
  rw [show q t = f t from if_neg r.not_gt]
  exact ⟨b₁,b₂.congr_of_eventuallyEq ((lt_mem_nhds r : ∀ᶠ u in 𝓝 t, x < u).mono
    fun _ hu => if_neg hu.not_gt)⟩
abbrev TwoSidedPeano := @exercise_11_6_11_d -- 178:3-67 Scale by either sign of one common time step; the two solutions meet with identical derivatives at the initial point.

end Lebl.BasicAnalysis2.Chapter11
