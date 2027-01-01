import Abbott.UnderstandingAnalysis.Chapter07.Partitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Lebesgue's criterion. Close sums make the step functions above and below `f` meet
almost everywhere, which forces continuity there. Conversely the step functions of
fine tagged partitions converge to `f` wherever it is continuous, so dominated
convergence gives the integral.
-/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

variable {a b z I M : ℝ} {f : ℝ → ℝ} {n : ℕ} {p t : ℕ → ℝ}

def AlmostContinuous (f : ℝ → ℝ) (a b : ℝ) : Prop := ∀ᵐ z, z ∈ Ioo a b → ContinuousAt f z

/-! ### Close sums force continuity -/

theorem almostContinuousOfClose (h : GloballyBoundedOn f (Icc a b))
    (k : ∀ ε : ℝ, 0 < ε → ∃ n p m q, IntervalPartition a b n p ∧ IntervalPartition a b m q ∧
      UpperSum f m q-LowerSum f n p < ε) : AlmostContinuous f a b := by
  choose N P M Q hP hQ hS using fun i : ℕ => k (1/((i:ℝ)+1)) (by positivity)
  let lo (i : ℕ) := stepFunction (N i) (P i) fun j => sInf (f '' Icc (P i j) (P i (j+1)))
  let hi (i : ℕ) := stepFunction (M i) (Q i) fun j => sSup (f '' Icc (Q i j) (Q i (j+1)))
  have off : ∀ᵐ z, ∀ i, z ∉ range (P i) ∧ z ∉ range (Q i) :=
    ae_all_iff.mpr fun i => (offPoints (P i)).and (offPoints (Q i))
  have pos (i : ℕ) : 0 ≤ᵐ[volume] fun z => hi i z-lo i z := by
    filter_upwards [off] with z o
    by_cases l : z ∈ Ioo a b
    · obtain ⟨r,hr,u⟩ := findCell (hP i) l (o i).1
      obtain ⟨s,hs,x⟩ := findCell (hQ i) l (o i).2
      change 0 ≤ hi i z-lo i z
      simp only [hi,lo,stepsOnCell (hP i) hr u,stepsOnCell (hQ i) hs x,sub_nonneg]
      exact (valueBounds h (cellSubset (hP i) hr) (Ioo_subset_Icc_self u)).1.trans
        (valueBounds h (cellSubset (hQ i) hs) (Ioo_subset_Icc_self x)).2
    · simp [hi,lo,stepsOutside (hP i) l,stepsOutside (hQ i) l]
  have small (i : ℕ) : ∫⁻ z, ENNReal.ofReal (hi i z-lo i z) ≤ ENNReal.ofReal (1/((i:ℝ)+1)) := by
    have L : Integrable fun z => hi i z-lo i z := (stepsIntegrable ..).sub (stepsIntegrable ..)
    rw [← ofReal_integral_eq_lintegral_ofReal L (pos i),
      integral_sub (stepsIntegrable ..) (stepsIntegrable ..),stepsIntegral (hQ i),stepsIntegral (hP i)]
    exact ENNReal.ofReal_le_ofReal (hS i).le
  have meas (i : ℕ) : Measurable fun z => ENNReal.ofReal (hi i z-lo i z) :=
    ((stepsMeasurable ..).sub (stepsMeasurable ..)).ennreal_ofReal
  have zero : ∫⁻ z, liminf (fun i => ENNReal.ofReal (hi i z-lo i z)) atTop = 0 := by
    refine le_antisymm ((lintegral_liminf_le meas).trans ?_) zero_le
    have lim : Tendsto (fun i : ℕ => ENNReal.ofReal (1/((i:ℝ)+1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact (liminf_le_liminf (.of_forall small)).trans lim.liminf_eq.le
  filter_upwards [off,(lintegral_eq_zero_iff (Measurable.liminf meas)).mp zero] with z o e l
  refine Metric.continuousAt_iff'.mpr fun ε pos => ?_
  have e' : liminf (fun i => ENNReal.ofReal (hi i z-lo i z)) atTop < ENNReal.ofReal ε := by
    rw [show liminf (fun i => ENNReal.ofReal (hi i z-lo i z)) atTop = 0 from e]
    exact ENNReal.ofReal_pos.mpr pos
  obtain ⟨i,d⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) e').exists
  rw [ENNReal.ofReal_lt_ofReal_iff pos] at d
  obtain ⟨r,hr,u⟩ := findCell (hP i) l (o i).1
  obtain ⟨s,hs,x⟩ := findCell (hQ i) l (o i).2
  simp only [hi,lo,stepsOnCell (hP i) hr u,stepsOnCell (hQ i) hs x] at d
  filter_upwards [Ioo_mem_nhds u.1 u.2,Ioo_mem_nhds x.1 x.2] with y y1 y2
  have A := valueBounds h (cellSubset (hP i) hr) (Ioo_subset_Icc_self u)
  have B := valueBounds h (cellSubset (hP i) hr) (Ioo_subset_Icc_self y1)
  have C := valueBounds h (cellSubset (hQ i) hs) (Ioo_subset_Icc_self x)
  have D := valueBounds h (cellSubset (hQ i) hs) (Ioo_subset_Icc_self y2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [A.1,B.1,C.2,D.2]

/-! ### Continuity almost everywhere gives the integral -/

theorem stepsConverge {N : ℕ → ℕ} {P T : ℕ → ℕ → ℝ} {δ : ℕ → ℝ} (d : Tendsto δ atTop (𝓝 0))
    (h : ∀ i, IntervalPartition a b (N i) (P i)) (k : ∀ i, MeshBelow (N i) (P i) (δ i))
    (l : ∀ i, TagsOn (N i) (P i) (T i)) (r : ∀ i, z ∉ range (P i)) (s : z ∈ Ioo a b)
    (x : ContinuousAt f z) :
    Tendsto (fun i => stepFunction (N i) (P i) (fun j => f (T i j)) z) atTop (𝓝 (f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  obtain ⟨η,hη,H⟩ := Metric.continuousAt_iff.mp x ε pos
  filter_upwards [d.eventually (gt_mem_nhds hη)] with i hi
  obtain ⟨j,hj,u⟩ := findCell (h i) s (r i)
  rw [stepsOnCell (h i) hj u]
  apply H
  rw [Real.dist_eq,abs_lt]
  have A := l i j hj
  have B := k i j hj
  constructor <;> linarith [A.1,A.2,u.1,u.2]

private theorem stepsBound (h : IntervalPartition a b n p) (k : TagsOn n p t)
    (l : ∀ x ∈ Icc a b, |f x| ≤ M) (r : z ∉ range p) :
    ‖stepFunction n p (fun j => f (t j)) z‖ ≤ (Ioo a b).indicator (fun _ => M) z := by
  by_cases s : z ∈ Ioo a b
  · obtain ⟨j,hj,u⟩ := findCell h s r
    rw [stepsOnCell h hj u,indicator_of_mem s]
    exact l _ (cellSubset h hj (k j hj))
  · rw [stepsOutside h s,indicator_of_notMem s,norm_zero]

private theorem sumsConverge {N : ℕ → ℕ} {P T : ℕ → ℕ → ℝ} {δ : ℕ → ℝ} (e : a < b)
    (d : Tendsto δ atTop (𝓝 0)) (h : ∀ i, IntervalPartition a b (N i) (P i))
    (k : ∀ i, MeshBelow (N i) (P i) (δ i)) (l : ∀ i, TagsOn (N i) (P i) (T i))
    (B : GloballyBoundedOn f (Icc a b)) (w : AlmostContinuous f a b) :
    AEStronglyMeasurable f (volume.restrict (Ioo a b)) ∧
    Tendsto (fun i => TaggedSum f (N i) (P i) (T i)) atTop (𝓝 (∫ x in a..b, f x)) := by
  obtain ⟨M,B⟩ := B
  have off : ∀ᵐ z, ∀ i, z ∉ range (P i) := ae_all_iff.mpr fun i => offPoints (P i)
  have lim : ∀ᵐ z, Tendsto (fun i => stepFunction (N i) (P i) (fun j => f (T i j)) z) atTop
      (𝓝 ((Ioo a b).indicator f z)) := by
    filter_upwards [off,w] with z o c
    by_cases s : z ∈ Ioo a b
    · rw [indicator_of_mem s]; exact stepsConverge d h k l o s (c s)
    · rw [indicator_of_notMem s]
      exact tendsto_const_nhds.congr fun i => (stepsOutside (h i) s).symm
  have meas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (stepsMeasurable (N i) (P i) fun j => f (T i j)).aestronglyMeasurable) lim
  refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_Ioo).mp meas,?_⟩
  have D := tendsto_integral_of_dominated_convergence ((Ioo a b).indicator fun _ => M)
    (fun i => (stepsMeasurable (N i) (P i) fun j => f (T i j)).aestronglyMeasurable)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo)
    (fun i => off.mono fun z o => stepsBound (h i) (l i) B (o i)) lim
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le e.le] at D
  exact D.congr fun i => stepsIntegral (h i) _

theorem almostContinuousIntegral (e : a < b) (B : GloballyBoundedOn f (Icc a b))
    (w : AlmostContinuous f a b) : HasRiemannIntegral f a b (∫ x in a..b, f x) := by
  refine ⟨e,fun ε pos => ?_⟩
  by_contra! H
  choose N P T h k l r using fun i : ℕ => H (1/((i:ℝ)+1)) (by positivity)
  have L := (sumsConverge e tendsto_one_div_add_atTop_nhds_zero_nat h k l B w).2
  obtain ⟨i,s⟩ := (L.eventually (Metric.ball_mem_nhds _ pos)).exists
  exact (r i).not_gt s

theorem almostContinuousMeasurable (e : a < b) (B : GloballyBoundedOn f (Icc a b))
    (w : AlmostContinuous f a b) : IntervalIntegrable f volume a b := by
  choose N P h k using fun i : ℕ => finePartition e (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  have m := (sumsConverge (T := P) e tendsto_one_div_add_atTop_nhds_zero_nat h k
    (fun i j hj => left_mem_Icc.mpr ((h i).2.2.2 j hj).le) B w).1
  obtain ⟨M,B⟩ := B
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le e.le]
  exact Integrable.of_bound m M ((ae_restrict_iff' measurableSet_Ioo).mpr
    (.of_forall fun x k => B x (Ioo_subset_Icc_self k)))

/-! ### Integrable functions are bounded with close sums -/

theorem taggedLimitUnique {J : ℝ} (h : HasRiemannIntegral f a b I)
    (k : HasRiemannIntegral f a b J) : I = J := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨δ,d,H⟩ := h.2 _ (half_pos pos)
  obtain ⟨η,e,K⟩ := k.2 _ (half_pos pos)
  obtain ⟨n,p,l,m⟩ := finePartition h.1 (lt_min d e)
  have s : TagsOn n p p := fun i hi => left_mem_Icc.mpr (l.2.2.2 i hi).le
  have A := H n p p l (fun i hi => (m i hi).trans_le (min_le_left ..)) s
  have B := K n p p l (fun i hi => (m i hi).trans_le (min_le_right ..)) s
  rw [abs_sub_comm] at A
  have := abs_sub_le I (TaggedSum f n p p) J
  linarith

theorem integrableBounded (h : RiemannIntegrable f a b) : GloballyBoundedOn f (Icc a b) := by
  obtain ⟨I,e,h⟩ := h
  obtain ⟨δ,d,H⟩ := h 1 one_pos
  obtain ⟨n,p,k,l⟩ := finePartition e d
  have s : TagsOn n p p := fun i hi => left_mem_Icc.mpr (k.2.2.2 i hi).le
  let C (i : ℕ) := |f (p i)|+2/(p (i+1)-p i)
  have key (i : ℕ) (hi : i < n) (x : ℝ) (hx : x ∈ Icc (p i) (p (i+1))) : |f x| ≤ C i := by
    have pos := sub_pos.mpr (k.2.2.2 i hi)
    have u : TagsOn n p (Function.update p i x) := fun j hj => by
      rcases eq_or_ne j i with rfl|ne
      · simpa using hx
      · simpa [ne] using s j hj
    have E : TaggedSum f n p (Function.update p i x)-TaggedSum f n p p =
        (p (i+1)-p i)*(f x-f (p i)) := by
      rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
      · simp; ring
      · intro j _ ne; simp [ne]
      · exact fun c => (c (Finset.mem_range.mpr hi)).elim
    have A := abs_lt.mp (H n p _ k l u)
    have B := abs_lt.mp (H n p p k l s)
    have D : |(p (i+1)-p i)*(f x-f (p i))| ≤ 2 := by
      rw [← E,abs_le]; constructor <;> linarith [A.1,A.2,B.1,B.2]
    rw [abs_mul,abs_of_pos pos,mul_comm,← le_div_iff₀ pos] at D
    have := abs_sub_abs_le_abs_sub (f x) (f (p i))
    change _ ≤ |f (p i)|+_; linarith
  have nn (i) (hi : i ∈ Finset.range n) : 0 ≤ C i := by
    have := sub_pos.mpr (k.2.2.2 i (Finset.mem_range.mp hi)); positivity
  refine ⟨(∑ i ∈ Finset.range n, C i)+|f b|,fun x hx => ?_⟩
  have S := Finset.sum_nonneg nn
  rcases hx.2.eq_or_lt with rfl|r
  · linarith
  obtain ⟨i,hi,y⟩ := halfOpenCell k ⟨hx.1,r⟩
  have := Finset.single_le_sum nn (Finset.mem_range.mpr hi)
  linarith [key i hi x (Ico_subset_Icc_self y),abs_nonneg (f b)]

theorem gapPartition (h : RiemannIntegrable f a b) {ε : ℝ} (pos : 0 < ε) :
    ∃ n p, IntervalPartition a b n p ∧ UpperSum f n p-LowerSum f n p < ε := by
  have B := integrableBounded h
  obtain ⟨I,e,h⟩ := h
  have len := sub_pos.mpr e
  obtain ⟨δ,d,H⟩ := h (ε/4) (by positivity)
  obtain ⟨n,p,k,l⟩ := finePartition e d
  refine ⟨n,p,k,?_⟩
  have η : 0 < ε/4/(b-a) := by positivity
  have ne (i) (hi : i < n) := (nonempty_Icc.mpr (k.2.2.2 i hi).le).image f
  have hiTag (i : ℕ) : ∃ x, i < n → x ∈ Icc (p i) (p (i+1)) ∧
      sSup (f '' Icc (p i) (p (i+1)))-ε/4/(b-a) < f x := by
    by_cases c : i < n
    · obtain ⟨_,⟨x,u,rfl⟩,v⟩ := exists_lt_of_lt_csSup (ne i c) (sub_lt_self _ η)
      exact ⟨x,fun _ => ⟨u,v⟩⟩
    · exact ⟨0,fun c' => (c c').elim⟩
  have loTag (i : ℕ) : ∃ x, i < n → x ∈ Icc (p i) (p (i+1)) ∧
      f x < sInf (f '' Icc (p i) (p (i+1)))+ε/4/(b-a) := by
    by_cases c : i < n
    · obtain ⟨_,⟨x,u,rfl⟩,v⟩ := exists_lt_of_csInf_lt (ne i c) (lt_add_of_pos_right _ η)
      exact ⟨x,fun _ => ⟨u,v⟩⟩
    · exact ⟨0,fun c' => (c c').elim⟩
  choose t ht using hiTag
  choose u hu using loTag
  have total : ∑ i ∈ Finset.range n, (p (i+1)-p i)*(ε/4/(b-a)) = ε/4 := by
    rw [← Finset.sum_mul,partitionLength k]; field_simp
  have T : UpperSum f n p-ε/4 ≤ TaggedSum f n p t := by
    rw [UpperSum,← total,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have r := Finset.mem_range.mp hi
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ht i r).2.le (sub_nonneg.mpr (k.2.2.2 i r).le)
  have U : TaggedSum f n p u ≤ LowerSum f n p+ε/4 := by
    rw [LowerSum,← total,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have r := Finset.mem_range.mp hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hu i r).2.le (sub_nonneg.mpr (k.2.2.2 i r).le)
  have X := abs_lt.mp (H n p t k l fun i hi => (ht i hi).1)
  have Y := abs_lt.mp (H n p u k l fun i hi => (hu i hi).1)
  linarith [X.2,Y.1]

/-! ### The criterion and its consequences -/

theorem integrableAlmostContinuous (h : RiemannIntegrable f a b) : AlmostContinuous f a b :=
  almostContinuousOfClose (integrableBounded h) fun _ e =>
    let ⟨n,p,k,l⟩ := gapPartition h e; ⟨n,p,n,p,k,k,l⟩

theorem integrableIff (e : a < b) :
    RiemannIntegrable f a b ↔ GloballyBoundedOn f (Icc a b) ∧ AlmostContinuous f a b :=
  ⟨fun h => ⟨integrableBounded h,integrableAlmostContinuous h⟩,
    fun h => ⟨_,almostContinuousIntegral e h.1 h.2⟩⟩

theorem taggedValue (h : HasRiemannIntegral f a b I) :
    IntervalIntegrable f volume a b ∧ I = ∫ x in a..b, f x := by
  have k := (integrableIff h.1).mp ⟨I,h⟩
  exact ⟨almostContinuousMeasurable h.1 k.1 k.2,
    taggedLimitUnique h (almostContinuousIntegral h.1 k.1 k.2)⟩

theorem riemannIntegral_iff (h : RiemannIntegrable f a b) :
    HasRiemannIntegral f a b I ↔ I = ∫ x in a..b, f x := by
  obtain ⟨J,h⟩ := h
  exact ⟨fun k => (taggedValue k).2,fun k => by rwa [k,← (taggedValue h).2]⟩

theorem darbouxIffRiemann : DarbouxIntegrable f a b ↔ RiemannIntegrable f a b := by
  constructor
  · intro h
    exact (integrableIff h.1).mpr ⟨h.2.1,almostContinuousOfClose h.2.1 fun _ e => closeSums h e⟩
  · intro h
    obtain ⟨I,k⟩ := h
    have B := integrableBounded ⟨I,k⟩
    exact ⟨k.1,B,equalOfGaps k.1 B fun _ e => gapPartition ⟨I,k⟩ e⟩

theorem sumsAround (i : IntervalIntegrable f volume a b) (B : GloballyBoundedOn f (Icc a b))
    (k : IntervalPartition a b n p) :
    LowerSum f n p ≤ ∫ x in a..b, f x ∧ ∫ x in a..b, f x ≤ UpperSum f n p := by
  have e : a ≤ b := k.2.1 ▸ k.2.2.1 ▸ pointsMonotone k n.zero_le le_rfl
  have E : ∫ x in a..b, f x = ∫ x, (Ioo a b).indicator f x := by
    rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le e]
  have i' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le e).mp i).integrable_indicator
    measurableSet_Ioo
  have key : ∀ᵐ z, stepFunction n p (fun j => sInf (f '' Icc (p j) (p (j+1)))) z ≤ (Ioo a b).indicator f z ∧
      (Ioo a b).indicator f z ≤ stepFunction n p (fun j => sSup (f '' Icc (p j) (p (j+1)))) z := by
    filter_upwards [offPoints p] with z o
    by_cases s : z ∈ Ioo a b
    · obtain ⟨j,hj,u⟩ := findCell k s o
      rw [stepsOnCell k hj u,stepsOnCell k hj u,indicator_of_mem s]
      exact valueBounds B (cellSubset k hj) (Ioo_subset_Icc_self u)
    · simp [stepsOutside k s,indicator_of_notMem s]
  rw [E,LowerSum,UpperSum,← stepsIntegral k,← stepsIntegral k]
  exact ⟨integral_mono_ae (stepsIntegrable ..) i' (key.mono fun _ h => h.1),
    integral_mono_ae i' (stepsIntegrable ..) (key.mono fun _ h => h.2)⟩

theorem darbouxValues (h : RiemannIntegrable f a b) :
    UpperIntegral f a b = LowerIntegral f a b ∧ LowerIntegral f a b = ∫ x in a..b, f x := by
  obtain ⟨r,B,e⟩ := darbouxIffRiemann.mpr h
  have i := (taggedValue h.choose_spec).1
  have H := integralBounds r B
  refine ⟨e.symm,le_antisymm (H.1.2 ?_) (e ▸ H.2.2 ?_)⟩ <;> rintro _ ⟨n,p,k,rfl⟩
  · exact (sumsAround i B k).1
  · exact (sumsAround i B k).2

theorem discontinuitiesNull : AlmostContinuous f a b ↔
    volume {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} = 0 := by
  constructor
  · intro h
    refine measure_mono_null (fun x k => ?_) (measure_union_null (ae_iff.mp h)
      ((toFinite {a,b}).measure_zero volume))
    by_cases c : x ∈ Ioo a b
    · exact .inl fun w => k.2 (w c).continuousWithinAt
    · refine .inr ?_
      by_contra q
      rw [mem_insert_iff,mem_singleton_iff,not_or] at q
      exact c ⟨k.1.1.lt_of_ne' q.1,k.1.2.lt_of_ne q.2⟩
  · intro h
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x k c
    by_contra w
    exact k ⟨Ioo_subset_Icc_self c,fun v => w (v.continuousAt (Icc_mem_nhds c.1 c.2))⟩

theorem countableJumpsIntegrable (e : a < b) (h : GloballyBoundedOn f (Icc a b))
    (k : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Countable) :
    RiemannIntegrable f a b :=
  (integrableIff e).mpr ⟨h,discontinuitiesNull.mpr (k.measure_zero _)⟩

theorem continuousIntegral (e : a < b) (h : ContinuousOn f (Icc a b)) :
    HasRiemannIntegral f a b (∫ x in a..b, f x) := by
  obtain ⟨M,k⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact almostContinuousIntegral e ⟨M,k⟩
    (.of_forall fun x c => h.continuousAt (Icc_mem_nhds c.1 c.2))

end Abbott.UnderstandingAnalysis.Chapter07
