import Zorich.MathematicalAnalysis1.Chapter06.IntegralProblems

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory
variable {a b C : ℝ} {f : ℝ → ℝ}

lemma local_extrema (B : ∀ x ∈ Icc a b, |f x| ≤ C) (p : Division a b) {i} (h : i < p.n) :
    -C ≤ low f p i ∧ low f p i ≤ high f p i ∧ high f p i ≤ C := by
  have ne := (nonempty_Icc.mpr (p.inc i h).le).image f
  obtain ⟨l,u⟩ := bounds ⟨C,B⟩ p h (left_mem_Icc.mpr (p.inc i h).le)
  exact ⟨le_csInf ne (by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (B x (inside p h hx))).1),
    l.trans u,csSup_le ne (by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (B x (inside p h hx))).2)⟩

lemma local_mono (B : Bounded f a b) {p q : Division a b} {i j} (h : i < p.n) (k : j < q.n)
    (s : cell q j ⊆ cell p i) :
    low f p i ≤ low f q j ∧ high f q j ≤ high f p i := by
  have ne := (nonempty_Icc.mpr (q.inc j k).le).image f
  exact ⟨le_csInf ne (by rintro _ ⟨x,hx,rfl⟩; exact (bounds B p h (s hx)).1),
    csSup_le ne (by rintro _ ⟨x,hx,rfl⟩; exact (bounds B p h (s hx)).2)⟩

def excess (f : ℝ → ℝ) (p q : Division a b) (x : ℝ) :=
  max (max (stair p (low f p) x - stair q (low f q) x)
    (stair q (high f q) x - stair p (high f p) x)) 0

def cutInside (p q : Division a b) (i : ℕ) :=
  ∃ k ≤ q.n, q.x k ∈ Ioo (p.x i) (p.x (i+1))

open scoped Classical in
-- 367:30-45 exercise RefinedExtrema | New cuts in old open cells determine the affected width. Integrate the pointwise changes of the two stair functions.
theorem exercise_6_1_1_b (h : Bounded f a b) {p q : Division a b} (r : p356_l32 p q) :
    let W := (sSup (f '' Icc a b)-sInf (f '' Icc a b))*
      (∑ i ∈ (Finset.range p.n).filter (cutInside p q), dx p i)
    weight p (high f p)-weight q (high f q) ∈ Icc 0 W ∧
    weight q (low f q)-weight p (low f p) ∈ Icc 0 W := by
  intro W
  let M := sSup (f '' Icc a b)-sInf (f '' Icc a b)
  let v := fun i => if cutInside p q i then M else 0
  have V : W = ∫ x in Ioc a b, stair p v x := by
    rw [(stair_int p _).2]; simp [weight,W,M,v,Finset.sum_filter,Finset.mul_sum,ite_mul]
  have H (x) (hx : x ∈ Ioc a b) :
      stair p (high f p) x-stair q (high f q) x ∈ Icc 0 (stair p v x) ∧
      stair q (low f q) x-stair p (low f p) x ∈ Icc 0 (stair p v x) := by
    obtain ⟨i,hi,xi⟩ := locate p hx
    obtain ⟨j,hj,xj⟩ := locate q hx
    obtain ⟨l,hl,el⟩ := r (mem_image_of_mem _ (show i ∈ Iic p.n from hi.le))
    obtain ⟨k,hk,ek⟩ := r (mem_image_of_mem _ (show i+1 ∈ Iic p.n from hi))
    have left : p.x i ≤ q.x j := by
      rw [← el]; apply nodes q _ hj.le
      by_contra! z; linarith [nodes q z hl,xi.1,xj.2]
    have right : q.x (j+1) ≤ p.x (i+1) := by
      rw [← ek]; apply nodes q _ hk
      by_contra! z; linarith [nodes q (show k ≤ j by omega) hj.le,xi.2,xj.1]
    obtain ⟨l₁,r₁⟩ := local_mono h hi hj (Icc_subset_Icc left right)
    simp only [stair_at p _ hi xi,stair_at q _ hj xj,mem_Icc,v]
    by_cases e : cutInside p q i
    · rw [if_pos e]
      obtain ⟨C,B⟩ := h
      have a₁ : sInf (f '' Icc a b) ≤ low f p i :=
        le_csInf ((nonempty_Icc.mpr (p.inc i hi).le).image f) (by
          rintro _ ⟨t,ht,rfl⟩
          exact csInf_le ⟨-C,by rintro _ ⟨s,hs,rfl⟩; exact (abs_le.mp (B s hs)).1⟩
            ⟨t,inside p hi ht,rfl⟩)
      have a₂ : high f p i ≤ sSup (f '' Icc a b) :=
        csSup_le ((nonempty_Icc.mpr (p.inc i hi).le).image f) (by
          rintro _ ⟨t,ht,rfl⟩
          exact le_csSup ⟨C,by rintro _ ⟨s,hs,rfl⟩; exact (abs_le.mp (B s hs)).2⟩
            ⟨t,inside p hi ht,rfl⟩)
      have s := (local_extrema B q hj).2.1
      unfold M; exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    have E : p.x i = q.x j := left.eq_or_lt.resolve_right fun l =>
      e ⟨j,hj.le,l,xj.1.trans_le xi.2⟩
    have F : q.x (j+1) = p.x (i+1) := right.eq_or_lt.resolve_right fun l =>
      e ⟨j+1,hj,xi.1.trans_le xj.2,l⟩
    simp [e,low,high,cell,E,F]
  have A {u w : ℝ → ℝ} (U : IntegrableOn u (Ioc a b)) (B : IntegrableOn w (Ioc a b))
      (D : ∀ x ∈ Ioc a b, u x-w x ∈ Icc 0 (stair p v x)) :
      (∫ x in Ioc a b, u x)-(∫ x in Ioc a b, w x) ∈ Icc 0 W := by
    rw [← integral_sub U B,V]
    exact ⟨integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (D t ht).1),
      setIntegral_mono_on (U.sub B) (stair_int _ _).1 measurableSet_Ioc fun t ht => (D t ht).2⟩
  rw [← (stair_int p (low f p)).2,← (stair_int q (low f q)).2,
    ← (stair_int p (high f p)).2,← (stair_int q (high f q)).2]
  exact ⟨A (stair_int _ _).1 (stair_int _ _).1 fun t ht => (H t ht).1,
    A (stair_int _ _).1 (stair_int _ _).1 fun t ht => (H t ht).2⟩

lemma stair_error (h : Bounded f a b) (p : Division a b) :
    Tendsto (fun q : Tagged a b => ∫ x in Ioc a b, excess f p q.p x)
      (FineFilter a b) (𝓝 0) := by
  haveI := fine_ne (a := a) (b := b) (by
    simpa [p.first,p.last] using (p.inc 0 p.pos).trans_le (nodes p p.pos le_rfl))
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  obtain ⟨C,B⟩ := h
  have K (q : Tagged a b) : ∀ᵐ x ∂μ, ‖excess f p q.p x‖ ≤ 2*C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨i,hi,xi⟩ := locate p hx
    obtain ⟨j,hj,xj⟩ := locate q.p hx
    obtain ⟨v,w,z⟩ := local_extrema B p hi
    obtain ⟨r,s,t⟩ := local_extrema B q.p hj
    simp only [excess,stair_at p _ hi xi,stair_at q.p _ hj xj,Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ (0:ℝ)),max_le_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have L : ∀ᵐ x ∂μ, Tendsto (fun q : Tagged a b => excess f p q.p x)
      (FineFilter a b) (𝓝 ((0:ℝ → ℝ) x)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ range p.x} = 0 by
      simpa only [not_not,Set.setOf_mem_eq] using (countable_range p.x).measure_zero volume)] with x hn hx
    obtain ⟨i,hi,xi⟩ := locate p hx
    have r := xi.2.lt_of_ne (fun e => hn ⟨_,e.symm⟩)
    apply tendsto_const_nhds.congr'
    refine fine_basis.eventually_iff.mpr ⟨min (x-p.x i) (p.x (i+1)-x),
      lt_min (sub_pos.mpr xi.1) (sub_pos.mpr r),fun q hq => ?_⟩
    obtain ⟨j,hj,xj⟩ := locate q.p hx
    have u := lt_min_iff.mp ((width_le q.p hj).trans_lt hq)
    unfold dx at u
    have S : cell q.p j ⊆ cell p i := Icc_subset_Icc (by linarith [xj.2,u.1])
      (by linarith [xj.1,u.2])
    obtain ⟨l,m⟩ := local_mono ⟨C,B⟩ hi hj S
    simp only [excess,stair_at p _ hi xi,stair_at q.p _ hj xj,Pi.zero_apply]
    exact (max_eq_right (max_le (sub_nonpos.mpr l) (sub_nonpos.mpr m))).symm
  have A (q : Tagged a b) : AEStronglyMeasurable (excess f p q.p) μ :=
    ((((stair_int p _).1.sub (stair_int q.p _).1).aestronglyMeasurable).sup
      ((stair_int q.p _).1.sub (stair_int p _).1).aestronglyMeasurable).sup aestronglyMeasurable_const
  letI : (FineFilter a b).IsCountablyGenerated := by unfold FineFilter p353_l19; infer_instance
  simpa using tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall A)
    (Eventually.of_forall K) (show Integrable (fun _ => 2*C) μ from
      integrableOn_const measure_Ioc_lt_top.ne) L

lemma error_bounds (f : ℝ → ℝ) (p q : Division a b) :
    let e := ∫ x in Ioc a b, excess f p q x
    weight p (low f p)-weight q (low f q) ≤ e ∧ weight q (high f q)-weight p (high f p) ≤ e := by
  have L := (stair_int p (low f p)).1.sub (stair_int q (low f q)).1
  have H := (stair_int q (high f q)).1.sub (stair_int p (high f p)).1
  have E : IntegrableOn (excess f p q) (Ioc a b) :=
    (L.sup H).sup (integrableOn_const measure_Ioc_lt_top.ne)
  rw [← (stair_int p (low f p)).2,← (stair_int q (low f q)).2,
    ← (stair_int p (high f p)).2,← (stair_int q (high f q)).2,
    ← integral_sub (stair_int _ _).1 (stair_int _ _).1,
    ← integral_sub (stair_int _ _).1 (stair_int _ _).1]
  exact ⟨integral_mono L E (fun _ => (le_max_left _ _).trans (le_max_left _ _)),
    integral_mono H E (fun _ => (le_max_right _ _).trans (le_max_left _ _))⟩

lemma enveloped (h : Bounded f a b) (p : Division a b) :
    weight p (low f p) ≤ (p367_l46 f a b).1 ∧ (p367_l46 f a b).2 ≤ weight p (high f p) :=
  ⟨le_csSup ⟨weight p (high f p),by rintro _ ⟨q,rfl⟩; exact exercise_6_1_1_a h q p⟩
      (mem_range_self p),
    csInf_le ⟨weight p (low f p),by rintro _ ⟨q,rfl⟩; exact exercise_6_1_1_a h p q⟩
      (mem_range_self p)⟩

-- 368:4-10 exercise SeparateDarbouxLimits | Off the cuts of a fixed partition every sufficiently short cell is nested in its old cell. The positive excess tends to zero even for nonmeasurable data.
theorem exercise_6_1_1_d (hab : a < b) (h : Bounded f a b) :
    Tendsto (fun q : Tagged a b => weight q.p (low f q.p)) (FineFilter a b)
      (𝓝 (p367_l46 f a b).1) ∧
    Tendsto (fun q : Tagged a b => weight q.p (high f q.p)) (FineFilter a b)
      (𝓝 (p367_l46 f a b).2) := by
  obtain ⟨r,_⟩ := p353_l24 hab zero_lt_one
  letI : Nonempty (Division a b) := ⟨r.p⟩
  constructor <;> apply tendsto_order.mpr <;> constructor <;> intro y hy
  · obtain ⟨_,⟨p,rfl⟩,k⟩ := exists_lt_of_lt_csSup (range_nonempty _) hy
    filter_upwards [(stair_error h p).eventually (gt_mem_nhds (sub_pos.mpr k))] with q hq
    linarith [(error_bounds f p q.p).1]
  · exact Eventually.of_forall fun q => (enveloped h q.p).1.trans_lt hy
  · exact Eventually.of_forall fun q => hy.trans_le (enveloped h q.p).2
  obtain ⟨_,⟨p,rfl⟩,k⟩ := exists_lt_of_csInf_lt (range_nonempty _) hy
  filter_upwards [(stair_error h p).eventually (gt_mem_nhds (sub_pos.mpr k))] with q hq
  linarith [(error_bounds f p q.p).2]

-- 368:11-11 exercise EqualEnvelopes | The two mesh limits agree exactly when every tagged sum tends to their common value.
theorem exercise_6_1_1_e (hab : a < b) (h : Bounded f a b) :
    Proper f a b ↔ (p367_l46 f a b).1 = (p367_l46 f a b).2 := by
  haveI := fine_ne hab
  obtain ⟨L,H⟩ := exercise_6_1_1_d hab h
  constructor
  · rintro ⟨_,I,u⟩
    obtain ⟨l,r⟩ := (proposition_6_1_3 hab h).mp u
    exact (tendsto_nhds_unique L l).trans (tendsto_nhds_unique r H)
  intro e; rw [e] at L
  exact ⟨hab,_,(proposition_6_1_3 hab h).mpr ⟨L,H⟩⟩

-- 368:12-13 exercise ArbitrarySmallGap | Existence of one suitable partition per tolerance suffices; these partitions need not form a refinement chain.
theorem exercise_6_1_1_f (hab : a < b) (h : Bounded f a b) :
    Proper f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ p : Division a b,
      weight p (high f p)-weight p (low f p) < ε := by
  refine ⟨p368_l12,fun H => (exercise_6_1_1_e hab h).mpr ?_⟩
  apply le_antisymm (exercise_6_1_1_c hab h)
  by_contra! l
  obtain ⟨p,u⟩ := H _ (sub_pos.mpr l)
  linarith [(enveloped h p).1,(enveloped h p).2]

def badWidth (f : ℝ → ℝ) (p : Division a b) (ε : ℝ) :=
  weight p (fun i => if ε < spread f p i then 1 else 0)

-- 368:28-31 exercise BadWidthCriterion | Split the weighted oscillation at ε. The good cells cost at most ε(b−a), and all other cells cost at most twice the bound times their total width.
theorem exercise_6_1_3_b (hab : a < b) (h : Bounded f a b) :
    Proper f a b ↔ ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ p : Division a b, badWidth f p ε ≤ δ := by
  rw [exercise_6_1_1_f hab h]
  obtain ⟨C,B⟩ := h
  have n := (abs_nonneg _).trans (B a (left_mem_Icc.mpr hab.le))
  constructor
  · intro H ε δ u v
    obtain ⟨p,k⟩ := H _ (mul_pos u v)
    rw [← gap_eq] at k
    refine ⟨p,le_of_mul_le_mul_left ((le_trans ?_ k.le)) u⟩
    unfold badWidth weight; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    obtain ⟨_,l,_⟩ := local_extrema B p (Finset.mem_range.mp hi)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (width_pos p (Finset.mem_range.mp hi)).le
    dsimp only; split <;> simp_all [spread] <;> linarith
  intro H η u
  let ε := η/2/(b-a)
  obtain ⟨p,k⟩ := H ε (η/2/(2*C+1)) (div_pos (half_pos u) (sub_pos.mpr hab)) (by positivity)
  have v : weight p (spread f p) ≤ ε*(b-a) + 2*C*badWidth f p ε := by
    rw [← widths p]; unfold badWidth weight
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i hi
    obtain ⟨l,_,r⟩ := local_extrema B p (Finset.mem_range.mp hi)
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (width_pos p (Finset.mem_range.mp hi)).le
    have e : 0 < ε := div_pos (half_pos u) (sub_pos.mpr hab)
    unfold spread; dsimp only; split <;> linarith
  refine ⟨p,?_⟩
  rw [← gap_eq]
  have U := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2*C)
  have D : 2*C*(η/2/(2*C+1)) < η/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith
  rw [show ε*(b-a) = η/2 from div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at v
  linarith

abbrev RefinedExtrema := @exercise_6_1_1_b
abbrev SeparateDarbouxLimits := @exercise_6_1_1_d
abbrev EqualEnvelopes := @exercise_6_1_1_e
abbrev ArbitrarySmallGap := @exercise_6_1_1_f
abbrev BadWidthCriterion := @exercise_6_1_3_b
end
end Zorich.MathematicalAnalysis1.Chapter06
