import Trench.IntroductionToRealAnalysis.Chapter03.RiemannCriterion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The algebra, order and limit properties of the Riemann integral, read off from
Lebesgue's criterion and the value of the integral.
-/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03.Darboux
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
variable {a b c d x y z m M v ε L : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} {l : Filter ℝ}

theorem Good.mono (h : Good f a b) (i : a ≤ x) (j : y ≤ b) : Good f x y :=
  Filter.Eventually.mono h fun _ k t => k ⟨i.trans_lt t.1,t.2.trans_le j⟩

theorem Good.join (h : Good f a b) (k : Good f b c) : Good f a c := by
  filter_upwards [h,k,(measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := b)))]
    with t p q n i
  rcases lt_trichotomy t b with u|u|u
  · exact p ⟨i.1,u⟩
  · exact (n u).elim
  · exact q ⟨u,i.2⟩

theorem RI.part (h : RI f a b) (i : a ≤ c) (e : c ≤ d) (j : d ≤ b) : RI f c d :=
  .of_good e (h.2.1.sub i j) (h.good.mono i j)

theorem RI.join (h : RI f a b) (k : RI f b c) : RI f a c :=
  .of_good (h.1.trans k.1) (h.2.1.join k.2.1) (h.good.join k.good)

theorem splitIff (i : a ≤ b) (j : b ≤ c) :
    (RI f a c ↔ RI f a b ∧ RI f b c) ∧
    (RI f a c → area f a c = area f a b + area f b c) := by
  have w (h : RI f a c) : RI f a b ∧ RI f b c := ⟨h.part le_rfl i j,h.part i j le_rfl⟩
  refine ⟨⟨w,fun h => h.1.join h.2⟩,fun h => ?_⟩
  obtain ⟨p,q⟩ := w h
  rw [h.integral,p.integral,q.integral,
    intervalIntegral.integral_add_adjacent_intervals p.integrable q.integrable]

theorem Has.join (l : Has f a b x) (r : Has f b c y) : Has f a c (x+y) := by
  have h := l.1.join r.1
  exact ⟨h,by rw [(splitIff l.1.1 r.1.1).2 h,l.2,r.2]⟩

/-! ### Oriented intervals -/

def LocalOn (f : ℝ → ℝ) (s : Set ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≤ y → RI f x y

theorem RI.localOn (h : RI f a b) : LocalOn f (Icc a b) :=
  fun _ i _ j e => h.part i.1 e j.2

theorem LocalOn.integral (h : LocalOn f s) (i : x ∈ s) (j : y ∈ s) :
    area f x y = ∫ t in x..y, f t := by
  rcases le_total x y with e|e
  · exact (h x i y j e).integral
  · rw [(reversal f x y).1,(h y j x i e).integral,intervalIntegral.integral_symm,neg_neg]

theorem LocalOn.integrable (h : LocalOn f s) (i : x ∈ s) (j : y ∈ s) :
    IntervalIntegrable f volume x y := by
  rcases le_total x y with e|e
  · exact (h x i y j e).integrable
  · exact (h y j x i e).integrable.symm

theorem LocalOn.split (h : LocalOn f s) (i : a ∈ s) (j : b ∈ s) (k : c ∈ s) :
    area f a c = area f a b + area f b c := by
  rw [h.integral i k,h.integral i j,h.integral j k,
    intervalIntegral.integral_add_adjacent_intervals (h.integrable i j) (h.integrable j k)]

theorem threePoints (h : RI f a b) (i : x ∈ Icc a b) (j : y ∈ Icc a b) (k : z ∈ Icc a b) :
    area f x z = area f x y + area f y z := h.localOn.split i j k

/-! ### Combining integrable functions -/

theorem Bd.pair (h : Bd f a b) (k : Bd g a b) {F : ℝ × ℝ → ℝ} (w : Continuous F) :
    Bd (fun x => F (f x,g x)) a b := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨n,N,k⟩ := k
  obtain ⟨⟨p,P⟩,⟨q,Q⟩⟩ := (isBounded_iff_bddBelow_bddAbove).mp
    ((isCompact_Icc (a := m) (b := M)).prod (isCompact_Icc (a := n) (b := N)) |>.image w).isBounded
  exact ⟨p,q,fun x i => ⟨P (mem_image_of_mem F ⟨h x i,k x i⟩),Q (mem_image_of_mem F ⟨h x i,k x i⟩)⟩⟩

theorem RI.pair (h : RI f a b) (k : RI g a b) {F : ℝ × ℝ → ℝ} (w : Continuous F) :
    RI (fun x => F (f x,g x)) a b := by
  refine .of_good h.1 (h.2.1.pair k.2.1 w) ?_
  filter_upwards [h.good,k.good] with t p q i
  exact w.continuousAt.comp ((p i).prodMk (q i))

theorem Bd.add (h : Bd f a b) (k : Bd g a b) : Bd (fun x => f x + g x) a b :=
  h.pair k continuous_add

theorem RI.add (h : RI f a b) (k : RI g a b) :
    Has (fun x => f x + g x) a b (area f a b + area g a b) := by
  have r : RI (fun x => f x + g x) a b := h.pair k continuous_add
  exact ⟨r,by rw [r.integral,h.integral,k.integral,
    intervalIntegral.integral_add h.integrable k.integrable]⟩

theorem RI.scale (h : RI f a b) (c : ℝ) :
    Has (fun x => c*f x) a b (c*area f a b) := by
  have r : RI (fun x => c*f x) a b := h.pair h (F := fun p => c*p.1) (by fun_prop)
  exact ⟨r,by rw [r.integral,h.integral,intervalIntegral.integral_const_mul]⟩

theorem RI.neg (h : RI f a b) : Has (fun x => -f x) a b (-area f a b) := by
  simpa only [neg_one_mul] using h.scale (-1)

theorem linearity (h : RI f a b) (k : RI g a b) (c : ℝ) :
    Has (fun x => c*f x) a b (c*area f a b) ∧
    Has (fun x => f x + g x) a b (area f a b + area g a b) := ⟨h.scale c,h.add k⟩

theorem RI.sub (h : RI f a b) (k : RI g a b) :
    Has (fun x => f x - g x) a b (area f a b - area g a b) := by
  simpa only [sub_eq_add_neg,k.neg.2] using h.add k.neg.1

theorem RI.mul (h : RI f a b) (k : RI g a b) : RI (fun x => f x*g x) a b :=
  h.pair k continuous_mul

theorem RI.sq (h : RI f a b) : RI (fun x => (f x)^2) a b :=
  h.pair h (F := fun p => p.1^2) (by fun_prop)

/-! ### Order -/

theorem RI.mono (h : RI f a b) (k : RI g a b) (t : ∀ x ∈ Icc a b, f x ≤ g x) :
    area f a b ≤ area g a b := by
  rw [h.integral,k.integral]
  exact intervalIntegral.integral_mono_on h.1 h.integrable k.integrable t

theorem RI.abs (h : RI f a b) :
    RI (fun x => |f x|) a b ∧ |area f a b| ≤ area (fun x => |f x|) a b := by
  have r : RI (fun x => |f x|) a b := h.pair h (F := fun p => |p.1|) (by fun_prop)
  exact ⟨r,by rw [h.integral,r.integral]; exact intervalIntegral.abs_integral_le_integral_abs h.1⟩

theorem dominatedArea (u : RI f a b) (v : RI g a b) (w : ∀ t ∈ Icc a b, |f t| ≤ g t) :
    |area f a b| ≤ area g a b := u.abs.2.trans (u.abs.1.mono v w)

theorem orderBoth (e : a ≤ b) (h : Bd f a b) (k : Bd g a b)
    (t : ∀ x ∈ Icc a b, f x ≤ g x) :
    lower f a b ≤ lower g a b ∧ upper f a b ≤ upper g a b ∧
    (RI f a b → RI g a b → area f a b ≤ area g a b) := by
  have : Nonempty (Part a b) := ⟨single e⟩
  have P (p : Part a b) : p.L f ≤ p.L g ∧ p.U f ≤ p.U g := by
    constructor <;> refine p.mono (p.test fun x y i u j => ?_)
    · have n := (nonempty_Icc.mpr u.le).image g
      exact le_csInf n (forall_mem_image.mpr fun z q => ((h.sub i j).localBounds z q).1.trans
        (t z ⟨i.trans q.1,q.2.trans j⟩))
    · have n := (nonempty_Icc.mpr u.le).image f
      exact csSup_le n (forall_mem_image.mpr fun z q =>
        (t z ⟨i.trans q.1,q.2.trans j⟩).trans ((k.sub i j).localBounds z q).2)
  refine ⟨ciSup_mono (sumsBounded k).1 fun p => (P p).1,ciInf_mono (sumsBounded h).2.1
    fun p => (P p).2,fun u v => u.mono v t⟩

/-! ### Continuous functions and exceptional points -/

theorem compactBounds (_ : a ≤ b) (h : ContinuousOn f (Icc a b)) : Bd f a b :=
  Bd.iff.mpr (isCompact_Icc.image_of_continuousOn h).isBounded

theorem continuousRI (e : a ≤ b) (h : ContinuousOn f (Icc a b)) : RI f a b :=
  .of_good e (compactBounds e h) (.of_forall fun _ k => h.continuousAt (Icc_mem_nhds k.1 k.2))

theorem continuousBridge (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    area f a b = ∫ t in a..b, f t := (continuousRI e h).integral

theorem finiteChange (h : RI f a b) {s : Set ℝ} (hs : s.Finite)
    (w : EqOn f g (Icc a b \ s)) : Has g a b (area f a b) := by
  have N : ∀ᵐ t, t ∉ s := measure_eq_zero_iff_ae_notMem.mp (hs.measure_zero volume)
  have r : RI g a b := by
    refine .of_good h.1 (Bd.iff.mpr (((Bd.iff.mp h.2.1).union (hs.image g).isBounded).subset ?_)) ?_
    · rintro _ ⟨t,i,rfl⟩
      by_cases k : t ∈ s
      · exact .inr (mem_image_of_mem g k)
      · exact .inl ⟨t,i,w ⟨i,k⟩⟩
    · filter_upwards [h.good,N] with t k n i
      refine (k i).congr ?_
      filter_upwards [Ioo_mem_nhds i.1 i.2,hs.isClosed.isOpen_compl.mem_nhds n] with u p q
      exact w ⟨Ioo_subset_Icc_self p,q⟩
  refine ⟨r,?_⟩
  rw [r.integral,h.integral]
  refine intervalIntegral.integral_congr_ae (N.mono fun t n i => (w ⟨?_,n⟩).symm)
  rw [uIoc_of_le h.1] at i
  exact Ioc_subset_Icc_self i

theorem RI.congr (h : RI f a b) (w : EqOn f g (Icc a b)) : Has g a b (area f a b) :=
  finiteChange h finite_empty (w.mono sdiff_subset)

theorem constantArea (e : a ≤ b) (c : ℝ) : Has (fun _ => c) a b (c*(b-a)) := by
  have r : RI (fun _ => c) a b := continuousRI e continuousOn_const
  exact ⟨r,by rw [r.integral,intervalIntegral.integral_const,smul_eq_mul,mul_comm]⟩

theorem flat (e : a ≤ b) (k : ℝ) (w : ∀ x ∈ Ioo a b, f x = k) : Has f a b (k*(b-a)) := by
  have h := constantArea e k
  rw [← h.2]
  refine finiteChange h.1 (toFinite {a,b}) fun t i => (w t ?_).symm
  simp only [mem_insert_iff,mem_singleton_iff,not_or,Set.mem_sdiff] at i
  exact ⟨lt_of_le_of_ne i.1.1 (Ne.symm i.2.1),lt_of_le_of_ne i.1.2 i.2.2⟩

theorem point (f : ℝ → ℝ) (a : ℝ) : Has f a a 0 := by
  simpa using flat (f := f) (le_refl a) 0 fun x k => (k.1.trans k.2).false.elim

theorem RI.between (h : RI f a b) (w : Bounds f a b m M) :
    m*(b-a) ≤ area f a b ∧ area f a b ≤ M*(b-a) := by
  rw [← (constantArea h.1 m).2,← (constantArea h.1 M).2]
  exact ⟨(constantArea h.1 m).1.mono h fun t k => (w t k).1,
    h.mono (constantArea h.1 M).1 fun t k => (w t k).2⟩

theorem absoluteValueBound (h : RI f a b) (w : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |area f a b| ≤ M*(b-a) := by
  rw [← (constantArea h.1 M).2]
  exact dominatedArea h (constantArea h.1 M).1 w

theorem RI.nonneg (h : RI f a b) (w : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ area f a b := by
  simpa using (constantArea h.1 0).1.mono h w |>.trans' (by rw [(constantArea h.1 0).2]; simp)

theorem zeroIntegral (e : a < b) (h : ContinuousOn f (Icc a b))
    (n : ∀ x ∈ Icc a b, 0 ≤ f x) (k : area f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  by_contra w
  push Not at w
  obtain ⟨t,i,j⟩ := w
  have := intervalIntegral.integral_pos e h (fun x k => n x (Ioc_subset_Icc_self k))
    ⟨t,i,(n t i).lt_of_ne' j⟩
  rw [← continuousBridge e.le h,k] at this
  exact this.false

theorem oddCancel (_ : 0 ≤ a) (i : RI f (-a) a) (w : ∀ x ∈ Icc (-a) a, f x = -f (-x)) :
    area f (-a) a = 0 := by
  have h : ∫ t in -a..a, f t = ∫ t in -a..a, -f (-t) :=
    intervalIntegral.integral_congr fun t k => w t (by rwa [uIcc_of_le i.1] at k)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_neg] at h
  rw [i.integral]
  linarith

/-! ### Exhausting an interval -/

theorem exhaustion (h : Bd f a b) {u v : ℕ → ℝ}
    (w : ∀ n, a ≤ u n ∧ u n ≤ v n ∧ v n ≤ b)
    (l : Tendsto u atTop (𝓝 a)) (r : Tendsto v atTop (𝓝 b)) (k : ∀ n, RI f (u n) (v n)) :
    RI f a b ∧ Tendsto (fun n => area f (u n) (v n)) atTop (𝓝 (area f a b)) := by
  have e : a ≤ b := (w 0).1.trans ((w 0).2.1.trans (w 0).2.2)
  have H : RI f a b := by
    refine .of_good e h ?_
    filter_upwards [ae_all_iff.mpr fun n => (k n).good] with t q i
    obtain ⟨n,p⟩ := ((l.eventually (gt_mem_nhds i.1)).and
      (r.eventually (lt_mem_nhds i.2))).exists
    exact q n p
  refine ⟨H,?_⟩
  have U (n) : u n ∈ Icc a b := ⟨(w n).1,(w n).2.1.trans (w n).2.2⟩
  have V (n) : v n ∈ Icc a b := ⟨(w n).1.trans (w n).2.1,(w n).2.2⟩
  have A := left_mem_Icc.mpr e
  have C : ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (f := f) (μ := volume) (a := a) (b := b)
      (by rw [uIcc_of_le e]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le e).mp H.integrable)
    rwa [uIcc_of_le e] at this
  have D (n) : area f (u n) (v n) = (∫ t in a..v n, f t) - ∫ t in a..u n, f t := by
    rw [← H.localOn.integral A (V n),← H.localOn.integral A (U n),
      H.localOn.split A (U n) (V n)]; ring
  simp_rw [D]
  have X := ((C b (right_mem_Icc.mpr e)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨r,.of_forall V⟩)).sub
    ((C a A).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l,.of_forall U⟩))
  simpa [H.integral] using X

theorem exhaust (e : a < b) :
    ∃ u v : ℕ → ℝ, (∀ n, a < u n ∧ u n < v n ∧ v n < b) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  have T : Tendsto (fun n : ℕ => (b-a)/3*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b-a)/3)
  refine ⟨fun n => a+(b-a)/3*(1/((n:ℝ)+1)),fun n => b-(b-a)/3*(1/((n:ℝ)+1)),fun n => ?_,
    by simpa using T.const_add a,by simpa using T.const_sub b⟩
  have p : 0 < 1/((n:ℝ)+1) := by positivity
  have q : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [n.cast_nonneg (α := ℝ)])
  have d : 0 < (b-a)/3 := by linarith
  have := mul_le_mul_of_nonneg_left q d.le
  have := mul_pos d p
  refine ⟨?_,?_,?_⟩ <;> linarith

/-! ### Monotone functions -/

theorem endpoints (_ : a ≤ b) (h : Bounds f a b c d)
    (l : c ∈ f '' Icc a b) (r : d ∈ f '' Icc a b) :
    lo f a b = c ∧ hi f a b = d :=
  ⟨IsLeast.csInf_eq ⟨l,forall_mem_image.mpr fun x k => (h x k).1⟩,
    IsGreatest.csSup_eq ⟨r,forall_mem_image.mpr fun x k => (h x k).2⟩⟩

theorem incEnds (e : a ≤ b) (h : MonotoneOn f (Icc a b)) :
    lo f a b = f a ∧ hi f a b = f b :=
  endpoints e (fun _ k => ⟨h (left_mem_Icc.mpr e) k k.1,h k (right_mem_Icc.mpr e) k.2⟩)
    (mem_image_of_mem f (left_mem_Icc.mpr e)) (mem_image_of_mem f (right_mem_Icc.mpr e))

theorem increasingRI (e : a ≤ b) (h : MonotoneOn f (Icc a b)) : RI f a b := by
  refine .of_good e ⟨f a,f b,fun _ k => ⟨h (left_mem_Icc.mpr e) k k.1,
    h k (right_mem_Icc.mpr e) k.2⟩⟩ ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (h.countable_not_continuousWithinAt.measure_zero volume)] with t n i
  have : ContinuousWithinAt f (Icc a b) t := by
    by_contra k; exact n ⟨Ioo_subset_Icc_self i,k⟩
  exact this.continuousAt (Icc_mem_nhds i.1 i.2)

theorem decreasingRI (e : a ≤ b) (h : AntitoneOn f (Icc a b)) : RI f a b := by
  simpa using (increasingRI e h.neg).neg.1

theorem monotoneRI (e : a ≤ b) (h : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    RI f a b := h.elim (increasingRI e) (decreasingRI e)

theorem identityArea : Has (fun x => x) 0 1 (1/2) := by
  have r : RI (fun x => x) 0 1 := continuousRI zero_le_one continuousOn_id
  exact ⟨r,by rw [r.integral,integral_id]; norm_num⟩

end Trench.IntroductionToRealAnalysis.Chapter03.Darboux
