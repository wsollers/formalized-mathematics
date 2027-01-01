import Trench.IntroductionToRealAnalysis.Chapter07.BoxSums
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Algebra.Support

/-! Integrability on a compact set is boundedness plus almost everywhere continuity along the set.

Cutting at more and more rational coordinates shrinks the cell of every point to that point, so the
steps converge to the function wherever it is continuous. Conversely, grids with vanishing gap leave
the two steps together almost everywhere, and a cell is a neighborhood off its walls. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07.Boxes
open MeasureTheory Set Filter Function
open scoped Topology ENNReal Classical

variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {f g : X ι → ℝ} {x y a b : X ι}

theorem fineGrids (ι : Type) [Fintype ι] : ∃ P : ℕ → Grid ι, ∀ (x : X ι), ∀ u ∈ 𝓝 x,
    ∀ᶠ n in atTop, cell univ (P n) x ⊆ u := by
  letI := Encodable.ofCountable (ι × ℚ)
  let P (n : ℕ) : Grid ι := ((Finset.range n).biUnion fun k =>
    (Encodable.decode (α := ι × ℚ) k).toFinset).image fun w => (w.1,(w.2:ℝ))
  have M (w : ι × ℚ) : ∀ᶠ n in atTop, (w.1,(w.2:ℝ)) ∈ P n := by
    filter_upwards [eventually_gt_atTop (Encodable.encode w)] with n h
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_range.mpr h,by simp⟩)
  refine ⟨P,fun x u h => ?_⟩
  obtain ⟨ε,e,k⟩ := Metric.mem_nhds_iff.mp h
  choose p p1 p2 using fun i => exists_rat_btwn (show x i-ε < x i by linarith)
  choose q q1 q2 using fun i => exists_rat_btwn (show x i < x i+ε by linarith)
  filter_upwards [eventually_all.mpr fun i => M (i,p i),eventually_all.mpr fun i => M (i,q i)]
    with n i j
  refine fun y w => k ((dist_pi_lt_iff e).mpr fun l => ?_)
  have A := w.2 ⟨_,i l⟩
  have B := w.2 ⟨_,j l⟩
  simp only [half,code,left,(p2 l).not_ge,(q1 l).le,decide_true,decide_false,Bool.false_eq_true,
    if_false,if_true] at A B
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [p1 l,q2 l]

abbrev Regular (s : Set (X ι)) (f : X ι → ℝ) := ∀ᵐ x, x ∈ s → ContinuousWithinAt f s x

omit [Fintype ι] in
theorem stepLimit {P : ℕ → Grid ι} (p : ∀ u ∈ 𝓝 x, ∀ᶠ n in atTop, cell univ (P n) x ⊆ u) (hs : x ∈ s)
    (c : ContinuousWithinAt f s x) {A : Set ℝ → ℝ} (k : A = sInf ∨ A = sSup) :
    Tendsto (fun n => step s (P n) f A x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop']
  intro ε e
  obtain ⟨u,hu,o⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (c (Metric.closedBall_mem_nhds (f x) (half_pos e)))
  obtain ⟨N,w⟩ := eventually_atTop.mp (p u hu)
  refine ⟨N,fun n q => ?_⟩
  have B := stepBounds (m := f x-ε/2) (M := f x+ε/2) (f := f) hs (P n) (fun y i => by
    have := o ⟨w n q.le ⟨trivial,i.2⟩,i.1⟩
    rw [mem_preimage,Metric.mem_closedBall,Real.dist_eq,abs_le] at this
    constructor <;> linarith [this.1,this.2]) k
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [B.1,B.2]

theorem regularCore (hs : IsCompact s) (h : Limited s f) (k : Regular s f) :
    IntegrableOn f s ∧ lower s f = ∫ x in s, f x ∧ upper s f = ∫ x in s, f x := by
  obtain ⟨P,p⟩ := fineGrids ι
  obtain ⟨M,hM,w⟩ := h
  have C : IntegrableOn (fun _ : X ι => M) s volume := integrableOn_const hs.measure_lt_top.ne
  have D {A : Set ℝ → ℝ} (r : A = sInf ∨ A = sSup) :
      ∀ᵐ x ∂volume.restrict s, Tendsto (fun n => step s (P n) f A x) atTop (𝓝 (f x)) :=
    (ae_restrict_iff' hs.measurableSet).mpr (k.mono fun x i j => stepLimit (p x) j (i j) r)
  have E {A : Set ℝ → ℝ} (r : A = sInf ∨ A = sSup) :
      Tendsto (fun n => DarbouxSum s (P n) f A) atTop (𝓝 (∫ x in s, f x)) := by
    simp_rw [← (sumStep hs _ f A).2]
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (sumStep hs (P n) f A).1.aestronglyMeasurable) C (fun n => ?_) (D r)
    refine (ae_restrict_iff' hs.measurableSet).mpr (.of_forall fun x i => ?_)
    exact abs_le.mpr (stepBounds i (P n) (fun y j => abs_le.mp (w y j.1)) r)
  have l (n) := bracket hs ⟨M,hM,w⟩ (P n)
  refine ⟨Integrable.mono' C (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (sumStep hs (P n) f sInf).1.aestronglyMeasurable) (D (.inl rfl)))
      ((ae_restrict_iff' hs.measurableSet).mpr (.of_forall w)),?_,?_⟩
  · exact le_antisymm (ge_of_tendsto' (E (.inr rfl)) fun n => (l n).2.1.trans (l n).2.2)
      (le_of_tendsto' (E (.inl rfl)) fun n => (l n).1)
  · exact le_antisymm (ge_of_tendsto' (E (.inr rfl)) fun n => (l n).2.2)
      (le_of_tendsto' (E (.inl rfl)) fun n => (l n).1.trans (l n).2.1)

theorem ofRegular (hs : IsCompact s) (h : Limited s f) (k : Regular s f) : Riemann s f :=
  have w := regularCore hs h k
  ⟨hs,h,w.2.1.trans w.2.2.symm⟩

theorem Riemann.regular (r : Riemann s f) : Regular s f := by
  have hs := r.1
  have h := r.2.1
  choose P p using fun n : ℕ => (smallGap hs h).mp r (1/2^n) (by positivity)
  let G (n : ℕ) (x : X ι) := step s (P n) f sSup x-step s (P n) f sInf x
  have I (n) : IntegrableOn (G n) s := (sumStep hs (P n) f _).1.sub (sumStep hs (P n) f _).1
  have N (n) : 0 ≤ᵐ[volume.restrict s] G n :=
    (ae_restrict_iff' hs.measurableSet).mpr (.of_forall fun x i => sub_nonneg.mpr
      ((stepHolds h (inCell (P n) i)).1.trans (stepHolds h (inCell (P n) i)).2))
  have V (n) : ∫⁻ x in s, ENNReal.ofReal (G n x) ≤ ENNReal.ofReal (1/2^n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (I n) (N n)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub (sumStep hs (P n) f _).1 (sumStep hs (P n) f _).1,(sumStep hs (P n) f _).2,
      (sumStep hs (P n) f _).2]
    exact (p n).le
  have Z : ∫⁻ x in s, ⨅ n, ENNReal.ofReal (G n x) = 0 := by
    have T : Tendsto (fun n : ℕ => ENNReal.ofReal (1/2^n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1/2:ℝ)) (by norm_num) (by norm_num))
      simpa [one_div,inv_pow] using this
    exact le_antisymm (ge_of_tendsto' T fun n => (lintegral_mono fun x => iInf_le _ n).trans (V n)) zero_le
  rw [lintegral_eq_zero_iff' (AEMeasurable.iInf fun n => (I n).aestronglyMeasurable.aemeasurable.ennreal_ofReal),
    EventuallyEq,ae_restrict_iff' hs.measurableSet] at Z
  filter_upwards [Z,ae_all_iff.mpr fun n => offWalls (P n)] with x z o i
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε e
  obtain ⟨n,j⟩ := iInf_lt_iff.mp ((z i).trans_lt (ENNReal.ofReal_pos.mpr e))
  rw [ENNReal.ofReal_lt_ofReal_iff e] at j
  filter_upwards [nhdsWithin_le_nhds (o n),self_mem_nhdsWithin] with y k l
  have A := stepHolds h (inCell (P n) i)
  have B := stepHolds (x := x) h (show y ∈ cell s (P n) x by
    have := inCell (P n) l; rwa [cell,k] at this)
  rw [Real.dist_eq,abs_lt]
  change step s (P n) f sSup x-step s (P n) f sInf x < ε at j
  constructor <;> linarith [A.1,A.2,B.1,B.2]

theorem criterion (hs : IsCompact s) (h : Limited s f) : Riemann s f ↔ Regular s f :=
  ⟨Riemann.regular,ofRegular hs h⟩

theorem integrable (r : Riemann s f) : IntegrableOn f s := (regularCore r.1 r.2.1 r.regular).1
theorem bridge (r : Riemann s f) : RInt s f = ∫ x in s, f x := (regularCore r.1 r.2.1 r.regular).2.1

/-! ### Algebra -/

theorem continuousBox (hs : IsCompact s) (c : ContinuousOn f s) : Riemann s f := by
  refine ofRegular hs ?_ (.of_forall fun x i => c x i)
  obtain ⟨M,h⟩ := hs.exists_bound_of_continuousOn c
  exact ⟨max M 0,le_max_right _ _,fun x i => (h x i).trans (le_max_left _ _)⟩

theorem congrBox (r : Riemann s f) (e : EqOn g f s) : Riemann s g ∧ RInt s g = RInt s f := by
  have q : Riemann s g := by
    obtain ⟨M,p,q⟩ := r.2.1
    exact ofRegular r.1 ⟨M,p,fun x i => by rw [e i]; exact q x i⟩
      (r.regular.mono fun x h i => (h i).congr e (e i))
  exact ⟨q,by rw [bridge q,bridge r,setIntegral_congr_fun r.1.measurableSet e]⟩

theorem Riemann.comp (r : Riemann s f) {φ : ℝ → ℝ} (c : Continuous φ) : Riemann s fun x => φ (f x) := by
  obtain ⟨M,_,w⟩ := r.2.1
  obtain ⟨N,h⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn c.continuousOn
  exact ofRegular r.1 ⟨max N 0,le_max_right _ _,fun x i =>
    (h _ (abs_le.mp (w x i))).trans (le_max_left _ _)⟩
    (r.regular.mono fun x k i => c.continuousAt.comp_continuousWithinAt (k i))

theorem Riemann.add (r : Riemann s f) (p : Riemann s g) : Riemann s fun x => f x+g x := by
  obtain ⟨M,a,w⟩ := r.2.1
  obtain ⟨N,b,v⟩ := p.2.1
  refine ofRegular r.1 ⟨M+N,add_nonneg a b,fun x i => (abs_add_le _ _).trans (add_le_add (w x i) (v x i))⟩ ?_
  filter_upwards [r.regular,p.regular] with x h k i using (h i).add (k i)

theorem Riemann.mul (r : Riemann s f) (p : Riemann s g) : Riemann s fun x => f x*g x := by
  obtain ⟨M,a,w⟩ := r.2.1
  obtain ⟨N,b,v⟩ := p.2.1
  refine ofRegular r.1 ⟨M*N,mul_nonneg a b,fun x i => ?_⟩ ?_
  · rw [abs_mul]; exact mul_le_mul (w x i) (v x i) (abs_nonneg _) a
  · filter_upwards [r.regular,p.regular] with x h k i using (h i).mul (k i)

theorem Riemann.abs (r : Riemann s f) : Riemann s fun x => |f x| := r.comp continuous_abs

theorem linearBox (r : Riemann s f) (p : Riemann s g) (c : ℝ) :
    (Riemann s (fun x => c*f x) ∧ RInt s (fun x => c*f x) = c*RInt s f) ∧
    (Riemann s (fun x => f x+g x) ∧ RInt s (fun x => f x+g x) = RInt s f+RInt s g) := by
  have A : Riemann s fun x => c*f x := r.comp (φ := fun t => c*t) (continuous_const.mul continuous_id)
  have B := r.add p
  exact ⟨⟨A,by rw [bridge A,bridge r,integral_const_mul]⟩,
    ⟨B,by rw [bridge B,bridge r,bridge p,integral_add (integrable r) (integrable p)]⟩⟩

theorem productsBox (r : Riemann s f) (q : Riemann s g) (a : ℝ) :
    Riemann s (fun x => a*f x) ∧ Riemann s (f+g) ∧ Riemann s (fun x => f x*g x) :=
  ⟨(linearBox r q a).1.1,r.add q,r.mul q⟩

theorem monotoneBox (r : Riemann s f) (p : Riemann s g) (k : ∀ x ∈ s, f x ≤ g x) :
    RInt s f ≤ RInt s g := by
  rw [bridge r,bridge p]
  exact setIntegral_mono_on (integrable r) (integrable p) r.1.measurableSet k

/-! ### Exceptional sets -/

theorem boxNull (a b : X ι) : volume (frontier (Icc a b)) = 0 :=
  (convex_Icc a b).addHaar_frontier volume

omit [Fintype ι] in
theorem avoids [MeasurableSpace α] {μ : Measure α} {s : Set α} (h : μ s = 0) : ∀ᵐ x ∂μ, x ∉ s :=
  measure_eq_zero_iff_ae_notMem.mp h

theorem localized (h : Riemann s f) (n : volume (frontier s) = 0) :
    ∀ᵐ x, x ∈ s → ContinuousAt f x := by
  filter_upwards [h.regular,avoids n] with x p q i
  exact (p i).continuousAt (mem_interior_iff_mem_nhds.mp (by_contra fun k => q ⟨subset_closure i,k⟩))

theorem exceptNull (hs : IsCompact s) (b : Limited s f) (h : IsClosed t)
    (n : volume t = 0) (c : ContinuousOn f (s \ t)) : Riemann s f := by
  refine ofRegular hs b ((avoids n).mono fun x k i => ?_)
  rw [← continuousWithinAt_inter (h.isOpen_compl.mem_nhds k)]
  exact c x ⟨i,k⟩

theorem vanishBox (hs : IsCompact s) (h : Limited s f) (c : IsClosed t)
    (n : volume t = 0) (v : ∀ x ∈ s \ t, f x = 0) : Riemann s f ∧ RInt s f = 0 := by
  have r := exceptNull hs h c n (continuousOn_const.congr v)
  refine ⟨r,?_⟩
  rw [bridge r]
  exact integral_eq_zero_of_ae ((ae_restrict_iff' hs.measurableSet).mpr
    ((avoids n).mono fun x k i => v x ⟨i,k⟩))

theorem carryValue (r : Riemann t f) (n : volume (frontier t) = 0) (hs : IsCompact s)
    (k : t ⊆ s) (v : ∀ x ∈ s \ t, f x = 0) : Riemann s f ∧ RInt t f = RInt s f := by
  have q : Riemann s f := by
    obtain ⟨M,p,w⟩ := r.2.1
    refine ofRegular hs ⟨M,p,fun x i => ?_⟩ ?_
    · by_cases h : x ∈ t
      · exact w x h
      · rw [v x ⟨i,h⟩,abs_zero]; exact p
    · filter_upwards [localized r n] with x h i
      by_cases j : x ∈ t
      · exact (h j).continuousWithinAt
      · rw [← continuousWithinAt_inter (r.1.isClosed.isOpen_compl.mem_nhds j)]
        exact continuousWithinAt_const.congr (fun y l => v y l) (v x ⟨i,j⟩)
  refine ⟨q,?_⟩
  rw [bridge r,bridge q,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet k v]

/-! ### The whole space -/

abbrev Whole (f : X ι → ℝ) := RInt (tsupport f) f

theorem wholeValue (r : Riemann (Icc a b) f) (k : tsupport f ⊆ Icc a b) :
    Whole f = RInt (Icc a b) f := by
  have q : Riemann (tsupport f) f :=
    ofRegular (isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) k) (r.2.1.mono k)
      (r.regular.mono fun x h i => (h (k i)).mono k)
  rw [Whole,bridge q,bridge r]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc k fun x h =>
    image_eq_zero_of_notMem_tsupport h.2).symm

omit [Fintype ι] in
theorem enclose [Finite ι] (h : Bornology.IsBounded s) : ∃ a b : X ι, s ⊆ Icc a b := by
  have := Fintype.ofFinite ι
  obtain ⟨⟨a,p⟩,⟨b,q⟩⟩ := isBounded_iff_bddBelow_bddAbove.mp h
  exact ⟨a,b,fun x i => ⟨p i,q i⟩⟩

/-- A compact null set lies in finitely many boxes of small total volume. -/
theorem nullCover (hs : IsCompact s) (z : volume s = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ (J : Type) (F : Finset J) (u v : J → X ι), (∀ i ∈ F, u i ≤ v i) ∧
      s ⊆ ⋃ i ∈ F, Icc (u i) (v i) ∧ ∑ i ∈ F, volume.real (Icc (u i) (v i)) < ε := by
  obtain ⟨a,b,k⟩ := enclose hs.isBounded
  let f := s.indicator fun _ : X ι => (1:ℝ)
  have B (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases h : x ∈ s <;> simp [f,h]
  have l : Limited (Icc a b) f := boundedRange fun x _ => B x
  have r := vanishBox isCompact_Icc l hs.isClosed z fun x h => indicator_of_notMem h.2 _
  have w : upper (Icc a b) f < ε := by rw [← r.1.2.2]; exact r.2.trans_lt e
  obtain ⟨_,⟨P,rfl⟩,p⟩ := exists_lt_of_csInf_lt (range_nonempty _) w
  choose u v c _ using blockBox a b P
  refine ⟨Code P,Finset.univ.filter fun d => (Block (Icc a b) P d ∩ s).Nonempty,u,v,?_,?_,?_⟩
  · intro d h
    obtain ⟨x,i,_⟩ := (Finset.mem_filter.mp h).2
    rw [c] at i; exact i.1.trans i.2
  · intro x i
    have j := inCell P (k i)
    exact mem_iUnion₂.mpr ⟨code P x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,j,i⟩,by rw [← c]; exact j⟩
  · refine lt_of_le_of_lt ?_ p
    have N (d : Code P) : 0 ≤ sSup (f '' Block (Icc a b) P d) :=
      Real.sSup_nonneg (forall_mem_image.mpr fun x _ => (B x).1)
    refine le_trans (Finset.sum_le_sum fun d h => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun d => mul_nonneg (N d) measureReal_nonneg)
    obtain ⟨x,i,j⟩ := (Finset.mem_filter.mp h).2
    rw [← c]
    refine le_mul_of_one_le_left measureReal_nonneg ?_
    have := le_csSup (bounds l blockSub).2 (mem_image_of_mem f i)
    rwa [show f x = 1 from indicator_of_mem j _] at this

end Trench.IntroductionToRealAnalysis.Chapter07.Boxes
