import Lebl.BasicAnalysis2.Chapter10.Darboux
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical

variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {f g : X ι → ℝ}
  {x a b : X ι} {m M : ℝ}

abbrev Regular (s : Set (X ι)) (f : X ι → ℝ) :=
  ∀ᵐ x, x ∈ s → ContinuousWithinAt f s x

lemma smallLocal (h : Riemann s f) {e : ℝ} (he : 0 < e) :
    ∀ᵐ x, x ∈ s → ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) < e := by
  let μ := volume.restrict s
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using h.1.measure_lt_top⟩
  let B := {x | ¬ ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) < e}
  rw [← ae_restrict_iff' h.1.measurableSet,ae_iff]
  change μ B = 0
  by_contra bad
  have u : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ B)).mp bad))
  obtain ⟨P,hP⟩ := (proposition_10_1_12 h.1 h.2.1).mp h _ (mul_pos he u)
  let D := fun x => step s P f sSup x - step s P f sInf x
  have sub : B ≤ᵐ[μ] {x | e ≤ D x} := by
    filter_upwards [ae_restrict_mem h.1.measurableSet,ae_restrict_of_ae (offWalls P)] with x hx w
    intro k
    by_contra z
    apply k
    filter_upwards [self_mem_nhdsWithin,
      w.filter_mono nhdsWithin_le_nhds] with y hy eq
    have l := sandwich h.2.1 hy P
    have r := sandwich h.2.1 hx P
    change ¬ e ≤ D x at z
    unfold D step cell at z
    unfold step cell at l r
    rw [eq] at l
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have nonneg : 0 ≤ᵐ[μ] D := by
    filter_upwards [ae_restrict_mem h.1.measurableSet] with x hx
    exact sub_nonneg.mpr ((sandwich h.2.1 hx P).1.trans (sandwich h.2.1 hx P).2)
  obtain ⟨i,j⟩ := sumStep h.1 P f sSup
  obtain ⟨l,r⟩ := sumStep h.1 P f sInf
  have k := mul_meas_ge_le_integral_of_nonneg nonneg (i.sub l) e
  have z := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)
  change μ.real B ≤ μ.real {x | e ≤ D x} at z
  have v : (∫ x, D x ∂μ) = U s f P - L s f P := by
    unfold D μ
    rw [integral_sub i l,j,r]; rfl
  exact hP.not_ge (v ▸ (mul_le_mul_of_nonneg_left z he.le).trans k)

lemma regularOfRiemann (h : Riemann s f) : Regular s f := by
  have k : ∀ᵐ x, ∀ q : ℚ, 0 < (q : ℝ) → x ∈ s →
      ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) < q := by
    apply ae_all_iff.mpr
    intro q
    by_cases l : 0 < (q : ℝ)
    · exact (smallLocal h l).mono fun _ v _ => v
    exact Eventually.of_forall fun _ p => False.elim (l p)
  filter_upwards [k] with x hx z
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨q,u,v⟩ := exists_rat_btwn he
  exact (hx q u z).mono fun _ m => m.trans v

def ratGrid (P : Finset (ι × ℚ)) : Grid ι := P.image fun w => (w.1,(w.2 : ℝ))
lemma shrink (s : Set (X ι)) (x : X ι) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ P in atTop, cell s (ratGrid P) x ⊆ Metric.ball x δ := by
  have k : ∀ᶠ P in atTop, ∀ i, ∀ y ∈ cell s (ratGrid P) x, dist (y i) (x i) < δ := by
    rw [eventually_all]
    intro i
    obtain ⟨q,u,v⟩ := exists_rat_btwn (show x i - δ < x i by linarith)
    obtain ⟨r,l,m⟩ := exists_rat_btwn (show x i < x i + δ by linarith)
    filter_upwards [eventually_ge_atTop ({(i,q),(i,r)} : Finset (ι × ℚ))] with P h y hy
    have a := hy.2 ⟨(i,q),Finset.mem_image.mpr ⟨(i,q),h (by simp),rfl⟩⟩
    have b := hy.2 ⟨(i,r),Finset.mem_image.mpr ⟨(i,r),h (by simp),rfl⟩⟩
    simp [code,left,half,v.not_ge,l.le] at a b
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  exact k.mono fun _ h y hy => (dist_pi_lt_iff d).mpr fun i => h i y hy

lemma stepBounds (hs : x ∈ s) (P : Grid ι) (h : ∀ y ∈ cell s P x, m ≤ f y ∧ f y ≤ M)
    {A : Set ℝ → ℝ} (k : A = sInf ∨ A = sSup) :
    m ≤ step s P f A x ∧ step s P f A x ≤ M := by
  have z : (f '' cell s P x).Nonempty := ⟨_,mem_image_of_mem _ (inCell P hs)⟩
  have l : m ∈ lowerBounds (f '' cell s P x) := by rintro _ ⟨y,p,rfl⟩; exact (h y p).1
  have u : M ∈ upperBounds (f '' cell s P x) := by rintro _ ⟨y,p,rfl⟩; exact (h y p).2
  rcases k with rfl|rfl
  · exact ⟨le_csInf z l,(csInf_le ⟨m,l⟩ z.choose_spec).trans (u z.choose_spec)⟩
  exact ⟨(l z.choose_spec).trans (le_csSup ⟨M,u⟩ z.choose_spec),csSup_le z u⟩

lemma limits (hs : IsCompact s) (h : Limited s f) (k : Regular s f)
    {A : Set ℝ → ℝ} (v : A = sInf ∨ A = sSup) :
    IntegrableOn f s ∧ Tendsto (fun P => DarbouxSum s (ratGrid P) f A)
      atTop (𝓝 (∫ x in s, f x)) := by
  obtain ⟨C,_,hc⟩ := h
  let F := fun P => step s (ratGrid P) f A
  have meas (P) := (sumStep hs (ratGrid P) f A).1.aestronglyMeasurable
  have lim : ∀ᵐ x ∂volume.restrict s, Tendsto (fun P => F P x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem hs.measurableSet,ae_restrict_of_ae k] with x hx l
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨δ,d,c⟩ := Metric.continuousWithinAt_iff.mp (l hx) _ (half_pos he)
    filter_upwards [shrink s x d] with P hp
    have z : ∀ y ∈ cell s (ratGrid P) x, f x - e/2 ≤ f y ∧ f y ≤ f x + e/2 := by
      intro y hy
      have h := c hy.1 (hp hy)
      rw [Real.dist_eq,abs_lt] at h; constructor <;> linarith
    have r : f x - e/2 ≤ F P x ∧ F P x ≤ f x + e/2 := stepBounds hx _ z v
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  refine ⟨IntegrableOn.of_bound hs.measure_lt_top
    (aestronglyMeasurable_of_tendsto_ae _ meas lim) C ?_,?_⟩
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x hx using by simpa using hc x hx
  simp_rw [← (sumStep hs _ f A).2]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) _ (Eventually.of_forall meas)
    (Eventually.of_forall fun P => ?_) (integrableOn_const (C := C) hs.measure_lt_top.ne) lim
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [Real.norm_eq_abs,abs_le]
  exact stepBounds hx _ (fun y hy => abs_le.mp (hc y hy.1)) v

lemma ofRegular (hs : IsCompact s) (h : Limited s f) (k : Regular s f) : Riemann s f := by
  have a := (limits hs h k (Or.inl rfl)).2
  have b := (limits hs h k (Or.inr rfl)).2
  exact ⟨hs,h,(bracket hs h ∅).2.1.antisymm
    ((ge_of_tendsto b (Eventually.of_forall fun P => (bracket hs h (ratGrid P)).2.2)).trans
      (le_of_tendsto a (Eventually.of_forall fun P => (bracket hs h (ratGrid P)).1)))⟩

theorem theorem_10_4_3 (hs : IsCompact s) (h : Limited s f) :
    Riemann s f ↔ volume {x ∈ s | ¬ ContinuousWithinAt f s x} = 0 := by
  have eq : Regular s f ↔ volume {x ∈ s | ¬ ContinuousWithinAt f s x} = 0 := by
    simp [Regular,ae_iff]
  exact ⟨fun r => eq.mp (regularOfRiemann r),fun z => ofRegular hs h (eq.mpr z)⟩
abbrev LebesgueCriterion := @theorem_10_4_3 -- 118:34-120:56 A bounded function is Darboux integrable precisely when its relative discontinuities have zero outer volume.

lemma integrable (r : Riemann s f) : IntegrableOn f s :=
  (limits r.1 r.2.1 (regularOfRiemann r) (Or.inl rfl)).1
lemma bridge (r : Riemann s f) : RInt s f = ∫ x in s, f x := by
  have a := (limits r.1 r.2.1 (regularOfRiemann r) (Or.inl rfl)).2
  have b := (limits r.1 r.2.1 (regularOfRiemann r) (Or.inr rfl)).2
  exact (r.2.2.le.trans (ge_of_tendsto b
    (Eventually.of_forall fun P => (bracket r.1 r.2.1 (ratGrid P)).2.2))).antisymm
    (le_of_tendsto a (Eventually.of_forall fun P => (bracket r.1 r.2.1 (ratGrid P)).1))

theorem theorem_10_1_15 (hs : IsCompact s) (c : ContinuousOn f s) : Riemann s f := by
  obtain ⟨C,b⟩ := hs.exists_bound_of_continuousOn c
  exact ofRegular hs ⟨|C|,abs_nonneg _,fun x hx => by
    simpa using (b x hx).trans (le_abs_self C)⟩ (Eventually.of_forall c)
abbrev ContinuousOnBox := @theorem_10_1_15 -- 98:20-80 Continuity on a closed box suffices, including zero volume.

def p097_l60 (a b : X ι) (α : ℝ) := ∀ i, b i - a i ≤ α
abbrev SideBound := @p097_l60 -- 97:57-61 Control each coordinate length by the same bound.

theorem proposition_10_1_14 {α : ℝ} (h : SideBound a b α) {y : X ι}
    (p : x ∈ Icc a b) (q : y ∈ Icc a b) :
    ‖(WithLp.toLp 2 (x-y) : EuclideanSpace ℝ ι)‖ ≤ Real.sqrt (Fintype.card ι) * α := by
  cases isEmpty_or_nonempty ι with
  | inl e => simp [Subsingleton.elim x y]
  | inr e =>
    obtain ⟨i⟩ := e
    have u : 0 ≤ α := (sub_nonneg.mpr ((p.1 i).trans (p.2 i))).trans (h i)
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    apply le_trans (b := ∑ _i : ι, α^2)
    · apply Finset.sum_le_sum
      intro j _
      change (x j - y j)^2 ≤ α^2
      rw [← sq_abs]
      gcongr
      rw [abs_le]; constructor <;> linarith [h j,p.1 j,q.1 j,p.2 j,q.2 j]
    simp
abbrev EuclideanDiameter := @proposition_10_1_14 -- 98:3-19 Bound Euclidean distance by the side bound times the square root of dimension.

theorem proposition_10_1_13 (r : Riemann s f) (ht : IsCompact t) (k : t ⊆ s) : Riemann t f :=
  ofRegular ht (r.2.1.mono k) ((regularOfRiemann r).mono fun _ h u => (h (k u)).mono k)
abbrev RestrictBox := @proposition_10_1_13 -- 97:3-27 Restrict to a smaller closed rectangle.

theorem p096_l60 (r : Riemann s f) (e : EqOn g f s) :
    Riemann s g ∧ RInt s g = RInt s f := by
  obtain ⟨C,c,b⟩ := r.2.1
  have l : Limited s g := ⟨C,c,fun x hx => by rw [e hx]; exact b x hx⟩
  have v : Riemann s g := ofRegular r.1 l
    ((regularOfRiemann r).mono fun x h hx => (h hx).congr (fun _ hy => e hy) (e hx))
  exact ⟨v,by rw [bridge v,bridge r]; exact setIntegral_congr_fun r.1.measurableSet e⟩
abbrev RestrictionConvention := @p096_l60 -- 96:60-67 The integrability predicate and value depend only on the restriction to the box.

theorem proposition_10_1_10 (r : Riemann s f) (p : Riemann s g) (c : ℝ) :
    (Riemann s (fun x => c*f x) ∧ RInt s (fun x => c*f x) = c*RInt s f) ∧
    (Riemann s (fun x => f x+g x) ∧ RInt s (fun x => f x+g x) = RInt s f+RInt s g) := by
  obtain ⟨C,u,h⟩ := r.2.1
  obtain ⟨D,v,k⟩ := p.2.1
  have l : Riemann s (fun x => c*f x) := by
    apply ofRegular r.1 ⟨|c|*C,by positivity,fun x hx => by rw [abs_mul]; gcongr; exact h x hx⟩
    exact (regularOfRiemann r).mono fun x z hx => continuousWithinAt_const.mul (z hx)
  have b : Riemann s (fun x => f x+g x) := by
    apply ofRegular r.1 ⟨C+D,by positivity,fun x hx =>
      (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))⟩
    filter_upwards [regularOfRiemann r,regularOfRiemann p] with x z w hx using (z hx).add (w hx)
  exact ⟨⟨l,by rw [bridge l,bridge r,integral_const_mul]⟩,
    ⟨b,by rw [bridge b,bridge r,bridge p,integral_add (integrable r) (integrable p)]⟩⟩
abbrev RiemannLinearity := @proposition_10_1_10 -- 96:5-23 Scalar multiples and sums are integrable with the corresponding integral identities.

theorem proposition_10_1_11 (r : Riemann s f) (p : Riemann s g) (k : ∀ x ∈ s, f x ≤ g x) :
    RInt s f ≤ RInt s g := by
  rw [bridge r,bridge p]
  exact setIntegral_mono_on (integrable r) (integrable p) r.1.measurableSet k
abbrev RiemannMonotone := @proposition_10_1_11 -- 96:24-31 Pointwise order is preserved.
abbrev exercise_10_1_2 := @proposition_10_1_10
abbrev ProveLinearity := @exercise_10_1_2 -- 101:3-4 Both linearity identities.

end Lebl.BasicAnalysis2.Chapter10
