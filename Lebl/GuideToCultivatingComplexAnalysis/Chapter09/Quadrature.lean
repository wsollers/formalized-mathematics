import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Algebras

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Complex Set Metric Filter MeasureTheory Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology Interval
variable {K U V : Set ℂ} {f : ℂ → ℂ} {γ v : ℝ → ℂ} {a b : ℝ}

def integrand (γ : ℝ → ℂ) (f : ℂ → ℂ) (z : ℂ) (t : ℝ) := f (γ t) / (γ t-z)

theorem p210_l07 (k : IsCompact K) (d : ContinuousOn f (γ '' Icc a b))
    (c : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, γ t ∉ K) :
    UniformContinuousOn (fun x : ℂ × ℝ => integrand γ f x.1 x.2) (K ×ˢ Icc a b) := by
  apply (k.prod isCompact_Icc).uniformContinuousOn_of_continuous
  have m : MapsTo Prod.snd (K ×ˢ Icc a b) (Icc a b) := fun _ hx => hx.2
  exact ((d.comp c (mapsTo_image _ _)).comp continuousOn_snd m).div
    ((c.comp continuousOn_snd m).sub continuousOn_fst)
    fun x hx => sub_ne_zero.mpr fun e => h _ hx.2 (e.symm ▸ hx.1)
abbrev JointKernelContinuity := @p210_l07

inductive Tags (δ : ℝ) (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℝ → ℝ → (ℂ → ℂ) → Prop
  | single {x y} (h : x ≤ y) (m : y-x < δ) :
      Tags δ γ f x y (fun z => integrand γ f z y * (γ y-γ x))
  | join {x y t F G} : Tags δ γ f x t F → Tags δ γ f t y G →
      Tags δ γ f x y (fun z => F z + G z)

lemma Tags.le {δ x y F} (t : Tags δ γ f x y F) : x ≤ y := by
  induction t with
  | single h => exact h
  | join _ _ l r => exact l.trans r

lemma tagsExist {δ : ℝ} (h : 0 < δ) (e : a ≤ b) : ∃ F, Tags δ γ f a b F := by
  obtain ⟨n,l⟩ := exists_nat_gt ((b-a)/(δ/2))
  have t := (div_lt_iff₀ (half_pos h)).mp l
  clear l
  induction n generalizing a with
  | zero => simp at t; linarith
  | succ n ih =>
    by_cases v : b-a < δ
    · exact ⟨_,.single e v⟩
    push Not at v
    rw [Nat.cast_succ] at t
    obtain ⟨_,m⟩ := ih (a := a+δ/2) (by linarith) (by linarith)
    exact ⟨_,.join (.single (by linarith) (by linarith)) m⟩

theorem p210_l27 (k : IsCompact K) (d : ContinuousOn f (γ '' Icc a b))
    (c : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, γ t ∉ K)
    (cv : ContinuousOn v (Icc a b)) {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, dist t s < δ →
      ‖integrand γ f z t*v t - integrand γ f z s*v t‖ ≤ ε := by
  obtain ⟨B,w⟩ := isCompact_Icc.exists_bound_of_continuousOn cv
  obtain ⟨δ,r,u⟩ := Metric.uniformContinuousOn_iff.mp (p210_l07 k d c h)
    (ε/(|B|+1)) (by positivity)
  refine ⟨δ,r,fun z hz t ht s hs l => ?_⟩
  have j := u _ (show (z,t) ∈ K ×ˢ Icc a b from ⟨hz,ht⟩)
    _ (show (z,s) ∈ K ×ˢ Icc a b from ⟨hz,hs⟩) (by simpa [Prod.dist_eq] using l)
  rw [← sub_mul,norm_mul,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left ((w t ht).trans (by linarith [le_abs_self B] : B ≤ |B|+1))
    dist_nonneg).trans ((lt_div_iff₀ (by positivity : 0 < |B|+1)).mp j).le
abbrev WeightedOscillation := @p210_l27

theorem p210_l42 (c : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (d : ContinuousOn f (γ '' Icc a b)) (h : ∀ t ∈ Icc a b, γ t ∉ K)
    {δ ε : ℝ} {z : ℂ} (hz : z ∈ K)
    (osc : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, dist t s < δ →
      ‖integrand γ f z t*v t - integrand γ f z s*v t‖ ≤ ε)
    {x y F} (u : Tags δ γ f x y F) (l : a ≤ x) (r : y ≤ b) :
    ‖(∫ t in x..y, integrand γ f z t*v t) - F z‖ ≤ ε*(y-x) := by
  have C : ContinuousOn (integrand γ f z) (Icc a b) :=
    (d.comp c (mapsTo_image _ _)).div (c.sub continuousOn_const) fun t ht =>
      sub_ne_zero.mpr fun e => h _ ht (e.symm ▸ hz)
  have J {x y} (p : a ≤ x) (q : x ≤ y) (r : y ≤ b) :
      IntervalIntegrable (fun t => integrand γ f z t*v t) volume x y :=
    ((C.mul cv).mono (by rw [uIcc_of_le q]; exact Icc_subset_Icc p r)).intervalIntegrable
  induction u with
  | @single x y q m =>
    have S := Icc_subset_Icc l r
    have V : IntervalIntegrable v volume x y :=
      (cv.mono (by rw [uIcc_of_le q]; exact S)).intervalIntegrable
    have W := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le q (c.mono S)
      (fun t ht => D t (Ioo_subset_Ioo l r ht)) V
    dsimp only; erw [← W,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (J l q r) (V.const_mul _),← abs_of_nonneg (sub_nonneg.mpr q)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le q] at ht
    apply osc t (S (Ioc_subset_Icc_self ht)) y (S (right_mem_Icc.mpr q))
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2]
  | @join x y t F G i j L R =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (J l i.le (j.le.trans r)) (J (l.trans i.le) j.le r),add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (L l (j.le.trans r))
      (R (l.trans i.le) r)).trans_eq (by ring))
abbrev UniformChordSumBound := @p210_l42

variable {A : (ℂ → ℂ) → Prop}

lemma tagsLinear {δ F} (l : LinearClass A) (u : Tags δ γ f a b F)
    (m : ∀ t ∈ Icc a b, A (kernel (γ t))) : A F := by
  induction u with
  | @single x y q _ =>
    convert l.scale (-f (γ y)*(γ y-γ x)) (m y (right_mem_Icc.mpr q)) using 1
    funext z; unfold integrand kernel; rw [div_eq_mul_inv,← neg_sub z (γ y),inv_neg]; ring
  | join i j L R =>
    exact l.add (L fun _ h => m _ (Icc_subset_Icc le_rfl j.le h))
      (R fun _ h => m _ (Icc_subset_Icc i.le le_rfl h))

theorem p210_l146 (k : IsCompact K) (l : LinearClass A) (p : Pieces true γ a b)
    (d : ContinuousOn f (γ '' Icc a b)) (h : ∀ t ∈ Icc a b, γ t ∉ K)
    (m : ∀ t ∈ Icc a b, A (kernel (γ t))) :
    p210_l149 K A (fun z => Line γ a b (fun w => f w/(w-z))) := by
  induction p with
  | @arc a b lt v c cv D _ =>
    intro ε e
    obtain ⟨δ,r,s⟩ := p210_l27 k d c h cv (show 0 < ε/2/(b-a) by
      exact div_pos (half_pos e) (sub_pos.mpr lt))
    obtain ⟨F,u⟩ := tagsExist (γ := γ) (f := f) r lt.le
    refine ⟨F,tagsLinear l u m,fun z hz => ?_⟩
    have B := p210_l42 c cv D d h hz (s z hz) u le_rfl le_rfl
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')] at B
    have E : Line γ a b (fun w => f w/(w-z)) = ∫ t in a..b, integrand γ f z t*v t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume b] with t ne ht
      rw [uIoc_of_le lt.le] at ht
      rw [(D t ⟨ht.1,lt_of_le_of_ne ht.2 ne⟩).deriv]; rfl
    dsimp only; rw [dist_eq_norm,E]; exact B.trans_lt (half_lt_self e)
  | @join a b c p q L R =>
    have i := Icc_subset_Icc (le_refl a) q.lt.le
    have j := Icc_subset_Icc p.lt.le (le_refl c)
    apply nearEq ((nearLinear l).add
      (L (d.mono (image_mono i)) (fun _ t => h _ (i t)) (fun _ t => m _ (i t)))
      (R (d.mono (image_mono j)) (fun _ t => h _ (j t)) (fun _ t => m _ (j t))))
    intro z hz
    have H : ContinuousOn (fun w => f w/(w-z)) (γ '' Icc a c) :=
      d.div (continuousOn_id.sub continuousOn_const) (by
        rintro _ ⟨t,ht,rfl⟩; exact sub_ne_zero.mpr fun e => h t ht (e.symm ▸ hz))
    exact intervalIntegral.integral_add_adjacent_intervals (p.int (H.mono (image_mono i)))
      (q.int (H.mono (image_mono j)))
abbrev PathKernelApproximation := @p210_l146

lemma integralNear (k : IsCompact K) (l : LinearClass A) (Γ : List (ℤ × Track V))
    (d : ContinuousOn f (trace Γ)) (h : trace Γ ⊆ Kᶜ)
    (m : ∀ p ∈ trace Γ, A (kernel p)) : p210_l149 K A (CauchySum Γ f) := by
  induction Γ with
  | nil => exact nearSelf l.zero
  | cons w L ih =>
    have E : trace (w::L) = w.2.trace ∪ trace L := by ext; simp [trace]
    rw [E] at d h m
    exact (nearLinear l).add ((nearLinear l).scale w.1
      (p210_l146 k l w.2.path (d.mono subset_union_left)
        (fun t ht => h (.inl ⟨t,ht,rfl⟩)) (fun t ht => m _ (.inl ⟨t,ht,rfl⟩))))
      (ih (d.mono subset_union_right) (subset_union_right.trans h) fun _ j => m _ (.inr j))

theorem p209_l42 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) (d : DifferentiableOn ℂ f U)
    {Γ : List (ℤ × Track V)} (c : Cycle Γ) (m : trace Γ ⊆ U \ K) (n : NullIn Γ U)
    (w : ∀ z ∈ K, Winding Γ z = 1) (l : LinearClass A) (b : ∀ p ∈ trace Γ, A (kernel p)) :
    p210_l149 K A f := by
  have h := integralNear k l Γ (d.continuousOn.mono (m.trans sdiff_subset)) (fun _ i => (m i).2) b
  apply nearEq ((nearLinear l).scale τ⁻¹ h)
  intro z hz
  simpa [w z hz] using (theorem_4_2_2 o ((p027_l15 o).mpr d) c (m.trans sdiff_subset) n
    (s hz) (fun i => (m i).2 hz)).symm
abbrev ApproximateByTraceKernels := @p209_l42

theorem lemma_9_2_1 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) (d : DifferentiableOn ℂ f U)
    {Γ : List (ℤ × Track V)} (c : Cycle Γ) (m : trace Γ ⊆ U \ K) (n : NullIn Γ U)
    (w : ∀ z ∈ K, Winding Γ z = 1) : p210_l149 K (Rat (finPt '' trace Γ)) f :=
  p209_l42 o k s d c m n w (ratLinear _) fun p hp => .pole p (mem_image_of_mem _ hp)
abbrev CycleRationalApproximation := @lemma_9_2_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
