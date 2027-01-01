import Trench.IntroductionToRealAnalysis.Chapter05.Partials
import Trench.IntroductionToRealAnalysis.Chapter05.Differential
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05.Partials
open Set Filter Metric
open scoped Topology ContDiff
variable {n m : ℕ} {U : Set (E n)} {f : E n → ℝ}

-- Derivatives of order at most k exist on U, and those of order k are continuous.
def CoordinateSmooth (U : Set (E n)) : ℕ → (E n → ℝ) → Prop
  | 0, f => ContinuousOn f U
  | k+1, f => ∀ i, (∀ x ∈ U, HasPartial f (part f x i) x i) ∧
      CoordinateSmooth U k (fun x => part f x i)

theorem smoothStep (hu : IsOpen U) (k : ℕ) :
    ContDiffOn ℝ (k+1:ℕ) f U ↔ ∀ i, (∀ x ∈ U, HasPartial f (part f x i) x i) ∧
      ContDiffOn ℝ k (fun x => part f x i) U := by
  have s := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := f) (n := (k:ℕ∞ω)) hu
  have w : (k:ℕ∞ω) ≠ ω := WithTop.coe_ne_top
  rw [show ((k+1:ℕ):ℕ∞ω) = k+1 by norm_cast,s]
  constructor
  · rintro ⟨d,_,c⟩ i
    have p (x : E n) (hx : x ∈ U) := ((d x hx).differentiableAt (hu.mem_nhds hx)).hasFDerivAt
      |>.hasLineDerivAt (axis i)
    refine ⟨fun x hx => (p x hx).differentiableAt.hasDerivAt,?_⟩
    exact (c.clm_apply contDiffOn_const).congr fun x hx => (p x hx).lineDeriv
  · intro h
    have d (x : E n) (hx : x ∈ U) : HasFDerivAt f (p335_l10 (part f x)) x := theorem_5_3_10
      ((eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun y hy i => (h i).1 y hy)
      fun i => (h i).2.continuousOn.continuousAt (hu.mem_nhds hx)
    refine ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,fun e => (w e).elim,?_⟩
    have c : ContDiffOn ℝ k (fun x => p335_l10 (part f x)) U :=
      ContDiffOn.sum fun i _ => (h i).2.smul contDiffOn_const
    exact c.congr fun x hx => (d x hx).fderiv

theorem smoothIff (hu : IsOpen U) (k : ℕ) :
    CoordinateSmooth U k f ↔ ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => simp [CoordinateSmooth]
  | succ k ih => rw [smoothStep hu]; simp only [CoordinateSmooth,ih]

theorem continuousPartials (hu : IsOpen U) : ContDiffOn ℝ 1 f U ↔ ContinuousPartials f U := by
  simpa [ContinuousPartials] using smoothStep (f := f) hu 0

theorem vectorPartials (hu : IsOpen U) {f : E n → E m} :
    ContDiffOn ℝ 1 f U ↔ ∀ j, ContinuousPartials (fun x => f x j) U := by
  rw [contDiffOn_piLp 2]
  exact forall_congr' fun _ => continuousPartials hu

def rectangle (f : E n → ℝ) (p : E n) (i j : Fin n) (s t : ℝ) :=
  (f (p+s • axis i+t • axis j)-f (p+t • axis j)-f (p+s • axis i)+f p)/(s*t)

private lemma unitMean {g d : ℝ → ℝ} (h : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt g (d r) r) :
    ∃ r ∈ Ioo (0:ℝ) 1, g 1-g 0 = d r := by
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨r,hr,by simpa using e.symm⟩

-- Apply the mean value theorem first in direction j, then in direction i.
theorem rectangleMean (p : E n) (i j : Fin n) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (b : ∀ r ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, p+r • (s • axis i)+u • (t • axis j) ∈ U)
    (h : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (k : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
      rectangle f p i j s t = Mixed f i j (p+r • (s • axis i)+u • (t • axis j)) := by
  have v (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => f (p+r • (s • axis i)+u • (t • axis j)))
        (t*part f (p+r • (s • axis i)+u • (t • axis j)) j) u :=
    lineSlope ((h _ (b r hr u hu)).smul t)
  obtain ⟨u,hu,a⟩ := unitMean fun u hu => (v 1 (by simp) u hu).sub (v 0 (by simp) u hu)
  have w (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => part f (p+u • (t • axis j)+r • (s • axis i)) j)
        (s*Mixed f i j (p+u • (t • axis j)+r • (s • axis i))) r :=
    lineSlope ((k _ (by
      rw [add_right_comm]; exact b r hr u (Ioo_subset_Icc_self hu))).smul s)
  obtain ⟨r,hr,c⟩ := unitMean w
  refine ⟨r,hr,u,hu,?_⟩
  simp only [Pi.sub_apply,one_smul,zero_smul,add_zero] at a c
  rw [add_right_comm p (r • _),rectangle,div_eq_iff (mul_ne_zero hs ht)]
  rw [add_right_comm p (u • _)] at c
  linear_combination a+t*c

theorem rectangleLimit (p : E n) (i j : Fin n) (hu : IsOpen U) (hp : p ∈ U)
    (h : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (k : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (c : ContinuousAt (Mixed f i j) p) {α : Type*} {l : Filter α} {s t : α → ℝ}
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 0))
    (nz : ∀ᶠ a in l, s a ≠ 0 ∧ t a ≠ 0) :
    Tendsto (fun a => rectangle f p i j (s a) (t a)) l (𝓝 (Mixed f i j p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,hδ,q⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hp) (c (ball_mem_nhds _ e)))
  have near {s t r u : ℝ} (hs : |s| < δ/2) (ht : |t| < δ/2) (hr : r ∈ Icc (0:ℝ) 1)
      (hu : u ∈ Icc (0:ℝ) 1) : p+r • (s • axis i)+u • (t • axis j) ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
    apply (norm_add_le _ _).trans_lt
    simp only [norm_smul,axis,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,
      abs_of_nonneg hr.1,abs_of_nonneg hu.1]
    linarith [mul_le_of_le_one_left (abs_nonneg s) hr.2,mul_le_of_le_one_left (abs_nonneg t) hu.2]
  filter_upwards [nz,hs (ball_mem_nhds _ (half_pos hδ)),ht (ball_mem_nhds _ (half_pos hδ))]
    with a ha sa ta
  simp only [mem_preimage,mem_ball,dist_zero_right,Real.norm_eq_abs] at sa ta
  obtain ⟨r,hr,u,hu,v⟩ := rectangleMean p i j ha.1 ha.2
    (fun r hr u hu => (q (near sa ta hr hu)).1) h k
  rw [v]
  exact (q (near sa ta (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hu))).2

end Trench.IntroductionToRealAnalysis.Chapter05.Partials
