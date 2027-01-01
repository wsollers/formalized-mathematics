import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! Facts about functions on subsets of the line used from Chapter 2 on. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
noncomputable section
open Set Filter Topology Real
variable {f g F G : ℝ → ℝ} {S I J D : Set ℝ} {a b c d e x y K L : ℝ}

/-! Limits along a set with its base point removed. -/
abbrev punct (S : Set ℝ) (c : ℝ) := 𝓝[S \ {c}] c
abbrev Cluster (S : Set ℝ) (c : ℝ) := AccPt c (𝓟 S)
abbrev Limit (S : Set ℝ) (f : ℝ → ℝ) (c L : ℝ) := Tendsto f (punct S c) (𝓝 L)

theorem punctured : ContinuousWithinAt f S c ↔ Limit S f c (f c) :=
  continuousWithinAt_sdiff_self.symm

theorem withinSeq : Tendsto f (𝓝[S] c) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 L) := by
  refine ⟨fun h u m t => h.comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall m⟩),
    fun h => tendsto_of_seq_tendsto fun u t => ?_⟩
  obtain ⟨t,m⟩ := tendsto_nhdsWithin_iff.mp t
  obtain ⟨N,k⟩ := eventually_atTop.mp m
  exact (tendsto_add_atTop_iff_nat N).mp (h (fun n => u (n+N)) (fun n => k _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat N).mpr t))

theorem limitSeq : Limit S f c L ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 L) :=
  withinSeq

theorem clusterSeq : Cluster S c ↔
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) ∧ Tendsto u atTop (𝓝 c) := by
  rw [Cluster,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,mem_closure_iff_seq_limit]

theorem commonLimit (m : Cluster S c)
    (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Tendsto u atTop (𝓝 c) →
      ∃ L, Tendsto (f ∘ u) atTop (𝓝 L)) : ∃ L, Limit S f c L := by
  obtain ⟨u,hu,t⟩ := clusterSeq.mp m
  obtain ⟨L,l⟩ := h u hu t
  refine ⟨L,limitSeq.mpr fun v hv s => ?_⟩
  let w : ℕ → ℝ := fun n => if Even n then u (n/2) else v (n/2)
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  obtain ⟨M,k⟩ := h w (fun n => by unfold w; split <;> [exact hu _; exact hv _])
    ((t.comp half).if' (s.comp half))
  have p : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have q : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) p
  have P := (k.comp p).congr (f₂ := f ∘ u) fun n => by simp [w]
  have Q := (k.comp q).congr (f₂ := f ∘ v) fun n => by
    simp [w,show ¬Even (2*n+1) by simp,show (2*n+1)/2 = n by omega]
  exact tendsto_nhds_unique P l ▸ Q

/-! The indicator of the rationals and the reciprocal-denominator function. -/
abbrev rationals := range ((↑) : ℚ → ℝ)
open Classical in
def dirichlet (x : ℝ) := if x ∈ rationals then (1:ℝ) else 0
open Classical in
def popcorn (x : ℝ) : ℝ := if h : x ∈ rationals then 1/(h.choose.den:ℝ) else 0

theorem popcorn_rat (q : ℚ) : popcorn q = 1/(q.den:ℝ) := by
  have h : (q:ℝ) ∈ rationals := mem_range_self q
  rw [popcorn,dif_pos h,Rat.cast_injective h.choose_spec]

theorem dirichletJumps (c : ℝ) : ¬ContinuousAt dirichlet c := by
  intro h
  have r := Rat.denseRange_cast (𝕜 := ℝ)
  by_cases k : c ∈ rationals
  · obtain ⟨x,i,hx⟩ := dense_irrational.inter_nhds_nonempty
      (h (Ioi_mem_nhds (show (0:ℝ) < dirichlet c by simp [dirichlet,k])))
    simp [dirichlet,show x ∉ rationals from i] at hx
  · obtain ⟨x,i,hx⟩ := r.inter_nhds_nonempty
      (h (Iio_mem_nhds (show dirichlet c < 1 by simp [dirichlet,k])))
    simp [dirichlet,show x ∈ rationals from i] at hx

def smallDen (N : ℕ) := {x : ℝ | ∃ q : ℚ, (q:ℝ) = x ∧ q.den < N}

theorem boundedSmallDen (N M : ℕ) : (Ioo (-(M:ℝ)) M ∩ smallDen N).Finite := by
  refine ((finite_Iio N).biUnion fun d _ =>
    (finite_Icc (-((M:ℤ)*d)) ((M:ℤ)*d)).image fun n : ℤ => (n:ℝ)/d).subset ?_
  rintro _ ⟨⟨u,v⟩,q,rfl,k⟩
  have p : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,lt_div_iff₀ p] at u
  rw [Rat.cast_def,div_lt_iff₀ p] at v
  refine mem_biUnion (show q.den ∈ Iio N from k) ⟨q.num,⟨?_,?_⟩,(Rat.cast_def q).symm⟩
  · exact_mod_cast (show -((M:ℝ)*q.den) ≤ q.num by linarith)
  · exact_mod_cast v.le

theorem popcornLimit (c : ℝ) : Tendsto popcorn (𝓝[≠] c) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨N,n⟩ := exists_nat_gt (1/ε)
  obtain ⟨M,m⟩ := exists_nat_gt |c|
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (abs_lt.mp m).1 (abs_lt.mp m).2),
    mem_nhdsWithin_of_mem_nhds (((boundedSmallDen N M).sdiff (t := {c})).isClosed.isOpen_compl.mem_nhds
      (show c ∈ _ by simp)),self_mem_nhdsWithin] with x h k o
  by_cases r : x ∈ rationals
  · obtain ⟨q,rfl⟩ := r
    have p : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    have w : N ≤ q.den := not_lt.mp fun l => k ⟨⟨h,q,rfl,l⟩,o⟩
    rw [popcorn_rat,dist_zero_right,norm_of_nonneg (by positivity),div_lt_iff₀ p]
    have := (div_lt_iff₀ e).mp n
    nlinarith [show (N:ℝ) ≤ q.den by exact_mod_cast w]
  · simpa [popcorn,r] using e

theorem popcornContinuity : ContinuousAt popcorn c ↔ Irrational c := by
  rw [continuousAt_iff_punctured_nhds]
  constructor
  · rintro h ⟨q,rfl⟩
    have := tendsto_nhds_unique h (popcornLimit _)
    rw [popcorn_rat] at this
    exact (one_div_pos.mpr (show 0 < (q.den:ℝ) by exact_mod_cast q.den_pos)).ne' this
  · intro h
    rw [show popcorn c = 0 from dif_neg h]; exact popcornLimit c

/-! Compact intervals, uniform continuity and slope bounds. -/
def BoundedOn (f : ℝ → ℝ) (S : Set ℝ) := ∃ B : ℝ, ∀ x ∈ S, |f x| ≤ B
def MinimumAt (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) := c ∈ S ∧ IsMinOn f S c
def MaximumAt (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) := c ∈ S ∧ IsMaxOn f S c
def SlopeBound (f : ℝ → ℝ) (S : Set ℝ) (K : ℝ) := ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*|x-y|
def Lip (f : ℝ → ℝ) (S : Set ℝ) := ∃ K, SlopeBound f S K

theorem compactBounded (h : ContinuousOn f (Icc a b)) : BoundedOn f (Icc a b) := by
  obtain ⟨B,k⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨B,k⟩

theorem attained (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    (∃ x, MinimumAt f (Icc a b) x) ∧ ∃ y, MaximumAt f (Icc a b) y :=
  ⟨isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e) h,
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e) h⟩

theorem uniformEps : UniformContinuousOn f S ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
    0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, |x-y| < δ → |f x-f y| < ε := Metric.uniformContinuousOn_iff

theorem notUniform : ¬UniformContinuousOn f S ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ x ∈ S, ∃ y ∈ S, |x-y| < δ ∧ ε ≤ |f x-f y| := by
  rw [uniformEps]; push Not; rfl

theorem compactUniform (h : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous h

theorem squareNotUniform : ¬UniformContinuous (fun x : ℝ => x^2) := by
  rw [← uniformContinuousOn_univ,notUniform]
  refine ⟨1,one_pos,fun δ d => ⟨1/δ+δ/2,trivial,1/δ,trivial,?_,?_⟩⟩
  · rw [add_sub_cancel_left,abs_of_pos (half_pos d)]; exact half_lt_self d
  · rw [show (1/δ+δ/2)^2-(1/δ)^2 = 1+δ^2/4 by field_simp; ring]
    exact (by nlinarith [sq_nonneg δ] : (1:ℝ) ≤ 1+δ^2/4).trans (le_abs_self _)

theorem reciprocalNotUniform : ¬UniformContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) := by
  rw [notUniform]
  refine ⟨1,one_pos,fun δ d => ?_⟩
  obtain ⟨t,p,q⟩ := exists_between (lt_min one_pos d)
  have r := lt_min_iff.mp q
  refine ⟨t/2,⟨by linarith,by linarith⟩,t,⟨p,r.1⟩,by rw [abs_lt]; constructor <;> linarith,?_⟩
  rw [show 1/(t/2)-1/t = 1/t by field_simp; norm_num,abs_of_pos (one_div_pos.mpr p)]
  exact (one_le_div p).mpr r.1.le

theorem lipUniform (h : Lip f S) : UniformContinuousOn f S := by
  obtain ⟨K,k⟩ := h
  exact LipschitzOnWith.uniformContinuousOn (K := K.toNNReal) (LipschitzOnWith.of_dist_le_mul
    fun x hx y hy => (k x hx y hy).trans (mul_le_mul_of_nonneg_right (le_coe_toNNReal K) (abs_nonneg _)))

theorem endpointExtension (p : a < b) (h : UniformContinuousOn f (Ioo a b)) :
    (∃ l, Tendsto f (𝓝[>] a) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[<] b) (𝓝 r) := by
  have k (c : ℝ) (m : c ∈ closure (Ioo a b)) : ∃ l, Tendsto f (𝓝[Ioo a b] c) (𝓝 l) := by
    have : (𝓝[Ioo a b] c).NeBot := mem_closure_iff_nhdsWithin_neBot.mp m
    exact cauchy_map_iff_exists_tendsto.mp
      ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le h inf_le_right)
  rw [closure_Ioo p.ne] at k
  rw [← nhdsWithin_Ioo_eq_nhdsGT p,← nhdsWithin_Ioo_eq_nhdsLT p]
  exact ⟨k a (left_mem_Icc.mpr p.le),k b (right_mem_Icc.mpr p.le)⟩

theorem additiveLinear (u : ContinuousAt f 0) (h : ∀ x y, f (x+y) = f x+f y) :
    ∃ a, ∀ x, f x = a*x := by
  let A : ℝ →+ ℝ := AddMonoidHom.mk' f h
  have c : Continuous A := continuous_of_continuousAt_zero A u
  refine ⟨f 1,fun x => ?_⟩
  have := map_real_smul A c x 1
  simpa [A,mul_comm] using this

/-! Order in either direction. -/
abbrev eitherOrder (f : ℝ → ℝ) (S : Set ℝ) := MonotoneOn f S ∨ AntitoneOn f S
abbrev eitherStrict (f : ℝ → ℝ) (S : Set ℝ) := StrictMonoOn f S ∨ StrictAntiOn f S

theorem orderDirections (f : ℝ → ℝ) (S : Set ℝ) :
    (eitherOrder f S ↔ (∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → f y ≤ f x)) ∧
    (eitherStrict f S ↔ (∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y) ∨
      (∀ x ∈ S, ∀ y ∈ S, x < y → f y < f x)) :=
  ⟨or_congr (monotoneOn_iff_forall_lt.trans ⟨fun h _ u _ v => h u v,fun h _ u _ v => h _ u _ v⟩)
      (antitoneOn_iff_forall_lt.trans ⟨fun h _ u _ v => h u v,fun h _ u _ v => h _ u _ v⟩),
    or_congr ⟨fun h _ u _ v => h u v,fun h _ u _ v => h _ u _ v⟩
      ⟨fun h _ u _ v => h u v,fun h _ u _ v => h _ u _ v⟩⟩

def infAlong (f : ℝ → ℝ) (S : Set ℝ) (l : Filter ℝ) :=
  (BddBelow (f '' S) → Tendsto f l (𝓝 (sInf (f '' S)))) ∧ (¬BddBelow (f '' S) → Tendsto f l atBot)
def supAlong (f : ℝ → ℝ) (S : Set ℝ) (l : Filter ℝ) :=
  (BddAbove (f '' S) → Tendsto f l (𝓝 (sSup (f '' S)))) ∧ (¬BddAbove (f '' S) → Tendsto f l atTop)

theorem upperApproach {l : Filter ℝ} [l.NeBot] (m : ∀ᶠ x in l, x ∈ S)
    (u : ∀ y ∈ S, ∀ᶠ x in l, f y ≤ f x) : supAlong f S l := by
  obtain ⟨z,hz⟩ := m.exists
  refine ⟨fun b => tendsto_order.mpr ⟨fun r h => ?_,fun r h => ?_⟩,fun n => tendsto_atTop.mpr fun r => ?_⟩
  · obtain ⟨_,⟨y,hy,rfl⟩,k⟩ := exists_lt_of_lt_csSup ⟨_,mem_image_of_mem f hz⟩ h
    exact (u y hy).mono fun _ => k.trans_le
  · exact m.mono fun x hx => (le_csSup b (mem_image_of_mem f hx)).trans_lt h
  · obtain ⟨_,⟨y,hy,rfl⟩,k⟩ := not_bddAbove_iff.mp n r
    exact (u y hy).mono fun _ => k.le.trans

theorem lowerApproach {l : Filter ℝ} [l.NeBot] (m : ∀ᶠ x in l, x ∈ S)
    (u : ∀ y ∈ S, ∀ᶠ x in l, f x ≤ f y) : infAlong f S l := by
  obtain ⟨z,hz⟩ := m.exists
  refine ⟨fun b => tendsto_order.mpr ⟨fun r h => ?_,fun r h => ?_⟩,fun n => tendsto_atBot.mpr fun r => ?_⟩
  · exact m.mono fun x hx => h.trans_le (csInf_le b (mem_image_of_mem f hx))
  · obtain ⟨_,⟨y,hy,rfl⟩,k⟩ := exists_lt_of_csInf_lt ⟨_,mem_image_of_mem f hz⟩ h
    exact (u y hy).mono fun _ h => h.trans_lt k
  · obtain ⟨_,⟨y,hy,rfl⟩,k⟩ := not_bddBelow_iff.mp n r
    exact (u y hy).mono fun _ h => h.trans k.le

theorem orderContinuous (u : eitherOrder f S) (k : (f '' S).OrdConnected) : ContinuousOn f S := by
  have main (f : ℝ → ℝ) (m : MonotoneOn f S) (k : (f '' S).OrdConnected) : ContinuousOn f S := by
    intro x hx
    refine tendsto_order.mpr ⟨fun r h => ?_,fun r h => ?_⟩
    · by_cases z : ∃ y ∈ S, f y ≤ r
      · obtain ⟨y,hy,l⟩ := z
        obtain ⟨t,p,q⟩ := exists_between h
        obtain ⟨w,hw,rfl⟩ := k.out (mem_image_of_mem f hy) (mem_image_of_mem f hx) ⟨l.trans p.le,q.le⟩
        have o : w < x := not_le.mp fun e => q.not_ge (m hx hw e)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds o)] with v hv e
          using p.trans_le (m hw hv (le_of_lt e))
      · push Not at z
        filter_upwards [self_mem_nhdsWithin] with v hv using z v hv
    · by_cases z : ∃ y ∈ S, r ≤ f y
      · obtain ⟨y,hy,l⟩ := z
        obtain ⟨t,p,q⟩ := exists_between h
        obtain ⟨w,hw,rfl⟩ := k.out (mem_image_of_mem f hx) (mem_image_of_mem f hy) ⟨p.le,q.le.trans l⟩
        have o : x < w := not_le.mp fun e => p.not_ge (m hw hx e)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds o)] with v hv e
          using (m hv hw (le_of_lt e)).trans_lt q
      · push Not at z
        filter_upwards [self_mem_nhdsWithin] with v hv using z v hv
  rcases u with m|m
  · exact main f m k
  · have := (main (fun x => -f x) (fun x hx y hy e => neg_le_neg (m hx hy e))
      ⟨by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z hz
        obtain ⟨w,hw,e⟩ := k.out (mem_image_of_mem f hy) (mem_image_of_mem f hx)
          (show -z ∈ Icc (f y) (f x) from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
        exact ⟨w,hw,by simp [e]⟩⟩).neg
    simpa only [Pi.neg_def,neg_neg] using this

/-! Derivatives relative to a set, and the mean value theorems. -/
def filledSlope (f : ℝ → ℝ) (c d x : ℝ) := if x = c then d else slope f c x
abbrev DerivativesOn (f F : ℝ → ℝ) (I : Set ℝ) := ∀ x ∈ I, HasDerivWithinAt f (F x) I x
abbrev InteriorD (f F : ℝ → ℝ) (a b : ℝ) := ∀ x ∈ Ioo a b, HasDerivAt f (F x) x

theorem slopeIdentity (f : ℝ → ℝ) (c x : ℝ) : slope f c x*(x-c) = f x-f c := by
  simpa [mul_comm] using sub_smul_slope f c x

theorem secantLine (h : HasDerivWithinAt f d I c) (z : ℝ) :
    (∀ x ≠ c, f c+slope f c x*(x-c) = f x) ∧
    Limit I (fun x => f c+slope f c x*(z-c)) c (f c+d*(z-c)) :=
  ⟨fun x _ => by rw [slopeIdentity]; ring,
    ((hasDerivWithinAt_iff_tendsto_slope.mp h).mul_const _).const_add _⟩

theorem filledContinuous (h : HasDerivAt f d c) : ContinuousAt (filledSlope f c d) c := by
  rw [continuousAt_iff_punctured_nhds,show filledSlope f c d c = d from if_pos rfl]
  exact (hasDerivAt_iff_tendsto_slope.mp h).congr' (eventually_mem_nhdsWithin.mono
    fun x hx => (if_neg hx).symm)

theorem filledError (x : ℝ) : f x-f c = filledSlope f c d x*(x-c) := by
  unfold filledSlope; split_ifs with h
  · simp [h]
  · exact (slopeIdentity f c x).symm

theorem filledChain (x : ℝ) (n : x ≠ c) :
    slope (f ∘ g) c x = filledSlope f (g c) d (g x)*filledSlope g c e x := by
  have k := filledError (f := f) (c := g c) (d := d) (g x)
  rw [filledError (f := g) (c := c) (d := e) x] at k
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,k]
  field_simp [sub_ne_zero.mpr n]

theorem segmentEnds (p : a < b) :
    (HasDerivWithinAt f d (Icc a b) a ↔ HasDerivWithinAt f d (Ici a) a) ∧
    (HasDerivWithinAt f d (Icc a b) b ↔ HasDerivWithinAt f d (Iic b) b) := by
  constructor <;> refine ⟨fun h => h.mono_of_mem_nhdsWithin ?_,fun h => h.mono ?_⟩
  · exact Icc_mem_nhdsGE p
  · exact fun _ h => h.1
  · exact Icc_mem_nhdsLE p
  · exact fun _ h => h.2

theorem absoluteCorner : (∀ x > (0:ℝ), slope abs 0 x = 1) ∧
    (∀ x < (0:ℝ), slope abs 0 x = -1) ∧ ¬DifferentiableAt ℝ abs (0:ℝ) := by
  refine ⟨fun x h => ?_,fun x h => ?_,not_differentiableAt_abs_zero⟩
  · simp [slope_def_field,abs_of_pos h,ne_of_gt h]
  · simp [slope_def_field,abs_of_neg h,ne_of_lt h]

theorem meanValue (p : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b) :
    ∃ c ∈ Ioo a b, f b-f a = F c*(b-a) := by
  obtain ⟨c,m,e⟩ := exists_hasDerivAt_eq_slope f F p h df
  exact ⟨c,m,by rw [e,div_mul_cancel₀ _ (sub_ne_zero.mpr p.ne')]⟩

theorem rolle (p : a < b) (h : ContinuousOn f (Icc a b)) (df : InteriorD f F a b)
    (e : f a = f b) : ∃ c ∈ Ioo a b, F c = 0 := exists_hasDerivAt_eq_zero p h e df

theorem twoFunctions (p : a < b) (hf : ContinuousOn f (Icc a b)) (df : InteriorD f F a b)
    (hg : ContinuousOn g (Icc a b)) (dg : InteriorD g G a b) :
    ∃ c ∈ Ioo a b, (f b-f a)*G c = F c*(g b-g a) := by
  obtain ⟨c,m,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f F p hf df g G hg dg
  exact ⟨c,m,by linarith⟩

theorem segmentIncrement (i : I.OrdConnected) (df : DerivativesOn f F I)
    (hx : x ∈ I) (hy : y ∈ I) (p : x < y) :
    ∃ z ∈ Ioo x y, z ∈ I ∧ f y-f x = F z*(y-x) := by
  have s := i.out hx hy
  obtain ⟨z,m,e⟩ := meanValue p (fun t ht => ((df t (s ht)).continuousWithinAt).mono s)
    (fun t ht => (df t (s (Ioo_subset_Icc_self ht))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) s))
  exact ⟨z,m,s (Ioo_subset_Icc_self m),e⟩

theorem constancy (i : I.OrdConnected) (df : DerivativesOn f (fun _ => 0) I)
    (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  rcases lt_trichotomy x y with p|p|p
  · obtain ⟨_,_,_,e⟩ := segmentIncrement i df hx hy p; linarith
  · rw [p]
  · obtain ⟨_,_,_,e⟩ := segmentIncrement i df hy hx p; linarith

theorem strictSigns (i : I.OrdConnected) (df : DerivativesOn f F I) :
    ((∀ x ∈ I, 0 < F x) → StrictMonoOn f I) ∧ ((∀ x ∈ I, F x < 0) → StrictAntiOn f I) := by
  constructor <;> intro h x hx y hy p <;> obtain ⟨z,_,m,e⟩ := segmentIncrement i df hx hy p
  · exact sub_pos.mp (e ▸ mul_pos (h z m) (sub_pos.mpr p))
  · exact sub_neg.mp (e ▸ mul_neg_of_neg_of_pos (h z m) (sub_pos.mpr p))

theorem darboux (p : a < b) (df : DerivativesOn f F (Icc a b))
    (hy : F a < y ∧ y < F b ∨ F b < y ∧ y < F a) : ∃ c ∈ Ioo a b, F c = y := by
  rcases hy with h|h
  · exact exists_hasDerivWithinAt_eq_of_gt_of_lt p.le df h.1 h.2
  · exact exists_hasDerivWithinAt_eq_of_lt_of_gt p.le df h.2 h.1

theorem boundedSlopes (i : I.OrdConnected) (df : DerivativesOn f F I)
    (h : ∀ x ∈ I, |F x| ≤ K) : SlopeBound f I K := fun x hx y hy => by
  simpa [Real.norm_eq_abs] using
    i.convex.norm_image_sub_le_of_norm_hasDerivWithin_le df h hy hx

theorem leftEndpointSlope (p : a < b) (df : InteriorD f F a b) (h : ContinuousWithinAt f (Ioo a b) a)
    (t : Tendsto F (𝓝[>] a) (𝓝 L)) : HasDerivWithinAt f L (Ici a) a :=
  hasDerivWithinAt_Ici_of_tendsto_deriv (fun x hx => (df x hx).differentiableAt.differentiableWithinAt)
    h (Ioo_mem_nhdsGT p)
    (t.congr' (mem_of_superset (Ioo_mem_nhdsGT p) fun x hx => (df x hx).deriv.symm))

def wave (x : ℝ) := sin (1/x)
theorem waveDerivative (h : x ≠ 0) : HasDerivAt wave (cos (1/x)*(-(x^2)⁻¹)) x := by
  have e : wave = sin ∘ Inv.inv := funext fun x => by simp [wave]
  rw [e,one_div]
  exact (hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv h)

theorem inverseSlope {g : ℝ → ℝ} (k : ContinuousWithinAt g J (f c)) (m : MapsTo g J I)
    (r : RightInvOn g f J) (l : g (f c) = c) (h : HasDerivWithinAt f d I c) (q : d ≠ 0) :
    HasDerivWithinAt g (1/d) J (f c) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have t : Tendsto g (𝓝[J \ {f c}] f c) (𝓝[I \ {c}] c) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by
      have := k.mono (sdiff_subset (t := {f c})); rwa [ContinuousWithinAt,l] at this,
      eventually_mem_nhdsWithin.mono fun x hx => ⟨m hx.1,fun e => hx.2 ?_⟩⟩
    rw [mem_singleton_iff,← r hx.1,show g x = c from e]
  rw [one_div]
  refine ((h.comp t).inv₀ q).congr' (eventually_mem_nhdsWithin.mono fun x hx => ?_)
  change (slope f c (g x))⁻¹ = _
  rw [slope_def_field,slope_def_field,r hx.1,l,inv_div]

/-! Taylor sums. -/
theorem taylorSum (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : taylorWithinEval f n univ a x =
    ∑ k ∈ Finset.range (n+1), iteratedDeriv k f a/k.factorial*(x-a)^k := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ,smul_eq_mul]; ring

end
end Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
