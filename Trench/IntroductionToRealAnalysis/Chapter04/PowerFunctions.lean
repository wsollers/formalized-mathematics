import Trench.IntroductionToRealAnalysis.Chapter04.RealSequences
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.Dini

/-!
Uniform convergence of sequences of functions, and the value, derivative coefficients and primitive
coefficients of a centered power series.
-/

namespace Trench.IntroductionToRealAnalysis.Chapter04.PowerFunctions
open Filter Set RealSequences
open scoped Topology

noncomputable section

variable {α : Type*} {S T : Set α} {F G : ℕ → α → ℝ} {f g : α → ℝ}
variable {u : Sequence} {a b r ρ x : ℝ}

/-! ### Uniform limits -/

def PW (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) := ∀ x ∈ S, Lim (fun n => F n x) (f x)
abbrev UC (F : ℕ → α → ℝ) (f : α → ℝ) (S : Set α) := TendstoUniformlyOn F f atTop S
def functionPrefix (u : ℕ → α → ℝ) (n : ℕ) (x : α) := prefixSum (fun k => u k x) (n+1)
def slide (n : ℕ) (x : ℝ) := x+reciprocal n

theorem uniformlyEps : UC F f S ↔ ∀ ε : ℝ, 0 < ε →
    ∃ N, ∀ n ≥ N, ∀ x ∈ S, |F n x - f x| < ε := by
  simp only [UC,Metric.tendstoUniformlyOn_iff,eventually_atTop,dist_comm (f _),Real.dist_eq]

theorem uniformBand (h : UC F f S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ S, f x-ε < F n x ∧ F n x < f x+ε :=
  (eventually_atTop.mpr (uniformlyEps.mp h ε he)).mono fun _ k x hx =>
    have q := abs_lt.mp (k x hx); ⟨by linarith,by linarith⟩

theorem pointwiseEps : PW F f S ↔ ∀ x ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ N, ∀ n ≥ N, |F n x - f x| < ε := forall₂_congr fun _ _ => limitEps

theorem uniformPointwise (h : UC F f S) : PW F f S := fun _ hx => h.tendsto_at hx
theorem uniformSubset (h : UC F f S) (i : T ⊆ S) : UC F f T := h.mono i

theorem uniformAdd (h : UC F f S) (i : UC G g S) :
    UC (fun n x => F n x+G n x) (fun x => f x+g x) S := h.add i

theorem uniformContinuity [TopologicalSpace α] (h : ∀ n, ContinuousOn (F n) S) (t : UC F f S) :
    ContinuousOn f S := t.continuousOn (Eventually.of_forall h).frequently

theorem later (h : UC F f S) : UC (fun n => F (n+1)) f S :=
  fun v hv => (tendsto_add_atTop_nat 1).eventually (h v hv)

theorem slideProduct :
    UC slide id univ ∧ ¬UC (fun n x => slide n x * slide n x) (fun x => x*x) univ := by
  constructor
  · refine uniformlyEps.mpr fun ε p => ?_
    obtain ⟨N,h⟩ := limitEps.mp reciprocalZero ε p
    exact ⟨N,fun n hn x _ => by simpa only [slide,id,add_sub_cancel_left,sub_zero] using h n hn⟩
  · intro h
    obtain ⟨N,h⟩ := uniformlyEps.mp h 1 one_pos
    have k := h N le_rfl (idx N) trivial
    have p := idxPos N
    rw [show slide N (idx N)*slide N (idx N)-idx N*idx N = 2+reciprocal N^2 by
      simp only [slide,reciprocal]; field_simp; ring,abs_of_pos (by positivity)] at k
    nlinarith [sq_nonneg (reciprocal N)]

theorem diniDistance {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (h : ∀ n, ContinuousOn (F n) (Icc a b))
    (k : ContinuousOn f (Icc a b)) (t : PW F f (Icc a b))
    (m : ∀ x ∈ Icc a b, Monotone (fun n => |F n x-f x|) ∨ Antitone (fun n => |F n x-f x|)) :
    UC F f (Icc a b) := by
  have z (x) (hx : x ∈ Icc a b) : Lim (fun n => |F n x-f x|) 0 := distanceLimit.mp (t x hx)
  have q := Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (F := fun n x => |F n x-f x|) (f := fun _ => 0) (fun n => ((h n).sub k).abs)
    (fun x hx => (m x hx).elim (fun p i j _ => by
      have e (n) : |F n x-f x| = 0 := le_antisymm (p.ge_of_tendsto (z x hx) n) (abs_nonneg _)
      change |F j x-f x| ≤ |F i x-f x|; rw [e,e]) id) continuousOn_const z
  refine uniformlyEps.mpr fun ε p => ?_
  obtain ⟨N,w⟩ := uniformlyEps.mp q ε p
  exact ⟨N,fun n hn x hx => by simpa using w n hn x hx⟩

theorem geometricCore {c : ℝ} (i : 0 ≤ c) (j : c < 1) :
    UC (functionPrefix (fun k x => x^k)) (fun x => 1/(1-x)) (Icc (-c) c) := by
  have l (x) (hx : x ∈ Icc (-c) c) : |x| ≤ c := abs_le.mpr hx
  refine (later (tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one i j)
    fun n x hx => ?_)).congr_right fun x hx => ?_
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg x) (l x hx) n
  · rw [one_div]; exact tsum_geometric_of_abs_lt_one ((l x hx).trans_lt j)

/-! ### Values of power series -/

def expCoeff (k : ℕ) := (1:ℝ)/k.factorial
def poly (u : Sequence) (a : ℝ) (n : ℕ) (x : ℝ) := prefixSum (Power u (x-a)) n
def value (u : Sequence) (a x : ℝ) := ∑' k, Power u (x-a) k
def dc (u : Sequence) (k : ℕ) := idx k * u (k+1)
def ic (u : Sequence) : Sequence
  | 0 => 0
  | k+1 => u k/idx k

theorem centerValue (u : Sequence) (a : ℝ) : value u a a = u 0 := by
  rw [value,sub_self]; exact (unconditional (atCenter u).1 (atCenter u).2).tsum_eq

theorem dcIc (u : Sequence) : dc (ic u) = u := funext fun k => mul_div_cancel₀ _ (idxPos k).ne'

theorem weightTail (u : Sequence) (z : ℝ) :
    Tail (Power (fun n => n*u n) z) 1 = fun k => z*Power (dc u) z k := by
  funext k; simp only [Tail,Power,dc]; push_cast; ring

theorem innerOfConv {z : ℝ} (h : seriesConv (Power u z)) : inside u |z| := fun _ k =>
  absoluteBridge.mpr (PowerSums.inner h k).of_abs

theorem evaluates (h : inside u ρ) (hx : |x-a| < ρ) :
    absolute (Power u (x-a)) ∧ OrderedSum (Power u (x-a)) (value u a x) :=
  ⟨h _ hx,(absoluteBridge.mp (h _ hx)).hasSum.tendsto_sum_nat⟩

theorem weighted (i : 0 ≤ r) (j : r < 1) : Summable (fun k => idx k*r^k) := by
  have n : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg i]
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 n).add
    (summable_geometric_of_norm_lt_one n)).congr fun k => ?_
  simp only [idx]; ring

theorem dcInside (h : inside u ρ) : inside (dc u) ρ := fun w k => by
  obtain ⟨s,ws,sr⟩ := exists_between k
  have s0 : 0 < s := (abs_nonneg w).trans_lt ws
  obtain ⟨B,hB⟩ := convBounded ⟨_,termsVanish (absoluteConv (h s (by rwa [abs_of_pos s0])))⟩
  refine absoluteBridge.mpr (Summable.of_norm_bounded ((weighted (r := |w|/s) (by positivity)
    ((div_lt_one s0).mpr ws)).mul_left (B/s)) fun n => ?_)
  have q := hB (n+1)
  rw [Power,abs_mul,abs_pow,abs_of_pos s0] at q
  rw [Power,dc,norm_mul,norm_mul,norm_pow,Real.norm_of_nonneg (idxPos n).le,Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc idx n*|u (n+1)| * |w|^n = (|u (n+1)| * s^(n+1))*(idx n*(|w|/s)^n/s) := by
        rw [div_pow,pow_succ]; field_simp
    _ ≤ B*(idx n*(|w|/s)^n/s) := mul_le_mul_of_nonneg_right q (by positivity)
    _ = _ := by ring

theorem icInside (h : inside u ρ) : inside (ic u) ρ := fun w k => by
  refine absoluteBridge.mpr ((summable_nat_add_iff 1).mp (Summable.of_norm_bounded
    ((absoluteBridge.mp (h w k)).norm.mul_left |w|) fun n => ?_))
  have p := idxPos n
  simp only [Power,ic,norm_mul,norm_div,norm_pow,Real.norm_eq_abs,abs_of_pos p,pow_succ]
  rw [show |u n|/idx n*(|w|^n*|w|) = |w| * (|u n| * |w|^n)/idx n by ring]
  exact div_le_self (by positivity) (by simp [idx])

theorem coreBound (h : inside u ρ) (i : 0 ≤ r) (j : r < ρ) :
    Summable (fun n => |u n| * r^n) ∧ ∀ n, ∀ x ∈ Icc (a-r) (a+r),
      ‖Power u (x-a) n‖ ≤ |u n| * r^n := by
  refine ⟨(absoluteBridge.mp (h r (by rwa [abs_of_nonneg i]))).abs.congr fun n => ?_,
    fun n x hx => ?_⟩
  · rw [Power,abs_mul,abs_pow,abs_of_nonneg i]
  · rw [Power,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) n) (norm_nonneg _)

theorem coreLimit (h : inside u ρ) (a : ℝ) (i : 0 < r) (j : r < ρ) :
    UC (poly u a) (value u a) (Icc (a-r) (a+r)) :=
  have q := coreBound (a := a) h i.le j
  tendstoUniformlyOn_tsum_nat q.1 q.2

theorem differentiates (h : inside u ρ) (hx : |x-a| < ρ) :
    HasDerivAt (value u a) (value (dc u) a x) x ∧
    OrderedSum (Power (dc u) (x-a)) (value (dc u) a x) := by
  refine ⟨?_,(evaluates (dcInside h) hx).2⟩
  obtain ⟨s,xs,sr⟩ := exists_between hx
  have s0 : 0 < s := (abs_nonneg _).trans_lt xs
  have H := (coreBound (a := a) (dcInside h) s0.le sr).1
  have hs : Summable fun n => |u n| * (n*s^(n-1)) := (summable_nat_add_iff 1).mp
    (H.congr fun n => by
      rw [dc,abs_mul,abs_of_pos (idxPos n),Nat.add_sub_cancel]; push_cast; ring)
  have hx : x ∈ Ioo (a-s) (a+s) := by
    have := abs_lt.mp xs; constructor <;> linarith
  have D : HasDerivAt (value u a) (∑' n : ℕ, u n*(n*(x-a)^(n-1))) x :=
    hasDerivAt_tsum_of_isPreconnected (g := fun n z => Power u (z-a) n)
    (g' := fun n z => u n*(n*(z-a)^(n-1))) hs isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      simpa [Power] using (((hasDerivAt_id y).sub_const a).pow n).const_mul (u n))
    (fun n y hy => by
      rw [norm_mul,norm_mul,norm_pow,Real.norm_natCast]
      have : |y-a| ≤ s := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) this _) n.cast_nonneg) (abs_nonneg _))
    hx (absoluteBridge.mp (h _ (xs.trans sr))) hx
  have t := absoluteBridge.mp (dcInside h _ (xs.trans sr))
  have e (n : ℕ) : Power (dc u) (x-a) n = u (n+1)*((n+1:ℕ)*(x-a)^(n+1-1)) := by
    rw [Power,dc,Nat.add_sub_cancel]; push_cast; ring
  have v : value (dc u) a x = ∑' n : ℕ, u n*(n*(x-a)^(n-1)) := by
    have t : Summable fun n : ℕ => u n*(n*(x-a)^(n-1)) :=
      (summable_nat_add_iff 1).mp (t.congr e)
    rw [t.tsum_eq_zero_add,
      Nat.cast_zero,zero_mul,mul_zero,zero_add]
    exact tsum_congr e
  exact v ▸ D

theorem coreUniform (h : inside u ρ) (a : ℝ) :
    (∀ r, 0 < r → r < ρ → UC (fun n => poly u a (n+1)) (value u a) (Icc (a-r) (a+r))) ∧
    ContinuousOn (value u a) (Ioo (a-ρ) (a+ρ)) :=
  ⟨fun _ i j => later (coreLimit h a i j),fun x hx => (differentiates h
    (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1.continuousAt.continuousWithinAt⟩

theorem dcIterate (h : inside u ρ) (n : ℕ) : inside (dc^[n] u) ρ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact dcInside ih

theorem derivativePolynomials (h : inside u ρ) (a : ℝ) (n : ℕ) :
    inside (dc^[n] u) ρ ∧ ∀ r, 0 < r → r < ρ →
      UC (poly (dc^[n] u) a) (value (dc^[n] u) a) (Icc (a-r) (a+r)) :=
  ⟨dcIterate h n,fun _ => coreLimit (dcIterate h n) a⟩

theorem iteratedValue (h : inside u ρ) (a : ℝ) (n : ℕ) :
    EqOn (iteratedDeriv n (value u a)) (value (dc^[n] u) a) (Ioo (a-ρ) (a+ρ)) ∧
    ∀ x ∈ Ioo (a-ρ) (a+ρ), DifferentiableAt ℝ (iteratedDeriv n (value u a)) x := by
  have D (n x) (hx : x ∈ Ioo (a-ρ) (a+ρ)) := (differentiates (dcIterate h n) (x := x) (a := a)
    (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1
  have E (n) : EqOn (iteratedDeriv n (value u a)) (value (dc^[n] u) a) (Ioo (a-ρ) (a+ρ)) := by
    induction n with
    | zero => intro _ _; rw [iteratedDeriv_zero]; rfl
    | succ n ih =>
        intro x hx
        rw [iteratedDeriv_succ,(ih.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq,
          (D n x hx).deriv,Function.iterate_succ_apply']
  exact ⟨E n,fun x hx => (D n x hx).differentiableAt.congr_of_eventuallyEq
    ((E n).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))⟩

theorem derivativeRadius (u : Sequence) :
    (∀ ρ, Radius (Power u) ρ → Radius (Power (dc u)) ρ) ∧
      (entire (Power u) → entire (Power (dc u))) := by
  refine ⟨fun ρ h => ⟨h.1,dcInside h.2.1,fun z k s => ?_⟩,fun h z =>
    dcInside (ρ := |z|+1) (fun w _ => h w) z (by linarith)⟩
  obtain ⟨w,p,q⟩ := exists_between k
  have w0 := h.1.trans_lt p
  rw [← abs_of_pos w0] at p q
  refine h.2.2 w p ((tailConv 1).mpr (Eq.subst (motive := seriesConv) ?_
    ((tailConv 1).mp (absoluteConv (icInside (innerOfConv s) w q)))))
  funext n
  rw [Tail,Tail,Power,Power,ic,dc,mul_div_cancel_left₀ _ (idxPos n).ne']

/-- The primitive series has the original sum as its derivative. -/
theorem primitiveValue (h : inside u ρ) (hx : |x-a| < ρ) :
    inside (ic u) ρ ∧ HasDerivAt (value (ic u) a) (value u a x) x ∧
    OrderedSum (fun k => u k/idx k*(x-a)^(k+1)) (value (ic u) a x) := by
  have i := icInside h
  have d := (differentiates i hx).1
  rw [dcIc] at d
  refine ⟨i,d,(tailOrdered (x := Power (ic u) (x-a)) 1).mpr ?_⟩
  simpa [prefixSum,Power,ic] using (evaluates i hx).2

theorem weightedGeometric (hx : x ∈ Ioo (-1:ℝ) 1) :
    OrderedSum (fun k => idx k*x^k) (1/(1-x)^2) ∧
    OrderedSum (fun k => idx k*x^(k+1)) (x/(1-x)^2) := by
  have n : ‖x‖ < 1 := abs_lt.mpr hx
  have p : 1-x ≠ 0 := by linarith [hx.2]
  have s : OrderedSum (fun k => idx k*x^k) (1/(1-x)^2) := by
    have v : x/(1-x)^2+(1-x)⁻¹ = 1/(1-x)^2 := by field_simp; ring
    rw [← v]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one n).add
      (hasSum_geometric_of_norm_lt_one n)).tendsto_sum_nat.congr fun m =>
        Finset.sum_congr rfl fun i _ => by simp only [idx]; ring
  refine ⟨s,?_⟩
  convert scaleOrdered x s using 1
  · funext k; ring
  · ring

end

end Trench.IntroductionToRealAnalysis.Chapter04.PowerFunctions
