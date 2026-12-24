import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GlobalSheets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Function Complex Metric
open scoped Topology Real

namespace Puiseux
variable {r : ℝ} {E : Type*} [TopologicalSpace E] {π₁ : E → ℂ}

def punctured (r : ℝ) := ball (0:ℂ) r \ {0}
def strip (r : ℝ) := {w : ℂ | w.re < Real.log r}

def exponential (r : ℝ) : C(strip r,ℂ) :=
  ⟨fun w => exp w.val,continuous_exp.comp continuous_subtype_val⟩

lemma overDisc (pos : 0 < r) (w : strip r) : exponential r w ∈ punctured r := by
  refine ⟨?_,exp_ne_zero w.val⟩
  rw [mem_ball,dist_zero_right]
  change ‖exp w.val‖ < r
  rw [norm_exp,← Real.lt_log_iff_exp_lt pos]
  exact w.property

def lifts (r : ℝ) (π₁ : E → ℂ) := {f : C(strip r,E) | π₁ ∘ f = exponential r}

lemma evaluation (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r)) (w : strip r) :
    Bijective (fun f : lifts r π₁ =>
      (⟨f.val w,congrFun f.property w⟩ : {y : E // π₁ y = exp w.val})) := by
  letI : ContractibleSpace (strip r) :=
    (convex_halfSpace_re_lt _).contractibleSpace ⟨w.val,w.property⟩
  letI : LocallyPathConnectedSpace (strip r) :=
    (show IsOpen (strip r) from isOpen_lt continuous_re continuous_const).locallyPathConnectedSpace
  constructor
  · intro f g h
    have e : f.val w = g.val w := congrArg Subtype.val h
    exact Subtype.ext ((cov.existsUnique_continuousMap_lifts (exponential r) (a₀ := w)
      (e₀ := g.val w) (congrFun g.property w) (overDisc pos)).unique
        ⟨e,f.property⟩ ⟨rfl,g.property⟩)
  · intro y
    obtain ⟨f,⟨start,lift⟩,_⟩ := cov.existsUnique_continuousMap_lifts (exponential r)
      (a₀ := w) (e₀ := y.val) y.property (overDisc pos)
    exact ⟨⟨f,lift⟩,Subtype.ext start⟩

def turn (r : ℝ) : C(strip r,strip r) where
  toFun w := ⟨w.val + 2 * π * I,by
    change (_ + _ : ℂ).re < Real.log r
    simpa using (show w.val.re < Real.log r from w.property)⟩
  continuous_toFun := by fun_prop

def continueSheet (f : lifts r π₁) : lifts r π₁ :=
  ⟨f.val.comp (turn r),by
    funext w
    exact (congrFun f.property (turn r w)).trans (exp_periodic w.val)⟩


/-- One turn acts on all sheets at once. Evaluation identifies
the lifts with any one fiber, so the permutation has finite order. -/
lemma permutation (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (w : strip r) (fin : Finite {y : E // π₁ y = exp w.val}) :
    ∃ σ : Equiv.Perm (lifts r π₁), (∀ f, σ f = continueSheet f) ∧
      ∃ k : ℕ, 0 < k ∧ σ ^ k = 1 := by
  letI : Finite (lifts r π₁) := Finite.of_injective _ (evaluation pos cov w).1
  have inj : Injective (continueSheet (π₁ := π₁) (r := r)) := by
    intro f g eq
    apply (evaluation pos cov (turn r w)).1
    exact Subtype.ext (congrArg (fun h : lifts r π₁ => h.val w) eq)
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  exact ⟨σ,fun _ => rfl,orderOf σ,orderOf_pos σ,pow_orderOf_eq_one σ⟩

open scoped Classical

def onLog (f : lifts r π₁) (e : E) (w : ℂ) : E :=
  if h : w ∈ strip r then f.val ⟨w,h⟩ else e

lemma step (f : lifts r π₁) (e : E) (w : ℂ) :
    onLog (continueSheet f) e w = onLog f e (w + 2 * π * I) := by
  have h : w + 2 * π * I ∈ strip r ↔ w ∈ strip r := by simp [strip]
  by_cases a : w ∈ strip r
  · rw [onLog,onLog,dif_pos a,dif_pos (h.mpr a)]
    rfl
  · rw [onLog,onLog,dif_neg a,dif_neg (mt h.mp a)]

lemma periodic (σ : Equiv.Perm (lifts r π₁)) (eq : ∀ f, σ f = continueSheet f)
    {k : ℕ} (period : σ ^ k = 1) (f : lifts r π₁) (e : E) :
    Periodic (onLog f e) (k * (2 * π * I)) := by
  have many (n : ℕ) (w : ℂ) :
      onLog ((σ ^ n) f) e w = onLog f e (w + n * (2 * π * I)) := by
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,eq,step,ih]
      congr 1
      push_cast
      ring
  intro w
  rw [← many k w,period]
  rfl


lemma onLog_continuous (f : lifts r π₁) (e : E) (w : ℂ) (hw : w ∈ strip r) :
    ContinuousAt (onLog f e) w := by
  have cont : ContinuousOn (onLog f e) (strip r) := by
    rw [continuousOn_iff_continuous_restrict]
    convert f.val.continuous using 1
    ext v
    exact dif_pos v.property
  exact cont.continuousAt ((isOpen_lt continuous_re continuous_const).mem_nhds hw)

def powerLift (f : lifts r π₁) (e : E) (k : ℕ) (z : ℂ) :=
  onLog f e (k * log z)

lemma descent {k : ℕ} (f : lifts r π₁) (e : E)
    (period : Periodic (onLog f e) (k * (2 * π * I))) {z u : ℂ} (a : exp u = z) :
    powerLift f e k z = onLog f e (k * u) := by
  obtain ⟨n,eq⟩ := exp_eq_exp_iff_exists_int.mp
    ((exp_log (show z ≠ 0 by rw [← a]; exact exp_ne_zero u)).trans a.symm)
  rw [powerLift,eq,show (k : ℂ) * (u + n * (2 * π * I)) =
    k * u + n * (k * (2 * π * I)) by ring]
  exact period.int_mul n _

lemma log_strip {k : ℕ} {z : ℂ} (ne : z ≠ 0) (small : z ^ k ∈ ball (0:ℂ) r) :
    (k : ℂ) * log z ∈ strip r := by
  rw [mem_ball,dist_zero_right] at small
  have pos := (norm_nonneg _).trans_lt small
  change (_ : ℂ).re < Real.log r
  rw [Real.lt_log_iff_exp_lt pos,← norm_exp,exp_nat_mul,exp_log ne]
  exact small

/-- Near a point of the slit use a logarithm centered at that point.
All choices agree after the power substitution. -/
lemma localLift {k : ℕ} (f : lifts r π₁) (e : E)
    (period : Periodic (onLog f e) (k * (2 * π * I))) {z : ℂ}
    (ne : z ≠ 0) (small : z ^ k ∈ ball (0:ℂ) r) :
    ContinuousAt (powerLift f e k) z ∧ π₁ (powerLift f e k z) = z ^ k := by
  have inside := log_strip ne small
  constructor
  · let u := fun y => log z + log (y / z)
    have diff : ContinuousAt u z := by
      have slit : z / z ∈ slitPlane := by simp [div_self ne]
      exact continuousAt_const.add ((continuousAt_id.div_const z).clog slit)
    have val : u z = log z := by simp [u,div_self ne]
    have c := onLog_continuous f e ((k:ℂ) * u z) (by rwa [val])
    apply (c.comp (f := fun y => (k:ℂ) * u y) (continuousAt_const.mul diff)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ne] with y hy
    apply descent f e period
    unfold u
    rw [exp_add,exp_log ne,exp_log (div_ne_zero hy ne),mul_div_cancel₀ _ ne]
  · rw [powerLift,onLog,dif_pos inside]
    refine (congrFun f.property ⟨_,inside⟩).trans ?_
    change exp ((k:ℂ) * log z) = z ^ k
    rw [exp_nat_mul,exp_log ne]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {height : E → F}

def branches (π₁ : E → ℂ) (height : E → F) (r : ℝ) :=
  ∀ y, π₁ y ∈ punctured r → ∃ α : ℂ → F, DifferentiableAt ℂ α (π₁ y) ∧
    ∀ᶠ t in 𝓝 y, height t = α (π₁ t)

lemma extend {k : ℕ} (pos : 0 < r) (kp : 0 < k) (f : lifts r π₁) (e : E)
    (period : Periodic (onLog f e) (k * (2 * π * I)))
    (charts : branches π₁ height r)
    (bound : ∃ M : ℝ, ∀ y, π₁ y ∈ punctured r → ‖height y‖ ≤ M)
    (central : ∀ t, ((0,t) : ℂ × F) ∈ closure
      ((fun y => (π₁ y,height y)) '' (π₁ ⁻¹' punctured r)) → t = 0) :
    let D := {z : ℂ | z ^ k ∈ ball (0:ℂ) r}
    ∃ g : ℂ → F, DifferentiableOn ℂ g D ∧ g 0 = 0 ∧
      ∀ z ∈ D, z ≠ 0 → π₁ (powerLift f e k z) = z ^ k ∧
        g z = height (powerLift f e k z) := by
  intro D
  let G := powerLift f e k
  let u := height ∘ G
  have openD : IsOpen D := isOpen_ball.preimage (continuous_id.pow k)
  have near := openD.mem_nhds (show 0 ∈ D by simp [D,zero_pow kp.ne',pos])
  have lift (z) (hz : z ∈ D \ {0}) : ContinuousAt G z ∧ π₁ (G z) = z ^ k :=
    localLift f e period hz.2 hz.1
  have hit (z) (hz : z ∈ D \ {0}) : π₁ (G z) ∈ punctured r := by
    rw [(lift z hz).2]
    exact ⟨hz.1,pow_ne_zero _ hz.2⟩
  have diff : DifferentiableOn ℂ u (D \ {0}) := by
    intro z hz
    obtain ⟨α,d,chart⟩ := charts _ (hit z hz)
    rw [(lift z hz).2] at d
    have op : IsOpen (D \ {0}) := openD.sdiff isClosed_singleton
    apply DifferentiableAt.differentiableWithinAt
    apply (d.comp z (differentiableAt_id.pow k)).congr_of_eventuallyEq
    filter_upwards [(lift z hz).1.eventually chart,op.mem_nhds hz] with t eq ht
    exact eq.trans (congrArg α (lift t ht).2)
  obtain ⟨M,bd⟩ := bound
  have b : BddAbove ((norm ∘ u) '' (D \ {0})) := by
    refine ⟨M,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact bd _ (hit z hz)
  let g := update u 0 (limUnder (𝓝[≠] (0:ℂ)) u)
  have dg : DifferentiableOn ℂ g D :=
    Complex.differentiableOn_update_limUnder_of_bddAbove near diff b
  have eq (z : ℂ) (ne : z ≠ 0) : g z = u z := update_of_ne ne _ _
  refine ⟨g,dg,?_,fun z hz ne => ⟨(lift z ⟨hz,ne⟩).2,eq z ne⟩⟩
  apply central
  have lim : Tendsto (fun z : ℂ => (z ^ k,g z)) (𝓝[≠] 0) (𝓝 (0,g 0)) := by
    simpa [zero_pow kp.ne'] using
      (((continuous_id.pow k).continuousAt.prodMk_nhds
        (dg.continuousOn.continuousAt near)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  apply mem_closure_of_tendsto lim
  filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with z hz ne
  exact ⟨G z,hit z ⟨hz,ne⟩,Prod.ext (lift z ⟨hz,ne⟩).2 (eq z ne).symm⟩


end Puiseux

open Puiseux

/-- Continuation in the proof of Puiseux's theorem (pp. 195–196).
The logarithm keeps track of all the successive slit sectors.
Translation by a full turn permutes the lifts, and its order works
for all the branches at once. -/
theorem p195_l31 {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {r : ℝ} {π₁ : E → ℂ} {height : E → F}
    (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (w : strip r) (fin : Finite {y : E // π₁ y = exp w.val})
    (charts : branches π₁ height r)
    (bound : ∃ M : ℝ, ∀ y, π₁ y ∈ punctured r → ‖height y‖ ≤ M)
    (central : ∀ t, ((0,t) : ℂ × F) ∈ closure
      ((fun y => (π₁ y,height y)) '' (π₁ ⁻¹' punctured r)) → t = 0) :
    ∃ (σ : Equiv.Perm (lifts r π₁)) (k : ℕ),
      (∀ f, σ f = continueSheet f) ∧ 0 < k ∧ σ ^ k = 1 ∧
      ∀ e : E, π₁ e = exp w.val →
        ∃ f : lifts r π₁, f.val w = e ∧
          let D := {z : ℂ | z ^ k ∈ ball (0:ℂ) r}
          ∃ g : ℂ → F, DifferentiableOn ℂ g D ∧ g 0 = 0 ∧
            ∀ z ∈ D, z ≠ 0 → π₁ (powerLift f e k z) = z ^ k ∧
              g z = height (powerLift f e k z) := by
  obtain ⟨σ,step,k,kp,period⟩ := Puiseux.permutation pos cov w fin
  refine ⟨σ,k,step,kp,period,?_⟩
  intro e he
  obtain ⟨f,hf⟩ := (evaluation pos cov w).2 ⟨e,he⟩
  exact ⟨f,congrArg Subtype.val hf,Puiseux.extend pos kp f e
    (Puiseux.periodic σ step period f e) charts bound central⟩
abbrev PuiseuxSheetPermutation := @p195_l31


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
