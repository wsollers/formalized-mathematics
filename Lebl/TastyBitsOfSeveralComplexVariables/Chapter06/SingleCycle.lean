import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SheetPermutation
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Data.ZMod.QuotientGroup

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Function Complex Metric
open scoped Topology Real

namespace Puiseux
variable {r : ℝ} {E : Type*} [TopologicalSpace E] {π₁ : E → ℂ}
  {σ : Equiv.Perm (lifts r π₁)}

def rotate (w : strip r) (n : ℤ) : strip r :=
  ⟨w.val + n * (2 * π * I),by
    change (_ + _ : ℂ).re < Real.log r
    simpa using (show w.val.re < Real.log r from w.property)⟩

lemma translated (step : ∀ f, σ f = continueSheet f) (f : lifts r π₁) (w : strip r)
    (n : ℤ) : ((σ ^ n) f).val w = f.val (rotate w n) := by
  induction n using Int.induction_on generalizing w with
  | zero => simp [rotate]
  | succ n ih =>
    rw [add_comm (n:ℤ) 1,zpow_add,zpow_one,Equiv.Perm.mul_apply,step]
    change ((σ ^ (n:ℤ)) f).val (turn r w) = _
    rw [ih]
    congr 1
    apply Subtype.ext
    change w.val + 2 * π * I + _ = w.val + _
    push_cast
    ring
  | pred n ih =>
    have a := ih (rotate w (-1))
    rw [show -(n:ℤ) = 1 + (-(n:ℤ) - 1) by ring,zpow_add,zpow_one,Equiv.Perm.mul_apply,step] at a
    have e : turn r (rotate w (-1)) = w := by
      apply Subtype.ext
      change w.val + ((-1:ℤ) : ℂ) * (2 * π * I) + 2 * π * I = w.val
      push_cast
      ring
    change ((σ ^ (-(n:ℤ) - 1)) f).val (turn r (rotate w (-1))) = _ at a
    rw [e] at a
    rw [a]
    congr 1
    apply Subtype.ext
    simp only [rotate]
    push_cast
    ring

lemma overlap (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (step : ∀ f, σ f = continueSheet f) {f g : lifts r π₁} {w v : strip r}
    (eq : f.val w = g.val v) : ∃ n : ℤ, w = rotate v n ∧ (σ ^ n) f = g := by
  have h : exp w.val = exp v.val :=
    (congrFun f.property w).symm.trans ((congrArg π₁ eq).trans (congrFun g.property v))
  obtain ⟨n,e⟩ := exp_eq_exp_iff_exists_int.mp h
  have same : w = rotate v n := Subtype.ext e
  refine ⟨n,same,(evaluation pos cov v).1 (Subtype.ext ?_)⟩
  change ((σ ^ n) f).val v = g.val v
  rwa [translated step,← same]

lemma openRange (cov : IsCoveringMapOn π₁ (punctured r)) (all : ∀ y, π₁ y ∈ punctured r)
    (f : lifts r π₁) : IsOpen (range f.val) := by
  have proj : IsLocalHomeomorph π₁ := fun y => cov.isLocalHomeomorphOn y (all y)
  have localExp : IsLocalHomeomorph exp := fun z =>
    isCoveringMapOn_exp.isLocalHomeomorphOn z (exp_ne_zero z)
  have op : IsOpen (strip r) := isOpen_lt continuous_re continuous_const
  have comp : IsLocalHomeomorph (π₁ ∘ f.val) := by
    rw [f.property]
    exact localExp.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact (comp.of_comp proj f.val.continuous).isOpenMap.isOpen_range


/-- Different lifts with intersecting images differ by a translation.
Their images are therefore equal. Connectedness leaves a single image. -/
lemma fullRange [PreconnectedSpace E] (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r) (step : ∀ f, σ f = continueSheet f) (w : strip r)
    (f : lifts r π₁) : Surjective f.val := by
  have closed : IsClosed (range f.val) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    have ne : π₁ y ≠ 0 := (all y).2
    let v : strip r := ⟨log (π₁ y),by
      change (log _).re < Real.log r
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr ne)
        (by simpa [mem_ball] using (all y).1)⟩
    obtain ⟨g,hg⟩ := (evaluation pos cov v).2 ⟨y,(exp_log ne).symm⟩
    have mem : g.val v = y := congrArg Subtype.val hg
    refine ⟨range g.val,?_,openRange cov all g,⟨v,mem⟩⟩
    rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
    obtain ⟨n,_,e⟩ := overlap pos cov step (f := f) (g := g) eq
    exact hy ⟨rotate v n,by rw [← translated step,e,mem]⟩
  have eq := IsClopen.eq_univ ⟨closed,openRange cov all f⟩ ⟨_,mem_range_self w⟩
  exact fun y => eq.symm.subset (mem_univ y)

lemma cyclic [PreconnectedSpace E] (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r) (step : ∀ f, σ f = continueSheet f) (w : strip r)
    (f : lifts r π₁) :
    Bijective (fun τ : Subgroup.zpowers σ => τ.val f) := by
  have trans (g : lifts r π₁) : ∃ n : ℤ, (σ ^ n) f = g := by
    obtain ⟨v,hv⟩ := fullRange pos cov all step w f (g.val w)
    obtain ⟨n,_,e⟩ := overlap pos cov step (f := f) (g := g) hv
    exact ⟨n,e⟩
  constructor
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    change a f = b f at h
    apply Subtype.ext
    change a = b
    obtain ⟨p,rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨q,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    ext g
    obtain ⟨n,rfl⟩ := trans g
    rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← zpow_add,← zpow_add,
      add_comm p,add_comm q,zpow_add,zpow_add,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h]
  · intro g
    obtain ⟨n,e⟩ := trans g
    exact ⟨⟨σ ^ n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩,e⟩

lemma degree [PreconnectedSpace E] (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r) (step : ∀ f, σ f = continueSheet f) (w : strip r)
    (f : lifts r π₁) : orderOf σ = Nat.card {y : E // π₁ y = exp w.val} := by
  rw [← Nat.card_zpowers]
  exact Nat.card_congr ((Equiv.ofBijective _ (cyclic pos cov all step w f)).trans
    (Equiv.ofBijective _ (evaluation pos cov w)))


/-- Two logarithms which lift to the same point differ by a whole
number of cycles. After division by the degree they exponentiate
to the same parameter. -/
lemma uniqueParameter [PreconnectedSpace E] (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r) (step : ∀ f, σ f = continueSheet f)
    {k : ℕ} (kp : 0 < k) (deg : orderOf σ = k)
    (f : lifts r π₁) (e : E) {x y : ℂ} (nx : x ≠ 0) (ny : y ≠ 0)
    (sx : x ^ k ∈ ball (0:ℂ) r) (sy : y ^ k ∈ ball (0:ℂ) r)
    (eq : powerLift f e k x = powerLift f e k y) : x = y := by
  let u : strip r := ⟨_,log_strip nx sx⟩
  let v : strip r := ⟨_,log_strip ny sy⟩
  rw [powerLift,powerLift,onLog,onLog,dif_pos (log_strip nx sx),dif_pos (log_strip ny sy)] at eq
  obtain ⟨n,h,fix⟩ := overlap pos cov step (f := f) (g := f) (w := u) (v := v) eq
  have power : σ ^ n = 1 := congrArg Subtype.val
    ((cyclic pos cov all step u f).1 (a₁ := ⟨σ ^ n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩)
      (a₂ := 1) fix)
  have div : (k:ℤ) ∣ n := by rw [← deg,orderOf_dvd_iff_zpow_eq_one]; exact power
  obtain ⟨q,rfl⟩ := div
  have logEq : log x = log y + q * (2 * π * I) := by
    apply mul_left_cancel₀ (show (k:ℂ) ≠ 0 by exact_mod_cast kp.ne')
    have a := congrArg Subtype.val h
    change (k:ℂ) * log x = k * log y + (((k:ℤ) * q:ℤ):ℂ) * (2 * π * I) at a
    rw [a]
    push_cast
    ring
  have same := exp_eq_exp_iff_exists_int.mpr ⟨q,logEq⟩
  rwa [exp_log nx,exp_log ny] at same

lemma hits [PreconnectedSpace E] (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r) (step : ∀ f, σ f = continueSheet f)
    {k : ℕ} (kp : 0 < k) (deg : orderOf σ = k)
    (f : lifts r π₁) (e y : E) :
    ∃ z : ℂ, z ^ k ∈ ball (0:ℂ) r ∧ z ≠ 0 ∧ powerLift f e k z = y := by
  have per := periodic σ step (show σ ^ k = 1 by rw [← deg,pow_orderOf_eq_one]) f e
  let v : strip r := ⟨Real.log r - 1,by
    change (_ : ℂ).re < Real.log r
    simp⟩
  obtain ⟨w,rfl⟩ := fullRange pos cov all step v f y
  let t := w.val / k
  have eq : (k:ℂ) * t = w.val := mul_div_cancel₀ _ (by exact_mod_cast kp.ne')
  refine ⟨exp t,?_,exp_ne_zero _,?_⟩
  · rw [← exp_nat_mul,eq]
    exact (overDisc pos w).1
  · rw [descent f e per (u := t) rfl,eq,onLog,dif_pos w.property]


/-- A connected finite covering has one cycle. The parametrization
therefore has precisely the given degree in its first coordinate. -/
lemma parametrize [PreconnectedSpace E] {k : ℕ} {height : E → ℂ}
    (pos : 0 < r) (cov : IsCoveringMapOn π₁ (punctured r))
    (all : ∀ y, π₁ y ∈ punctured r)
    (card : ∀ z ∈ punctured r, Nat.card {y : E // π₁ y = z} = k)
    (kp : 0 < k) (charts : branches π₁ height r)
    (inj : Injective (fun y => (π₁ y,height y)))
    (bound : ∃ M : ℝ, ∀ y, π₁ y ∈ punctured r → ‖height y‖ ≤ M)
    (central : ∀ t, ((0,t) : ℂ × ℂ) ∈ closure
      ((fun y => (π₁ y,height y)) '' (π₁ ⁻¹' punctured r)) → t = 0) :
    let D := {z : ℂ | z ^ k ∈ ball (0:ℂ) r}
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ g 0 = 0 ∧
      InjOn (fun z => (z ^ k,g z)) D ∧
      (fun z => (z ^ k,g z)) '' D = insert (0,0) (range fun y => (π₁ y,height y)) := by
  intro D
  let w : strip r := ⟨Real.log r - 1,by
    change (_ : ℂ).re < Real.log r
    simp⟩
  have count : Nat.card {y : E // π₁ y = exp w.val} = k := card _ (overDisc pos w)
  obtain ⟨ne,fin⟩ := Nat.card_pos_iff.mp (count.symm ▸ kp : 0 < Nat.card {y : E // π₁ y = exp w.val})
  obtain ⟨e,he⟩ := ne.some
  obtain ⟨σ,step,_⟩ := permutation pos cov w fin
  obtain ⟨f,_⟩ := (evaluation pos cov w).2 ⟨e,he⟩
  have deg := (degree pos cov all step w f).trans count
  have per := periodic σ step (show σ ^ k = 1 by rw [← deg,pow_orderOf_eq_one]) f e
  obtain ⟨g,d,zero,eq⟩ := extend pos kp f e per charts bound central
  let G := fun y => (π₁ y,height y)
  have pair (z) (hz : z ∈ D) (nz : z ≠ 0) : G (powerLift f e k z) = (z ^ k,g z) :=
    Prod.ext (eq z hz nz).1 (eq z hz nz).2.symm
  refine ⟨g,d,zero,?_,?_⟩
  · intro x hx y hy same
    have fst : x ^ k = y ^ k := congrArg Prod.fst same
    by_cases nx : x = 0
    · rw [nx,zero_pow kp.ne'] at fst
      exact nx.trans (eq_zero_of_pow_eq_zero fst.symm).symm
    have ny : y ≠ 0 := fun h => pow_ne_zero k nx (fst.trans (by rw [h,zero_pow kp.ne']))
    exact uniqueParameter pos cov all step kp deg f e nx ny hx hy
      (inj ((pair _ hx nx).trans (same.trans (pair _ hy ny).symm)))
  · ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases h : z = 0
      · exact Or.inl (Prod.ext (by simp [h,zero_pow kp.ne']) (by simp [h,zero]))
      exact Or.inr ⟨_,pair _ hz h⟩
    · rintro (rfl | ⟨y,rfl⟩)
      · exact ⟨0,by simp [D,zero_pow kp.ne',pos],by simp [zero_pow kp.ne',zero]⟩
      obtain ⟨z,hz,nz,rfl⟩ := hits pos cov all step kp deg f e y
      exact ⟨z,hz,(pair _ hz nz).symm⟩
end Puiseux


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
