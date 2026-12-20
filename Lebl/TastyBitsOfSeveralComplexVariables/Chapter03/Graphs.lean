import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Flat
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Derivatives

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set Chapter01 Chapter02
open scoped Topology ContDiff ComplexConjugate InnerProductSpace
variable {n : ℕ}

abbrev Base (n : ℕ) := (Space n × Space n) × ℂ

def p113_l21 (Φ : Base n → ℂ) := {q : Base n × ℂ | q.2 = Φ q.1}
abbrev PolarizedGraph := @p113_l21

def p113_l42 (Φ : Base n → ℂ) (p : Base n) :=
  conj (Φ ((bar p.1.1,bar p.1.2),conj p.2))
abbrev ReflectedEquation := @p113_l42

theorem p113_l46 (Φ : Base n → ℂ) (q : Base n)
    (inv : ((bar q.1.2,bar q.1.1),conj (Φ q),conj q.2) ∈
      {p : (Space n × Space n) × ℂ × ℂ | p.2.2 = Φ (p.1,p.2.1)}) :
    p113_l42 Φ ((q.1.2,q.1.1),Φ q) = q.2 := by
  change conj q.2 = Φ ((bar q.1.2,bar q.1.1),conj (Φ q)) at inv
  simp [p113_l42,← inv]
abbrev RecoverNormalCoordinate := @p113_l46

theorem p114_l45 (z ζ w : ℂ) :
    (conj w = -2*I*z*conj z + w ↔ w.im = ‖z‖^2) ∧
    2*I*ζ*z + (-2*I*z*ζ+w) = w ∧
    HasDerivAt (fun u => -2*I*z*u+w) (-2*I*z) ζ := by
  refine ⟨?_,by ring,by simpa using (((hasDerivAt_id' ζ).const_mul (-2*I*z)).add_const w)⟩
  rw [mul_assoc (-2*I),mul_conj,normSq_eq_norm_sq,Complex.ext_iff]
  simp [← Complex.ofReal_pow]
  constructor <;> intro h <;> linarith
abbrev QuadricEquationAndCRCoefficient := p114_l45

-- First vary the real height, then the diagonal. This avoids assuming a
-- connected intersection of a whole graph with an arbitrary open set.
lemma graph_unique {Φ : Base n → ℂ} {F : Base n × ℂ → ℂ}
    (hΦ : AnalyticAt ℂ Φ 0) (p : Φ 0 = 0) (hF : AnalyticAt ℂ F 0)
    {w : Space n × ℝ → ℂ} (c : ∀ᶠ y in 𝓝 0, ContinuousAt w y) (z : w 0 = 0)
    (inj : ∀ᶠ q in 𝓝 (0:Space n × ℝ), w q = w (q.1,0) → q.2 = 0)
    (graph : ∀ᶠ q in 𝓝 (0 : Space n × ℝ),
      conj (w q) = Φ (p106_l42 q.1,w q))
    (vanish : ∀ᶠ q in 𝓝 (0 : Space n × ℝ),
      F ((p106_l42 q.1,w q),conj (w q)) = 0) :
    ∀ᶠ q in 𝓝 (0 : Base n × ℂ), q ∈ p113_l21 Φ → F q = 0 := by
  let G (u : Base n) := F (u,Φ u)
  have h : AnalyticAt ℂ G 0 := by
    have a : AnalyticAt ℂ F ((0:Base n),Φ 0) := by simpa [p]
    exact a.comp (f := fun x => (x,Φ x)) (analyticAt_id.prod hΦ)
  obtain ⟨r,hr,reg⟩ := h.exists_ball_analyticOnNhd
  have t : Tendsto w (𝓝 0) (𝓝 0) := by
    simpa [z] using c.self_of_nhds.tendsto
  have b : ∀ᶠ q in 𝓝 (0:Space n × ℝ),
      w q ∈ ball 0 r ∧ G (p106_l42 q.1,w q) = 0 := by
    filter_upwards [t (ball_mem_nhds 0 hr),graph,vanish] with q hq a e
    change conj (w q) = Φ (p106_l42 q.1,w q) at a
    exact ⟨hq,by unfold G; rw [← a]; exact e⟩
  obtain ⟨s,hs,q⟩ := Metric.mem_nhds_iff.mp (inter_mem b (inter_mem c inj))
  have zero (u : ℂ) (hu : u ∈ ball 0 r) :
      EqOn (fun x => G (x,u)) (fun _ => 0) (ball 0 r) := by
    refine (diagonalForm n).unique ⟨isOpen_ball,isConnected_ball hr⟩
      (fun x hx => by
        have j := reg (x,u) (by simpa [mem_ball,Prod.dist_eq] using And.intro (mem_ball.mp hx) (mem_ball.mp hu))
        exact (j.differentiableAt.comp x (f := fun y => (y,u)) (by fun_prop)).differentiableWithinAt)
      (differentiableOn_const 0) (a := 0) (by simp [hr]) ?_
    have l : Tendsto (diagonalForm n).e (𝓝 0) (𝓝 0) := by
      simpa using (diagonalForm n).e.continuous.tendsto 0
    filter_upwards [ball_mem_nhds 0 hs,l (ball_mem_nhds 0 hr)] with x hx ex
    let R (v : ℂ) := G (p106_l42 x,v)
    have d : AnalyticOnNhd ℂ R (ball 0 r) := by
      intro v hv
      apply (reg (p106_l42 x,v) _).comp (analyticAt_const.prod analyticAt_id)
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (mem_ball.mp ex) (mem_ball.mp hv)
    have a (y : ℝ) (hy : y ∈ ball 0 s) : w (x,y) ∈ ball 0 r ∧ R (w (x,y)) = 0 :=
      (q (show (x,y) ∈ ball 0 s by
        rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hx) (mem_ball.mp hy))).1
    have e : w (x,0) ∈ closure ({v | R v = 0} \ {w (x,0)}) := by
      apply _root_.mem_closure_iff.mpr
      intro W o hw
      have cx := (q (show (x,(0:ℝ)) ∈ ball 0 s by
        rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hx) (mem_ball.mp (mem_ball_self hs)))).2.1
      have l' : ContinuousAt (fun y => w (x,y)) 0 := by
        exact cx.comp (f := fun y => (x,y)) (continuousAt_const.prodMk continuousAt_id)
      obtain ⟨y,ne,hy,yw⟩ := (eventually_mem_nhdsWithin.and
        (((eventually_mem_set.mpr (ball_mem_nhds 0 hs)).and
          (l'.preimage_mem_nhds (o.mem_nhds hw))).filter_mono
            (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))).exists
      exact ⟨_,yw,(a y hy).2,fun h' => ne ((q (show (x,y) ∈ ball 0 s by
        rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hx) (mem_ball.mp hy))).2.2 h')⟩
    exact d.eqOn_zero_of_preconnected_of_mem_closure (convex_ball _ _).isPreconnected
      (a 0 (mem_ball_self hs)).1 e hu
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (0 : Base n) hr)] with q hq mq
  have a : dist q.1.1 0 < r ∧ dist q.1.2 0 < r := by
    change q.1 ∈ ball (0 : Base n) r at hq
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq; exact hq
  rw [show q = (q.1,Φ q.1) from Prod.ext rfl mq]
  exact zero q.1.2 a.2 a.1

theorem exercise_3_2_7 {Φ : Base n → ℂ} {F : Base n × ℂ → ℂ}
    (hΦ : AnalyticAt ℂ Φ 0) (p : Φ 0 = 0) (hF : AnalyticAt ℂ F 0)
    {φ : Space n × ℝ → ℝ} (c : ∀ᶠ y in 𝓝 0, ContinuousAt φ y) (z : φ 0 = 0)
    (graph : ∀ᶠ q in 𝓝 (0 : Space n × ℝ),
      let w : ℂ := q.2 + I * φ q
      conj w = Φ (p106_l42 q.1,w))
    (vanish : ∀ᶠ q in 𝓝 (0 : Space n × ℝ),
      let w : ℂ := q.2 + I * φ q
      F ((p106_l42 q.1,w),conj w) = 0) :
    ∀ᶠ q in 𝓝 (0 : Base n × ℂ), q ∈ p113_l21 Φ → F q = 0 := by
  let w (q : Space n × ℝ) : ℂ := q.2 + I * φ q
  refine graph_unique hΦ p hF (w := w) ?_ (by simp [w,z]) ?_ graph vanish
  · filter_upwards [c] with y hy
    unfold w; fun_prop
  exact Eventually.of_forall fun y h => by simpa [w] using congrArg Complex.re h
abbrev VanishingOnPolarizedGraph := @exercise_3_2_7

theorem exercise_3_2_9_b :
    (¬ ∀ z ζ w : ℂ, ζ*z = w) ∧
    ¬ ∃ r, DefiningFunction ∞ {p : ℂ × ℂ | conj p.2 = p.1 * conj p.1} 0 r := by
  refine ⟨fun h => by simpa using h 0 0 1,?_⟩
  rintro ⟨r,h⟩
  let L := fderiv ℝ r 0
  have a (v : ℂ × ℂ) (hv : L v = 0) : v.2 = 0 := by
    obtain ⟨γ,e,d,m⟩ := curve_in_level h (v := v) hv
    have eq : (fun t => γ t |>.2) =ᶠ[𝓝 0] fun t => conj (γ t).1 * (γ t).1 := by
      filter_upwards [m] with t ht
      simpa using congrArg (conj : ℂ → ℂ) (show conj (γ t).2 = (γ t).1 * conj (γ t).1 from ht)
    have d₁ : HasDerivAt (fun t => (γ t).1) v.1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 d
    have d₂ : HasDerivAt (fun t => (γ t).2) v.2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 d
    have u := conjCLE.hasFDerivAt.comp_hasDerivAt 0 d₁
    simpa [e] using d₂.unique ((u.mul d₁).congr_of_eventuallyEq eq)
  let x : ℂ × ℂ := (0,1)
  let y : ℂ × ℂ := (0,I)
  have b := a (L y • x - L x • y) (by simp [mul_comm])
  have c : L x = 0 := by simpa [x,y] using congrArg Complex.im b
  simpa [x] using a x c
abbrev TwoRealConstraints := exercise_3_2_9_b

theorem p115_l04 {V : Set (ℂ × ℂ)} (o : IsOpen V) {F : ℂ × ℂ → ℂ}
    (d : DifferentiableOn ℂ F V) (m : ∀ z ∈ sphere (0:ℂ) 1, (z,conj z) ∈ V) :
    ∃ W, IsOpen W ∧ sphere (0:ℂ) 1 ⊆ W ∧ DifferentiableOn ℂ (fun z => F (z,z⁻¹)) W ∧
      ∀ z ∈ sphere (0:ℂ) 1, F (z,z⁻¹) = F (z,conj z) := by
  let L (z : ℂ) := (z,z⁻¹)
  have eq (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : z⁻¹ = conj z := by
    have t : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    exact inv_eq_of_mul_eq_one_right (by rw [mul_conj,normSq_eq_norm_sq,t]; simp)
  have a : DifferentiableOn ℂ L {0}ᶜ :=
    differentiableOn_id.prodMk (differentiableOn_id.inv fun _ h => h)
  refine ⟨{0}ᶜ ∩ L ⁻¹' V,?_,fun z hz => ⟨?_,?_⟩,
    d.comp (a.mono inter_subset_left) (fun _ hx => hx.2),fun z hz => by rw [eq z hz]⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨h,k⟩
    have q := isClosed_singleton.isOpen_compl.mem_nhds h
    exact inter_mem q ((a.continuousOn.continuousAt q).preimage_mem_nhds (o.mem_nhds k))
  · rintro rfl; simp [mem_sphere] at hz
  · simpa [L,eq z hz] using m z hz
abbrev CircleSubstitution := @p115_l04

theorem exercise_3_2_5 {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (p : X) (hp : ‖p‖ = 1) :
    ∃ f, SmoothCR (sphere (0:X) 1) f ∧ ∀ q ∈ sphere (0:X) 1, q ≠ p → ‖f q‖ < ‖f p‖ := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  let f (x : X) := exp (inner ℂ p x)
  have s : Hypersurface ∞ (sphere (0:X) 1) := by
    rw [← frontier_ball _ one_ne_zero]
    exact fun x hx => ⟨_,(p055_l11 x hx).1⟩
  have d : Differentiable ℂ f := Complex.differentiable_exp.comp (innerSL ℂ p).differentiable
  have a : ContDiff ℝ ∞ f := (innerSL ℂ p).contDiff.restrict_scalars ℝ |>.cexp
  refine ⟨f,holomorphic_trace s isOpen_univ (subset_univ _) d.differentiableOn a.contDiffOn,?_⟩
  intro q hq ne
  have t : ‖q‖ = 1 := by simpa [mem_sphere] using hq
  have e : (inner ℂ p q).re < 1 := by
    have z := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))
    rw [norm_sub_sq (𝕜 := ℂ),hp,t] at z
    change 0 < (1:ℝ)^2 - 2*(inner ℂ p q).re + 1^2 at z
    linarith
  simp [f,norm_exp,inner_self_eq_norm_sq_to_K,hp,e]
abbrev StrictSpherePeak := @exercise_3_2_5

theorem exercise_3_2_11_a_corrected {U : Set (Space n)} (hu : Chapter00.Domain U)
    (b : Bornology.IsBounded U) {f : Space n → ℂ} (d : DiffContOnCl ℂ f U)
    (r : ∀ x ∈ frontier U, (f x).im = 0) : ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  rcases subsingleton_or_nontrivial (Space n) with h|h
  · exact fun x _ y _ => congrArg f (h.elim x y)
  have a (c : ℂ) (hc : c.re = 0) (x) (hx : x ∈ U) : (c * f x).re ≤ 0 := by
    have e : DiffContOnCl ℂ (fun x => exp (c*f x)) U :=
      ⟨((differentiableOn_const c).mul d.differentiableOn).cexp,
        (continuousOn_const.mul d.continuousOn).cexp⟩
    have h := norm_le_of_forall_mem_frontier_norm_le b e (C := 1)
      (fun y hy => by simp [norm_exp,mul_re,hc,r y hy]) (subset_closure hx)
    simpa [norm_exp] using h
  apply exercise_1_3_1 hu (of_joint hu.1 d.differentiableOn)
  intro x hx
  have lo := a I (by simp) x hx
  have hi := a (-I) (by simp) x hx
  simp [I_mul_re] at lo hi
  exact Complex.ext (by simp) (by simp; linarith)
abbrev RealBoundaryOnBoundedDomain := @exercise_3_2_11_a_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
