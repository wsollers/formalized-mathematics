import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Kinsey.TopologyOfSurfaces.Chapter04.Arcs
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze

/-!
Continuous logarithms on subsets of the plane. Two facts separate points from a
compact set: a logarithm survives a homotopy through nonzero functions, and
different bounded components of the complement give independent functions.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.PlaneLogs
open Set Metric Bornology Complex Topology
noncomputable section

/-- A function of the form `exp ∘ L` with `L` continuous. -/
def Logged {S : Type*} [TopologicalSpace S] (f : S → ℂ) : Prop :=
  ∃ L : C(S,ℂ), ∀ s, exp (L s) = f s

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

lemma Logged.mul {f g : S → ℂ} (hf : Logged f) (hg : Logged g) : Logged fun s => f s * g s := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  exact ⟨L+M,fun s => by rw [ContinuousMap.add_apply,exp_add,hL,hM]⟩

lemma Logged.zpow {f : S → ℂ} (hf : Logged f) (n : ℤ) : Logged fun s => f s ^ n := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨⟨fun s => n * L s,by fun_prop⟩,fun s => by
    change exp (n * L s) = _
    rw [exp_int_mul,hL]⟩

lemma Logged.comp {f : S → ℂ} (hf : Logged f) (g : C(T,S)) : Logged fun t => f (g t) := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨L.comp g,fun t => hL _⟩

lemma Logged.congr {f g : S → ℂ} (hf : Logged f) (h : ∀ s, f s = g s) : Logged g :=
  funext h ▸ hf

lemma logged_const {c : ℂ} (hc : c ≠ 0) : Logged fun _ : S => c :=
  ⟨ContinuousMap.const S (log c),fun _ => exp_log hc⟩

/-- A homotopy through nonzero functions carries a logarithm along. -/
lemma logged_homotopy (H : unitInterval × S → ℂ) (hH : Continuous H) (hn : ∀ p, H p ≠ 0)
    (h : Logged fun s => H (0,s)) : Logged fun s => H (1,s) := by
  obtain ⟨L,hL⟩ := h
  let K : C(unitInterval × S,{z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p,hn p⟩,hH.subtype_mk _⟩
  let M := Complex.isCoveringMap_exp.liftHomotopy K L (fun s => Subtype.ext (hL s).symm)
  have hM := Complex.isCoveringMap_exp.liftHomotopy_lifts K L (fun s => Subtype.ext (hL s).symm)
  refine ⟨M.comp ⟨fun s => (1,s),by fun_prop⟩,fun s => ?_⟩
  exact congrArg Subtype.val (congrFun hM (1,s))

/-- Off a path, the quotient of the distances to its ends has a logarithm. -/
lemma logged_path (γ : C(unitInterval,ℂ)) {K : Set ℂ} (hK : range γ ⊆ K) :
    Logged fun z : ↥(Kᶜ) => (z.val - γ 0) / (z.val - γ 1) := by
  have off (z : ↥(Kᶜ)) (t) : z.val - γ t ≠ 0 := fun h =>
    z.property (hK ⟨t,(sub_eq_zero.mp h).symm⟩)
  have h := logged_homotopy (S := ↥(Kᶜ))
    (fun p => (p.2.val - γ (unitInterval.symm p.1)) / (p.2.val - γ 1)) ?_ ?_ ?_
  · simpa using h
  · exact Continuous.div (by fun_prop) (by fun_prop) fun p => off _ _
  · exact fun p => div_ne_zero (off _ _) (off _ _)
  · exact (logged_const one_ne_zero).congr fun z => by
      simp only [unitInterval.symm_zero]
      exact (div_self (off z 1)).symm

lemma logged_whole {f : ℂ → ℂ} (hf : Continuous f) (hn : ∀ z, f z ≠ 0) : Logged f :=
  Chapter01.lift_log 0 f hf hn

/-- The circle of radius `r` about `p`. -/
def ring (p : ℂ) (r : ℝ) : C(Circle,ℂ) :=
  ⟨fun u => p + r * (u : ℂ),continuous_const.add (continuous_const.mul
    (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)))⟩

lemma circle_power {n : ℤ} (h : Logged fun u : Circle => (u : ℂ) ^ n) : n = 0 := by
  by_contra hn
  obtain ⟨L,hL⟩ := h.zpow n.sign
  refine Chapter01.no_power_log n.natAbs (Int.natAbs_ne_zero.mpr hn) L L.continuous fun u => ?_
  refine (hL u).trans ?_
  change ((u : ℂ) ^ n) ^ n.sign = _
  rw [← zpow_mul,← zpow_natCast,Int.mul_sign_self]

lemma ring_power {p : ℂ} {r : ℝ} (hr : 0 < r) {n : ℤ}
    (h : Logged fun u : Circle => (ring p r u - p) ^ n) : n = 0 := by
  have c : (r : ℂ) ^ (-n) ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')
  refine circle_power ((h.mul (logged_const c)).congr fun u => ?_)
  change (p + r * (u : ℂ) - p) ^ n * (r : ℂ) ^ (-n) = _
  rw [add_sub_cancel_left,mul_zpow,mul_right_comm,zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')),one_mul]

/-- The component of `p` in the complement of a compact set is bounded and misses
`q`: then no nonzero power of `z - p` is cancelled on the set by powers of `z - q`. -/
theorem independent {K : Set ℂ} (hK : IsClosed K) {p q : ℂ} (hp : p ∉ K) (hq : q ∉ K)
    (bounded : IsBounded (connectedComponentIn Kᶜ p))
    (apart : q ∉ connectedComponentIn Kᶜ p) {m n : ℤ}
    (h : Logged fun z : K => (z.val - p) ^ m * (z.val - q) ^ n) : m = 0 := by
  classical
  obtain ⟨g,hg⟩ := h
  obtain ⟨G,hG⟩ := g.exists_restrict_eq hK
  let U := connectedComponentIn Kᶜ p
  have oU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have mp : p ∈ U := mem_connectedComponentIn hp
  have edge : frontier U ⊆ K := by
    intro z hz
    by_contra hk
    have zc : z ∈ closure U := frontier_subset_closure hz
    have zn : z ∉ U := fun h => by
      rw [oU.frontier_eq] at hz
      exact hz.2 h
    have oV : IsOpen (connectedComponentIn Kᶜ z) := hK.isOpen_compl.connectedComponentIn
    obtain ⟨w,hw,hu⟩ := mem_closure_iff.mp zc _ oV (mem_connectedComponentIn hk)
    apply zn
    have e := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hu).symm
    change z ∈ connectedComponentIn Kᶜ p
    rw [← e]
    exact mem_connectedComponentIn hk
  have qc : q ∉ closure U := by
    intro h
    exact hq (edge (by rw [frontier,oU.interior_eq]; exact ⟨h,apart⟩))
  let F : ℂ → ℂ := U.piecewise (fun z => exp (G z) * (z-q) ^ (-n)) (fun z => (z-p) ^ m)
  have cF : Continuous F := by
    rw [← continuousOn_univ]
    apply ContinuousOn.piecewise
    · rintro z ⟨-,hz⟩
      have hk := edge hz
      have hq' : z - q ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ hk)
      have e : G z = g ⟨z,hk⟩ := DFunLike.congr_fun hG ⟨z,hk⟩
      change exp (G z) * (z-q) ^ (-n) = (z-p) ^ m
      rw [e,hg,zpow_neg,mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ hq'),mul_one]
    · refine ((continuous_exp.comp G.continuous).continuousOn).mul ?_
      exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz =>
        .inl (sub_ne_zero.mpr fun h => qc ((show z = q from h) ▸ hz.2))
    · rw [oU.isClosed_compl.closure_eq]
      exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz =>
        .inl (sub_ne_zero.mpr fun h => hz.2 ((show z = p from h) ▸ mp))
  have nF (z : ℂ) : F z ≠ 0 := by
    by_cases hz : z ∈ U
    · rw [show F z = _ from piecewise_eq_of_mem _ _ _ hz]
      exact mul_ne_zero (exp_ne_zero _)
        (zpow_ne_zero _ (sub_ne_zero.mpr fun h => apart (h ▸ hz)))
    · rw [show F z = _ from piecewise_eq_of_notMem _ _ _ hz]
      exact zpow_ne_zero _ (sub_ne_zero.mpr fun h => hz (h ▸ mp))
  obtain ⟨r,hr,sub⟩ := bounded.subset_ball_lt 0 p
  refine ring_power (p := p) hr (((logged_whole cF nF).comp (ring p r)).congr fun u => ?_)
  apply piecewise_eq_of_notMem
  intro h
  have := mem_ball.mp (sub h)
  rw [dist_eq_norm] at this
  change ‖p + r * (u : ℂ) - p‖ < r at this
  rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hr.le,u.norm_coe,mul_one] at this
  exact lt_irrefl _ this

/-- Every nonzero function on the circle is a power times an exponential. -/
theorem circle_normal {f : Circle → ℂ} (hf : Continuous f) (hn : ∀ u, f u ≠ 0) :
    ∃ n : ℤ, Logged fun u => f u * (u : ℂ) ^ n := by
  obtain ⟨L,hL⟩ := Chapter01.lift_log (X := ℝ) 0 (fun t => f (Chapter03.p057_l14 t))
    (hf.comp Chapter04.Words.wrap_cont) fun _ => hn _
  have one : Chapter03.p057_l14 1 = Chapter03.p057_l14 0 := by simp [Chapter03.p057_l14]
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp ((hL 1).trans ((congrArg f one).trans (hL 0).symm))
  let G (t : ℝ) := L t - k * (t * (2 * Real.pi * I))
  obtain ⟨γ,hγ⟩ := Chapter04.Words.weave zero_lt_one G (by unfold G; fun_prop)
    (by simp [G,hk])
  refine ⟨-k,γ,fun u => ?_⟩
  obtain ⟨t,rfl⟩ := Chapter03.loop_surj u
  have e := hγ t.val t.property.1 (by simpa using t.property.2)
  simp only [Nat.cast_one,div_one] at e
  change exp (γ (Chapter03.p057_l14 t.val)) = f (Chapter03.p057_l14 t.val) * _
  change _ = f (Chapter03.p057_l14 t.val) * ((Chapter03.p057_l14 t.val : Circle) : ℂ) ^ (-k)
  rw [e]
  change exp (L t - k * (t * (2 * Real.pi * I))) = _
  rw [exp_sub,hL,exp_int_mul,zpow_neg,div_eq_mul_inv]
  congr 3
  simp only [Chapter03.p057_l14,Circle.coe_exp]
  congr 1
  push_cast
  ring

end
end Kinsey.TopologyOfSurfaces.Chapter10.PlaneLogs
