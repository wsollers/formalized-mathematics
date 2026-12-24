import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.LewyExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.RegularizedSolutions

/-!
# The Hartogs–Bochner theorem (p. 128, lines 3–8 and footnote)

We supply the argument for C¹ traces first. Let G be an ambient
representative and W the continuous limit of the compactly supported
solutions. Then G − W is holomorphic inside and W is holomorphic
outside. Smoothness and connectedness of the boundary give connectedness
of the exterior, so W vanishes there and hence also on the boundary.

This proof uses neither convexity nor a sign condition on the Levi form.
The printed proof of Corollary 3.4.2 uses a different argument.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner
open Chapter01 Chapter02 Chapter04 Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff Real Manifold Convolution
variable {n : ℕ} {U M : Set (Space n)} {p : Space n} {f F G : Space n → ℂ}
  {r : Space n → ℝ}

open Function Topology

def approx (F : Space n → ℂ) (m : ℕ) := F ⋆[ContinuousLinearMap.mul ℝ ℂ,volume] kernel n m

lemma shrinks (n : ℕ) : Tendsto (fun i => (mollifier n i).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma approxLimit (a : ContDiff ℝ 1 F) {φ : ℕ → ℕ} (s : StrictMono φ) :
    TendstoLocallyUniformly (approx F ∘ φ) F atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have conv : Tendsto (fun y : ℕ × Space n =>
      ((mollifier n (φ y.1)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F) y.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (F x)) :=
    ContDiffBump.convolution_tendsto_right (μ := volume) (k := Prod.snd) (l := atTop (α := ℕ) ×ˢ 𝓝 x) (φ := fun y => mollifier n (φ y.1))
      (g := fun _ => F) (((shrinks n).comp s.tendsto_atTop).comp tendsto_fst)
      (Eventually.of_forall fun _ => a.continuous.aestronglyMeasurable)
      (show Tendsto (fun z : (ℕ × Space n) × Space n => F z.2) _ _ from
        ((a.continuous.tendsto x).comp tendsto_snd)) tendsto_snd
  have eq (y : ℕ × Space n) : (approx F ∘ φ) y.1 y.2 =
      ((mollifier n (φ y.1)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F) y.2 := by
    rw [comp_apply,approx,convolution_eq_swap,convolution_def]
    apply integral_congr_ae
    filter_upwards with z
    change F (y.2 - z) * ((mollifier n (φ y.1)).normed volume z : ℂ) =
      (mollifier n (φ y.1)).normed volume z • F (y.2 - z)
    rw [Complex.real_smul,mul_comm]
  simp_rw [eq]
  exact (((a.continuous.tendsto x).comp tendsto_snd).prodMk_nhds conv).mono_right
    (nhds_le_uniformity _)

lemma approxSmooth (a : ContDiff ℝ 1 F) (m : ℕ) : ContDiff ℝ ∞ (approx F m) :=
  (kernelCompact n m).contDiff_convolution_right _ a.continuous.locallyIntegrable (kernelSmooth n m)

lemma barApprox (a : ContDiff ℝ 1 F) (m : ℕ) (i : Fin n) (x : Space n) :
    B i (approx F m) x = ∫ y, B i F y * kernel n m (x-y) := by
  rw [approx,smoothBarred (kernelSmooth n m) (kernelCompact n m) a.continuous.locallyIntegrable]
  have h : ContDiff ℝ 1 (fun y => kernel n m (x-y)) :=
    ((kernelSmooth n m).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have k : HasCompactSupport (fun y => kernel n m (x-y)) :=
    (kernelCompact n m).comp_homeomorph (Homeomorph.subLeft x)
  rw [barredParts a h k,neg_neg]

-- Work on a smaller ball in V so the shrinking kernels eventually
-- see only V. There the derivatives of the two convolutions agree.
-- Ignore a finite initial segment when applying the holomorphic
-- limit theorem of §1.2.
lemma localHolomorphic {W : Space n → ℂ} {P : ℕ → Space n → ℂ}
    {φ : ℕ → ℕ} (s : StrictMono φ) (t : TendstoLocallyUniformly (P ∘ φ) W atTop)
    (sol : ∀ m, Solves univ (smoothData U F (kernel n m)) (P m))
    (a : ContDiff ℝ 1 G) {V : Set (Space n)} (o : IsOpen V)
    (eq : ∀ i, EqOn (B i G) (barredData U F i) V) : DifferentiableOn ℂ (G-W) V := by
  classical
  intro x hx
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  let A := ball x (r/2)
  let H := (approx G ∘ φ) - (P ∘ φ)
  have op : IsOpen A := isOpen_ball
  have hd : ∀ᶠ m in atTop, DifferentiableOn ℂ (H m) A := by
    filter_upwards [((shrinks n).comp s.tendsto_atTop).eventually (gt_mem_nhds (half_pos pos))]
      with m small
    have p : ContDiff ℝ ∞ (P (φ m)) := contDiffOn_univ.mp (sol (φ m)).1
    have g := approxSmooth a (φ m)
    refine (p132_l43 op ((g.sub p).of_le (by simp)).contDiffOn).mpr ?_
    intro z hz i
    rw [bar_sub (g.differentiable (by simp) _) (p.differentiable (by simp) _),
      (sol (φ m)).2 i (mem_univ _),sub_eq_zero,barApprox a,smoothData,convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    change B i G y * kernel n (φ m) (z-y) = barredData U F i y * kernel n (φ m) (z-y)
    by_cases ne : kernel n (φ m) (z-y) = 0
    · simp [ne]
    have mem : y ∈ V := by
      apply sub
      rw [mem_ball,dist_comm]
      have e : dist z y < r/2 := by rw [dist_eq_norm_sub];exact (kernelSmall _ ne).trans small
      exact (dist_triangle _ z _).trans_lt ((add_lt_add ((dist_comm x z).trans_lt (mem_ball.mp hz)) e).trans_eq (add_halves r))
    rw [eq i mem]
  let J := fun m => if DifferentiableOn ℂ (H m) A then H m else 0
  have tt : TendstoLocallyUniformly J (G - W) atTop :=
    ((approxLimit a s).sub t).congr_inseparable (hd.mono fun m hm y =>
      Inseparable.of_eq (by rw [show J m = H m from if_pos hm]))
  have hol := holo_limit op tt.tendstoLocallyUniformlyOn (fun m => of_joint op (by
    unfold J
    split
    · assumption
    exact differentiableOn_const _))
  exact ((joint op hol).differentiableAt
    (op.mem_nhds (mem_ball_self (half_pos pos)))).differentiableWithinAt

variable (d : BoundaryData U r)
include d
lemma exteriorAdherent : frontier U ⊆ closure (closure U)ᶜ := by
  intro x hx
  obtain ⟨v,h⟩ := (p054_l42 (regular d hx)).1
  have c : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have e : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using e.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  exact mem_closure_of_tendsto c (h.mono fun t ht => ((d.sign _).2.1.mpr ht.2))

-- In a separation of the exterior, the closure of each nonempty
-- part must meet the boundary. The two closed traces cover the
-- connected boundary, so they meet at some x. But the exterior side
-- of a sufficiently small ball about x is connected.
lemma outsideConnected (o : IsOpen U) (c : IsConnected (frontier U)) :
    IsPreconnected (closure U)ᶜ := by
  let E := (closure U)ᶜ
  have op : IsOpen E := isClosed_closure.isOpen_compl
  intro A D a b cover meetA meetD
  by_contra dis
  have hits (A D : Set (Space n)) (a : IsOpen A) (b : IsOpen D) (cover : E ⊆ A ∪ D)
      (meet : (E ∩ A).Nonempty) (dis : ¬(E ∩ (A ∩ D)).Nonempty) :
      (frontier U ∩ closure (E ∩ A)).Nonempty := by
    by_contra fail
    have sub : closure (E ∩ A) ⊆ E ∩ A := by
      intro x hx
      have outside : x ∈ E := by
        intro inU
        apply fail
        refine ⟨x,?_,hx⟩
        rw [frontier,o.interior_eq]
        refine ⟨inU,fun u => ?_⟩
        obtain ⟨z,hz,k⟩ := mem_closure_iff.mp hx U o u
        exact k.1 (subset_closure hz)
      refine ⟨outside,(cover outside).resolve_right fun h => ?_⟩
      obtain ⟨z,hz,k⟩ := mem_closure_iff.mp hx D b h
      exact dis ⟨z,k.1,k.2,hz⟩
    have cl : IsClopen (E ∩ A) := ⟨isClosed_of_closure_subset sub,op.inter a⟩
    obtain ⟨x,hx⟩ := c.nonempty
    have mem : x ∈ E ∩ A := cl.eq_univ meet ▸ mem_univ x
    exact mem.1 (frontier_subset_closure hx)
  have cov : frontier U ⊆ closure (E ∩ A) ∪ closure (E ∩ D) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    exact exteriorAdherent d
  obtain ⟨x,hx,l,h⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _ isClosed_closure
    isClosed_closure cov (hits A D a b cover meetA dis)
      (hits D A b a (by rw [union_comm];exact cover) meetD (by rw [inter_comm D];exact dis))
  have level : DefiningFunction ∞ (frontier U) x (fun y => - r y) := by
    obtain ⟨m,V,mem,ov,dr,reg⟩ := regular d hx
    refine ⟨m,V,mem,ov,dr.neg,fun y hy => ?_⟩
    simpa [fderiv_neg] using reg y hy
  obtain ⟨s,pos,localC⟩ := negativeSideConnected level
  have eq : {y ∈ ball x s | -r y < 0} = ball x s ∩ E := by
    ext y
    simp [E,(d.sign y).2.1]
  have con := localC s pos (Subset.refl _)
  rw [eq] at con
  obtain ⟨y,my,ey,ay⟩ := mem_closure_iff.mp l (ball x s) isOpen_ball (mem_ball_self pos)
  obtain ⟨z,mz,ez,dz⟩ := mem_closure_iff.mp h (ball x s) isOpen_ball (mem_ball_self pos)
  obtain ⟨w,hw,aw⟩ := con.isPreconnected A D a b (fun u hu => cover hu.2)
    ⟨y,⟨my,ey⟩,ay⟩ ⟨z,⟨mz,ez⟩,dz⟩
  exact dis ⟨w,hw.2,aw⟩
omit d

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open HartogsBochner Chapter01 Chapter02 Chapter04 Set

variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}

/-- The C¹ Hartogs–Bochner theorem in the footnote to p. 128. -/
theorem p128_l03 (hn : 2 ≤ n) (domain : Chapter00.p006_l08 U)
    (bounded : Bornology.IsBounded U) (smooth : Chapter02.p054_l25 U)
    (conn : IsConnected (frontier U)) (cr : OnceDifferentiableCR (frontier U) f) :
    ∃ F, ContinuousOn F (closure U) ∧ DifferentiableOn ℂ F U ∧ EqOn F f (frontier U) := by
  obtain ⟨r,smoothDefiner,sign,regularLevel⟩ := p055_l08 smooth
  have d : BoundaryData U r := ⟨bounded.isCompact_closure,smoothDefiner,sign,regularLevel⟩
  obtain ⟨G,regularTrace,traceValues⟩ := ambientTrace isClosed_frontier cr
  obtain ⟨φ,P,W,subsequence,continuousLimit,convergence,solutions,support⟩ :=
    extractSolution d hn cr regularTrace traceValues
  have ext : DifferentiableOn ℂ W (closure U)ᶜ := by
    have g := localHolomorphic subsequence convergence solutions (G := 0) contDiff_const isClosed_closure.isOpen_compl
      (fun i x hx => by
        have ne : x ∉ U := fun a => hx (subset_closure a)
        simp [B,p132_l37,barred,barredData,ne])
    simpa using g.neg
  let i : Fin n := ⟨0,by omega⟩
  have z := exterior_zero isClosed_closure.isOpen_compl (outsideConnected d domain.1 conn)
    (unbounded_compl i d.compact) ext support
  have vanish : EqOn W 0 (frontier U) :=
    fun _ hx => (closure_minimal (show (closure U)ᶜ ⊆ {x | W x = 0} from fun _ hx => z hx)
      (isClosed_eq continuousLimit continuous_const)) (exteriorAdherent d hx)
  refine ⟨G-W,(regularTrace.continuous.sub continuousLimit).continuousOn,
    localHolomorphic subsequence convergence solutions regularTrace domain.1 ?_,?_⟩
  · intro i x hx
    simp [barredData,hx]
  intro x hx
  simp [vanish hx,traceValues hx]
abbrev HartogsBochnerExtension := @p128_l03

/-- The smooth trace assertion in the text follows by forgetting the
higher derivatives of the local representatives. -/
theorem smoothTraceExtension (hn : 2 ≤ n) (domain : Chapter00.p006_l08 U)
    (bounded : Bornology.IsBounded U) (smooth : Chapter02.p054_l25 U)
    (conn : IsConnected (frontier U)) (cr : SmoothCR (frontier U) f) :
    ∃ F, ContinuousOn F (closure U) ∧ DifferentiableOn ℂ F U ∧ EqOn F f (frontier U) := by
  refine p128_l03 hn domain bounded smooth conn ⟨cr.1,fun x hx => ?_⟩
  obtain ⟨G,⟨⟨V,mem,op,d⟩,e⟩,q⟩ := cr.2 x hx
  exact ⟨G,⟨⟨V,mem,op,d.of_le (by simp)⟩,e⟩,q⟩

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
