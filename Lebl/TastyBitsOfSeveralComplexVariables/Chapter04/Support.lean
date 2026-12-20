import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.System
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Function Filter Set Metric Complex
open scoped Topology ContDiff
variable {n : ℕ} {U K : Set (Space n)} {f ψ : Space n → ℂ} {g : FormOne n}

lemma unbounded_space (i : Fin n) : ¬ Bornology.IsBounded (univ : Set (Space n)) := by
  intro b
  obtain ⟨r,p,h⟩ := b.exists_pos_norm_lt
  simpa [axis_norm,abs_of_pos p] using h (axis i r) (mem_univ _)

lemma exterior_zero (o : IsOpen U) (c : IsPreconnected U) (b : ¬ Bornology.IsBounded U)
    (h : DifferentiableOn ℂ f U) (s : HasCompactSupport f) : EqOn f 0 U := by
  obtain ⟨x,hx,a⟩ := not_subset.mp (show ¬ U ⊆ tsupport f from
    fun t => b ((show IsCompact (tsupport f) from s).isBounded.subset t))
  exact p025_l23 ⟨o,⟨⟨x,hx⟩,c⟩⟩ (of_joint o h) (of_joint o (differentiableOn_const _))
    hx (notMem_tsupport_iff_eventuallyEq.mp a)

theorem p133_l06 (i : Fin n) (h : Solves univ g f) (a : Solves univ g ψ)
    (k : HasCompactSupport f) (t : HasCompactSupport ψ) : f = ψ := by
  have d := contDiffOn_univ.mp h.1
  have e := contDiffOn_univ.mp a.1
  have diff : DifferentiableOn ℂ (f - ψ) univ := by
    apply (p132_l43 isOpen_univ ((h.1.sub a.1).of_le (by simp))).mpr
    intro x hx j
    exact (bar_sub (d.differentiable (by simp) _) (e.differentiable (by simp) _) j).trans
      (sub_eq_zero.mpr ((h.2 j hx).trans (a.2 j hx).symm))
  exact sub_eq_zero.mp (funext fun x => exterior_zero isOpen_univ isPreconnected_univ
    (unbounded_space i) diff (k.sub t) (mem_univ x))
abbrev CompactSolutionUnique := @p133_l06

lemma data_bound (k : ∀ i, HasCompactSupport (g i)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → ∀ i, g i x = 0 := by
  have c : IsCompact (⋃ i, tsupport (g i)) := isCompact_iUnion k
  obtain ⟨R,p,h⟩ := c.isBounded.exists_pos_norm_lt
  refine ⟨R,p,fun x hx i => ?_⟩
  by_contra a
  exact (h _ (mem_iUnion.mpr ⟨i,subset_closure (show x ∈ support (g i) from a)⟩)).not_ge hx

theorem p134_l05 {i j : Fin n} (ne : j ≠ i) {R : ℝ}
    (b : ∀ x, R ≤ ‖x‖ → f x = 0) {x : Space n} (hx : R < ‖x j‖) :
    potential (axis i) f x = 0 := by
  have e (w : ℂ) : f (x + axis i w) = 0 := by
    apply b
    apply le_trans _ (norm_le_pi_norm _ j)
    simpa [axis_eq, Pi.single_apply, ne] using hx.le
  simp [potential,transform,e]
abbrev TransverseVanishing := @p134_l05

theorem p134_l19 {i j : Fin n} (ne : j ≠ i)
    (h : ∀ i, ContDiff ℝ ∞ (g i)) (k : ∀ i, HasCompactSupport (g i))
    (a : Compatible univ g) : HasCompactSupport (potential (axis i) (g i)) := by
  obtain ⟨R,p,b⟩ := data_bound k
  let V := {x : Space n | R < ‖x‖}
  have o : IsOpen V := isOpen_lt continuous_const continuous_norm
  have d := p132_l53 (p133_l10 i h k a) o (subset_univ V) (fun k x hx => b x
    (show R < ‖x‖ from hx).le k)
  apply compact_by_bound (R := R+1)
  intro x hx
  have t : R < ‖x‖ := by linarith
  let C := connectedComponentIn V x
  have oC : IsOpen C := o.connectedComponentIn
  have s : C ⊆ V := connectedComponentIn_subset _ _
  have cx : x ∈ C := mem_connectedComponentIn t
  let y := axis j ‖x‖
  have yj : R < ‖y j‖ := by simpa [y,axis_eq] using t
  have rank : 1 < Module.rank ℝ (Space n) := by
    rw [← Module.finrank_eq_rank]
    have r : 1 < Module.finrank ℝ (Space n) := by
      have := i.isLt
      simp [Space,p013_l04,Module.finrank_pi_fintype,Complex.finrank_real_complex]
      omega
    exact_mod_cast r
  have cy : y ∈ C := by
    apply (isPreconnected_sphere rank 0 ‖x‖).subset_connectedComponentIn
      (show x ∈ sphere (0 : Space n) ‖x‖ by simp [mem_sphere])
    · intro z hz
      change R < ‖z‖
      simpa [show ‖z‖ = ‖x‖ by simpa using mem_sphere.mp hz] using t
    · simp [y,axis_norm,mem_sphere]
  apply p025_l23 ⟨oC,⟨⟨x,cx⟩,isPreconnected_connectedComponentIn⟩⟩
    (of_joint oC (d.mono s)) (of_joint oC (differentiableOn_const (c := (0:ℂ)))) cy _ cx
  filter_upwards [((continuous_apply j).norm.continuousAt (x := y)).preimage_mem_nhds
    (lt_mem_nhds yj)] with z hz
  exact p134_l05 ne (fun z hz => b z hz i) hz
abbrev ExteriorSpherePropagation := @p134_l19

theorem theorem_4_2_1 (hn : 2 ≤ n) (h : ∀ i, ContDiff ℝ ∞ (g i))
    (k : ∀ i, HasCompactSupport (g i)) (a : Compatible univ g) :
    ∃! ψ, Solves univ g ψ ∧ HasCompactSupport ψ := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have c := p134_l19 (show j ≠ i by simp [i,j]) h k a
  have d := p133_l10 i h k a
  exact ⟨_,⟨d,c⟩,fun _ e => p133_l06 i e.1 d e.2 c⟩
abbrev CompactSupportSolvability := @theorem_4_2_1

def dataSupport (g : FormOne n) := ⋃ i, tsupport (g i)

lemma bar_support (h : Solves univ g ψ) : dataSupport g ⊆ tsupport ψ := by
  apply iUnion_subset
  intro i
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra a
  have e := bar_local (notMem_tsupport_iff_eventuallyEq.mp a) i
  exact hx (by rw [← h.2 i (mem_univ x),e]; simp [B,p132_l37,barred])

theorem exercise_4_2_3_a (h : Solves univ g ψ) (k : HasCompactSupport ψ)
    (o : IsOpen U) (c : IsPreconnected U) (b : ¬ Bornology.IsBounded U)
    (s : U ⊆ (dataSupport g)ᶜ) : tsupport ψ ⊆ Uᶜ := by
  have e : ∀ i, EqOn (g i) 0 U := by
    intro i x hx
    by_contra a
    exact s hx (mem_iUnion.mpr ⟨i,subset_closure a⟩)
  have z := exterior_zero o c b (p132_l53 h o (subset_univ _) e) k
  exact closure_minimal (fun x hx hu => hx (z hu)) o.isClosed_compl
abbrev SupportAvoidsUnboundedComponent := @exercise_4_2_3_a

lemma unbounded_compl (i : Fin n) (k : IsCompact K) : ¬ Bornology.IsBounded Kᶜ := by
  intro b
  exact unbounded_space i ((k.isBounded.union b).subset (by simp))

theorem exercise_4_2_3_a_eq (i : Fin n) (h : Solves univ g ψ) (k : HasCompactSupport ψ)
    (c : IsPreconnected (dataSupport g)ᶜ) : tsupport ψ = dataSupport g := by
  have l := (show IsCompact (tsupport ψ) from k).of_isClosed_subset
    (show IsClosed (dataSupport g) from isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
    (bar_support h)
  exact Subset.antisymm (by simpa using exercise_4_2_3_a h k l.isClosed.isOpen_compl c (unbounded_compl i l) Subset.rfl) (bar_support h)
abbrev SupportEqualityForConnectedExterior := @exercise_4_2_3_a_eq

set_option maxHeartbeats 600000 in
theorem exercise_4_2_3_b (n : ℕ) :
    ∃ (g : FormOne n) (ψ : Space n → ℂ), Solves univ g ψ ∧ HasCompactSupport ψ ∧
      dataSupport g ⊂ tsupport ψ := by
  let b : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩
  let f (x : Space n) := (b x : ℂ)
  have h : Solves univ (fun i => B i f) f :=
    ⟨(ofRealCLM.contDiff.comp b.contDiff).contDiffOn,fun _ _ _ => rfl⟩
  refine ⟨_,_,h,b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp),bar_support h,fun a => ?_⟩
  have m : (0:Space n) ∈ tsupport f := subset_closure (show f 0 ≠ 0 by
    simp [f,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)])
  obtain ⟨i,hi⟩ := mem_iUnion.mp (a m)
  have e : B i f =ᶠ[𝓝 0] 0 := by
    have q : f =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [closedBall_mem_nhds _ b.rIn_pos] with x hx
      simp [f,b.one_of_mem_closedBall hx]
    filter_upwards [q.eventuallyEq_nhds] with x hx
    rw [bar_local hx]
    simp [B,p132_l37,barred]
  exact notMem_tsupport_iff_eventuallyEq.mpr e hi
abbrev PlateauEnlargesSupport := exercise_4_2_3_b

theorem exercise_4_2_4 :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∃ u, ContDiff ℝ ∞ u ∧ Chapter00.Dbar u = g) ∧
      ∀ u, Differentiable ℝ u → Chapter00.Dbar u = g → ¬ HasCompactSupport u := by
  let b : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := trimmedPole b
  have h := trimmed_smooth b
  have d := (contDiff_infty_iff_fderiv.mp h).2
  have sm : ContDiff ℝ ∞ (Chapter00.Dbar f) :=
    ((d.clm_apply contDiff_const).add
      (contDiff_const.mul (d.clm_apply contDiff_const))).div_const _
  refine ⟨_,sm,compact_by_bound (R := 3) (fun x hx =>
    trimmed_bar b (lt_of_lt_of_le (by norm_num [b]) hx)),⟨f,h,rfl⟩,?_⟩
  intro u du e k
  obtain ⟨R,p,a⟩ := cutoff_bound k
  have hol : Differentiable ℂ (fun z => f z - u z) := by
    intro z
    have df := h.differentiable (by simp) z
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨df.sub (du z),?_⟩
    have q := congrFun e z
    unfold Chapter00.Dbar Chapter00.p007_l61 at q
    have df' : DifferentiableAt ℝ f z := df
    rw [fderiv_fun_sub df' (du z)]
    simp only [ContinuousLinearMap.sub_apply,smul_eq_mul]
    linear_combination 2 * I * q + (fderiv ℝ f z I - fderiv ℝ u z I) * I_sq
  let v (z : ℂ) := z * (f z - u z)
  have dv : Differentiable ℂ v := differentiable_id.mul hol
  let z : ℂ := ↑(R+3)
  have hz : R+2 < ‖z‖ := by simp [z,-ofReal_add,abs_of_pos (show 0 < R+3 by positivity)] <;> linarith
  have eq : v =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)] with y hy
    have t : R+2 < ‖y‖ := hy
    have q := (trimmed_tail b (show b.rOut < ‖y‖ by change 2 < ‖y‖; linarith)).eq_of_nhds
    simp [v,f,q,a y (by linarith),norm_pos_iff.mp (by linarith : 0 < ‖y‖)]
  have bad := (dv.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ z) eq (mem_univ (0:ℂ))
  simp [v] at bad
abbrev CompactDataWithoutCompactPrimitive := exercise_4_2_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
