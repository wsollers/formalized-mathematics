import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.UniformEquations

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Metric Filter Chapter01 Polynomial
open scoped Topology
variable {n k : ℕ}

-- An exponent equal to the prepared degree suffices even on fibers where
-- many roots coincide. No choice of reduced factors or sheets is needed.
private lemma power_remainder_zero {P R : ℂ[X]} {f q : ℂ → ℂ} {r : ℝ}
    (h : P.Monic) (deg : P.natDegree = k) (low : R.degree < k)
    (inside : ∀ w ∈ P.roots, w ∈ ball (0:ℂ) r)
    (df : DifferentiableOn ℂ f (ball 0 r)) (dq : DifferentiableOn ℂ q (ball 0 r))
    (van : ∀ w ∈ P.roots, f w = 0)
    (e : ∀ w ∈ ball (0:ℂ) r, f w ^ k = q w * P.eval w + R.eval w) : R = 0 := by
  classical
  by_contra ne
  have l : P.roots ≤ R.roots := by
    apply roots_le h.ne_zero ne
    intro w m
    have a := isOpen_ball.mem_nhds (inside w m)
    have t : (fun z => R.eval z) =ᶠ[𝓝 w] f ^ k - q * (fun z => P.eval z) := by
      filter_upwards [a] with z b
      simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,e z b,add_sub_cancel_left]
    rw [analyticOrderAt_congr t]
    refine le_trans (le_min ?_ ?_) le_analyticOrderAt_sub
    · have b : P.rootMultiplicity w ≤ k := by
        rw [← count_roots,← deg,(IsAlgClosed.splits P).natDegree_eq_card_roots]
        exact Multiset.count_le_card _ _
      have v : 1 ≤ analyticOrderAt f w := Order.one_le_iff_ne_zero.mpr
        ((df.analyticAt a).analyticOrderAt_ne_zero.mpr (van w m))
      rw [p171_l30 P h.ne_zero,analyticOrderAt_pow (df.analyticAt a),nsmul_eq_mul]
      exact (Nat.cast_le.mpr b).trans (le_mul_of_one_le_right zero_le v)
    · rw [analyticOrderAt_mul (dq.analyticAt a) (P.differentiable.analyticAt w)]
      exact le_add_self
  have ge : P.degree ≤ R.degree := by
    rw [(IsAlgClosed.splits P).degree_eq_card_roots h.ne_zero,
      (IsAlgClosed.splits R).degree_eq_card_roots ne]
    exact_mod_cast Multiset.card_le_card l
  rw [(degree_eq_iff_natDegree_eq h.ne_zero).mpr deg] at ge
  exact low.not_ge ge

private lemma vertical_power {F G : Space n × ℂ → ℂ}
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ F x)
    (a : analyticOrderAt (fun w => F (0,w)) 0 = k)
    (g : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ G x)
    (v : ∀ᶠ x in 𝓝 0, F x = 0 → G x = 0) :
    ∃ H, (∀ᶠ x in 𝓝 0, DifferentiableAt ℂ H x) ∧ ∀ᶠ x in 𝓝 0, G x ^ k = F x * H x := by
  obtain ⟨s,r,P,u,sp,rp,h,_,du,e⟩ := theorem_6_2_3 d a
  obtain ⟨W,q,R,o,m,_,dq,low,_,t⟩ := theorem_6_2_5 h
    (f := fun y => G y ^ k) (g.mono fun _ b => b.pow k)
  let B := ball (0:Space n) s ×ˢ ball (0:ℂ) r
  have op : IsOpen B := isOpen_ball.prod isOpen_ball
  have b := op.eventually_mem (show (0:Space n × ℂ) ∈ B from ⟨mem_ball_self sp,mem_ball_self rp⟩)
  obtain ⟨ρ,y,j⟩ := Metric.mem_nhds_iff.mp (b.and ((o.1.eventually_mem m).and (g.and v)))
  have small (x : Space n) (l : x ∈ ball 0 ρ) (w : ℂ) (i : w ∈ ball 0 ρ) :=
    j (show (x,w) ∈ ball (0:Space n × ℂ) ρ by rw [mem_ball,Prod.dist_eq]; exact max_lt l i)
  refine ⟨fun x => q x / u x,?_,?_⟩
  · filter_upwards [b,o.1.mem_nhds m] with x i l
    simp only [div_eq_mul_inv]
    exact (dq.differentiableAt (o.1.mem_nhds l)).mul
      ((du.differentiableAt (op.mem_nhds i)).inv (e _ i).1)
  have zr : ∀ᶠ x in 𝓝 (0:Space n), R x = 0 := by
    filter_upwards [ball_mem_nhds (0:Space n) y,ball_mem_nhds (0:Space n) sp,
      p170_l18 h y] with x l i roots
    obtain ⟨mon,deg⟩ := h.2.2.1 x i
    have D : Differentiable ℂ (fun w : ℂ => (x,w)) := by fun_prop
    refine power_remainder_zero (f := fun w => G (x,w)) (q := fun w => q (x,w))
      mon deg (low x i) roots (fun w m => ((small x l w m).2.2.1.comp _ (D w)).differentiableWithinAt)
      (dq.comp D.differentiableOn (fun _ a => (small x l _ a).2.1)) ?_
      (fun _ a => t _ (small x l _ a).2.1)
    intro w m
    have c := small x l w (roots _ m)
    exact c.2.2.2 ((e _ c.1).2.trans (by
      rw [show (P x).eval w = 0 from isRoot_of_mem_roots m,mul_zero]))
  filter_upwards [b,o.1.mem_nhds m,continuous_fst.continuousAt.eventually zr] with x i l a
  rw [show G x ^ k = _ from t x l,a,eval_zero,add_zero,(e x i).2]
  field_simp [(e x i).1]
  <;> ring

private lemma power_germ {p : Space n} {f g : Space n → ℂ}
    (df : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x)
    (dg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x)
    (v : ∀ᶠ x in 𝓝 p, f x = 0 → g x = 0) :
    ∃ k : ℕ, ∃ h, (∀ᶠ x in 𝓝 p, DifferentiableAt ℂ h x) ∧
      ∀ᶠ x in 𝓝 p, g x ^ k = f x * h x := by
  by_cases z : f p = 0
  case neg =>
    have l := df.self_of_nhds.continuousAt.eventually_ne z
    exact ⟨1,fun x => g x / f x,((dg.and df).and l).mono fun _ i => by
      simp only [div_eq_mul_inv]; exact i.1.1.mul (i.1.2.inv i.2),
      l.mono fun _ i => by rw [pow_one,mul_div_cancel₀ _ i]⟩
  by_cases u : f =ᶠ[𝓝 p] 0
  · exact ⟨1,fun _ => 0,Eventually.of_forall fun _ => differentiableAt_const _,
      (v.and u).mono fun _ i => by rw [pow_one,mul_zero]; exact i.1 i.2⟩
  cases n with
  | zero => exact False.elim (u (Eventually.of_forall fun x =>
      (congrArg f (Subsingleton.elim x p)).trans z))
  | succ n =>
    let L : (Space n × ℂ) ≃L[ℂ] Space (n+1) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv
    let T (x : Space n × ℂ) := p + L x
    have dt : Differentiable ℂ T := by unfold T; fun_prop
    have lt : Tendsto T (𝓝 0) (𝓝 p) := by simpa [T] using dt.continuous.tendsto 0
    have ne : ¬ f ∘ T =ᶠ[𝓝 0] 0 := by
      intro b
      apply u
      have l : Tendsto (fun x => L.symm (x-p)) (𝓝 p) (𝓝 0) := by
        simpa using (show Continuous (fun x => L.symm (x-p)) by fun_prop).tendsto p
      filter_upwards [l.eventually b] with x i
      simpa [T,add_comm p] using i
    obtain ⟨a,_,_,k,_,ord⟩ := exercise_6_2_5 (f := f ∘ T)
      ((lt.eventually df).mono fun _ i => i.comp _ (dt _)) (by simp [T,z]) ne one_pos
    let A := T ∘ (tilt a)
    let B (x : Space (n+1)) := (tilt a).symm (L.symm (x-p))
    have da : Differentiable ℂ A := dt.comp (tilt a).differentiable
    have db : Differentiable ℂ B := by unfold B; fun_prop
    have la : Tendsto A (𝓝 0) (𝓝 p) := by simpa [A,T] using da.continuous.tendsto 0
    have lb : Tendsto B (𝓝 p) (𝓝 0) := by simpa [B] using db.continuous.tendsto p
    obtain ⟨H,d,e⟩ := vertical_power (F := f ∘ A) (G := g ∘ A) (k := k)
      ((la.eventually df).mono fun _ i => i.comp _ (da _)) ord
      ((la.eventually dg).mono fun _ i => i.comp _ (da _)) (la.eventually v)
    refine ⟨k,H ∘ B,(lb.eventually d).mono fun _ i => i.comp _ (db _),?_⟩
    have inv (x) : A (B x) = x := by simp [A,B,T,add_comm p]
    filter_upwards [lb.eventually e] with x i
    change g (A (B x)) ^ k = f (A (B x)) * H (B x) at i
    rw [inv] at i
    exact i

theorem exercise_6_6_5 {p : Space n} {J : Ideal (O p)} (pr : J.IsPrincipal)
    {ι : Type} [Fintype ι] (A : Presentation p J ι) :
    VanishingIdeal p (PresentedZeros A) = J.radical := by
  refine le_antisymm ?_ (p184_l32_easy A)
  obtain ⟨a,ha⟩ := pr.principal
  obtain ⟨f,df,rfl⟩ := represent a
  have u : J ≤ VanishingIdeal p {x | f x = 0} := by
    rw [ha,Ideal.span_singleton_le_iff_mem,mem_van]
    exact Eventually.of_forall fun _ => id
  intro b i
  obtain ⟨g,dg,rfl⟩ := represent b
  obtain ⟨k,h,dh,t⟩ := power_germ df dg
    (((p183_l49 A _).mp u).and (mem_van.mp i) |>.mono fun _ j => j.2 ∘ j.1)
  rw [ha,Ideal.mem_radical_iff]
  refine ⟨k,Ideal.mem_span_singleton.mpr ⟨germ p h dh,Subtype.ext ?_⟩⟩
  change (definition_6_1_2 p).subtype (germ p g dg ^ k) = _
  rw [map_pow]
  change (p167_l09 p g)^k = p167_l09 p f * p167_l09 p h
  rw [← map_pow,← map_mul]
  exact (show g^k =ᶠ[𝓝 p] f*h from t).germ_eq
abbrev PrincipalAnalyticNullstellensatz := @exercise_6_6_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
