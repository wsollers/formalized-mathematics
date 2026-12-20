import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Domains
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
variable {n : ℕ} {D : Set (Space n)} {f : Space n → ℂ} {x : Space n}

def average (f : Space n → ℂ) (d : ℂ → Space n) (x : Space n) :=
  circleAverage (fun t => f (x + d t)) 0 1

-- Extra coordinate for a moving contour. Only the rim must lie in D.
lemma average_diff (o : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {d : ℂ → Space n} (hd : ∀ t ∈ sphere (0 : ℂ) 1, ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ d s)
    (hm : ∀ t ∈ sphere (0 : ℂ) 1, x + d t ∈ D) :
    DifferentiableAt ℂ (average f d) x := by
  let A (z : Space (n+1)) := (fun i : Fin n => z i.succ) + d (z 0)
  let U := interior {z | DifferentiableAt ℂ (f ∘ A) z}
  let b (y : Space n) : Space (n+1) := Fin.cons 0 y
  let v : Space (n+1) := Pi.single 0 1
  have db : Differentiable ℂ b := by
    apply differentiable_pi.mpr
    intro i; cases i using Fin.cases <;> simp [b] <;> fun_prop
  have ea (y : Space n) (t : ℂ) : A (line (b y) v t) = y + d t := by
    ext i; simp [A,line,b,v,Pi.single_apply]
  have du : DifferentiableOn ℂ (f ∘ A) U :=
    fun _ h => (show DifferentiableAt ℂ (f ∘ A) _ from interior_subset (s := {z | DifferentiableAt ℂ (f ∘ A) z}) h).differentiableWithinAt
  have e : average f d = p041_l22 (f ∘ A) v 1 ∘ b := by
    funext y; simp [average,p041_l22,comp_def,ea]
  rw [e]
  apply DifferentiableAt.comp x _ (db x)
  apply p041_l34 isOpen_interior (of_joint isOpen_interior du) one_pos
  intro t ht
  have h0 : line (b x) v t 0 = t := by simp [line,b,v]
  have d0 : Differentiable ℂ (fun z : Space (n+1) => z 0) := by fun_prop
  have dt : Differentiable ℂ (fun z : Space (n+1) => fun i : Fin n => z i.succ) := by fun_prop
  have dA : DifferentiableAt ℂ A (line (b x) v t) :=
    (dt _).add ((show DifferentiableAt ℂ d
      (line (b x) v t 0) by rw [h0]; exact (hd t ht).self_of_nhds).comp (line (b x) v t) (d0 _))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [dA.continuousAt.preimage_mem_nhds (o.mem_nhds
      (show A (line (b x) v t) ∈ D by rw [ea]; exact hm t ht)),
    (show ∀ᶠ z in 𝓝 (line (b x) v t), DifferentiableAt ℂ d (z 0) from
      (d0 (line (b x) v t)).continuousAt.eventually (show ∀ᶠ s in 𝓝 (line (b x) v t 0), DifferentiableAt ℂ d s by rw [h0]; exact hd t ht))] with z hz dz
  exact (hf.differentiableAt (o.mem_nhds hz)).comp z
    ((dt z).add (dz.comp z (d0 z)))

lemma average_eq (o : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {d : ℂ → Space n} (hd : ∀ t ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ d t)
    (h0 : d 0 = 0) (hm : ∀ t ∈ closedBall (0 : ℂ) 1, x + d t ∈ D) :
    average f d x = f x := by
  have H (t) (ht : t ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ (fun s => f (x + d s)) t :=
    (hf.differentiableAt (o.mem_nhds (hm t ht))).comp t ((differentiableAt_const _).add (hd t ht))
  unfold average
  rw [circleAverage_of_differentiable_on_off_countable (countable_empty)
    (by rw [abs_one]; exact fun t ht => (H t ht).continuousAt.continuousWithinAt)
    (by rw [abs_one]; exact fun t ht => H t (ball_subset_closedBall ht.1)),h0,add_zero]

variable (I : Set (Fin n)) (a b : ℝ)
def p049_l09 : Set (Space n) :=
  {z ∈ UnitPolydisc n | (∀ i ∈ I, a < ‖z i‖) ∨ (∀ i ∉ I, ‖z i‖ < b)}
abbrev HartogsFigure := @p049_l09

def p050_l12 {m : ℕ} (T : Space n → Space m) := T '' UnitPolydisc n
abbrev FigureHull := @p050_l12

private def fits (x : Space n) (d : ℂ → Space n) :=
  d 0 = 0 ∧ (∀ i ∉ I, ∀ t, d t i = 0) ∧
  (∀ t ∈ closedBall (0 : ℂ) 1, ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ d s) ∧
  (∀ t ∈ closedBall (0 : ℂ) 1, x + d t ∈ UnitPolydisc n) ∧
  (∀ t ∈ sphere (0 : ℂ) 1, ∀ i ∈ I, a < ‖(x + d t) i‖)

private lemma find_contour (ha : a < 1) (hx : x ∈ UnitPolydisc n) : ∃ d, fits I a x d := by
  classical
  let g (r : ℝ) (t : ℂ) (i : Fin n) :=
    if i ∈ I then p039_l44 (x i) (r * t) else x i
  have dn {w : ℂ} (hw : ‖w‖ ≤ 1) (i) : 1 - conj (x i) * w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have h : ‖conj (x i) * w‖ < 1 := by
      rw [norm_mul,norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt (p013_l32.mp hx i)
    simp [← e] at h
  have near : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ t ∈ sphere (0 : ℂ) 1, ∀ i ∈ I, a < ‖g r t i‖ := by
    apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro t ht
    have h : ‖t‖ = 1 := by simpa [mem_sphere] using ht
    refine (eventually_all).mpr fun i => ?_
    by_cases hi : i ∈ I
    · have ne := dn h.le i
      have eq : ‖1 - conj (x i) * t‖ = ‖x i - t‖ := by
        have e : ‖1 - conj (x i)*t‖^2 - ‖x i-t‖^2 = (1-‖x i‖^2)*(1-‖t‖^2) := by
          apply Complex.ofReal_injective
          simp only [ofReal_sub,ofReal_one,ofReal_mul,← (Chapter00.p006_l28 _).1,
            map_sub,map_one,map_mul,starRingEnd_self_apply]
          ring
        rw [h] at e
        nlinarith [norm_nonneg (1-conj (x i)*t),norm_nonneg (x i-t)]
      have h1 : a < ‖g 1 t i‖ := by
        simp [g,hi,p039_l44,norm_div,← eq,div_self (norm_ne_zero_iff.mpr ne),ha]
      have hc : ContinuousAt (fun p : ℝ × ℂ => ‖g p.1 p.2 i‖) (1,t) := by
        simp only [g,if_pos hi,p039_l44]
        refine ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        simpa
      exact (hc.eventually (lt_mem_nhds h1)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  obtain ⟨r,⟨hr,hr'⟩,h⟩ := ((eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := Iio 1)) |>.and self_mem_nhdsWithin |>.and
      (near.filter_mono nhdsWithin_le_nhds)).exists
  have small (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) : ‖(r : ℂ)*t‖ < 1 := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (by simpa [mem_closedBall] using ht)).trans_lt hr'
  refine ⟨fun t => g r t - x,?_,?_,?_,?_,?_⟩
  · ext i; by_cases hi : i ∈ I <;> simp [g,hi,p039_l44]
  · intro i hi t; simp [g,hi]
  · intro t ht
    filter_upwards [((show Continuous (fun s : ℂ => ‖(r : ℂ)*s‖) by fun_prop).continuousAt.eventually (gt_mem_nhds (small t ht)))] with s hs
    apply DifferentiableAt.sub _ (differentiableAt_const _)
    apply differentiableAt_pi.mpr
    intro i
    by_cases hi : i ∈ I
    · simp only [g,if_pos hi,p039_l44]
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) (dn (le_of_lt hs) i)
    · simp [g,hi] <;> fun_prop
  · intro t ht; rw [add_sub_cancel]
    apply p013_l32.mpr
    intro i; by_cases hi : i ∈ I
    · simpa [g,hi] using (disc_shift (p013_l32.mp hx i) (small t ht)).2.1
    · simpa [g,hi] using p013_l32.mp hx i
  · intro t ht; rw [add_sub_cancel]; exact h t ht

-- Uniqueness on each w-fibre, not on a putative connected intersection of charts.
theorem theorem_2_1_4 (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hf : DifferentiableOn ℂ f (p049_l09 I a b)) :
    p048_l32 (p049_l09 I a b) (UnitPolydisc n) f := by
  classical
  let H := p049_l09 I a b
  have o : IsOpen H := by
    have ho : IsOpen {x : Space n | ∀ i ∈ I, a < ‖x i‖} := by
      simp only [setOf_forall]; exact (Set.toFinite I).isOpen_biInter
        fun i _ => isOpen_lt continuous_const (by fun_prop)
    have ho' : IsOpen {x : Space n | ∀ i ∉ I, ‖x i‖ < b} := by
      simp only [setOf_forall]; exact (Set.toFinite Iᶜ).isOpen_biInter
        fun i _ => isOpen_lt (by fun_prop) continuous_const
    exact isOpen_ball.inter (ho.union ho')
  choose d hd using (fun x (hx : x ∈ UnitPolydisc n) => find_contour I a ha.2 hx)
  let F (x : Space n) := if h : x ∈ UnitPolydisc n then average f (d x h) x else 0
  have inH {y : Space n} {c} (hc : fits I a y c) (t) (ht : t ∈ sphere (0 : ℂ) 1) :
      y + c t ∈ H := ⟨hc.2.2.2.1 t (sphere_subset_closedBall ht),Or.inl (hc.2.2.2.2 t ht)⟩
  have unique (x : Space n) (hx : x ∈ UnitPolydisc n) (c e)
      (hc : fits I a x c) (he : fits I a x e) : average f c x = average f e x := by
    let y (s : ℂ) (i : Fin n) := if i ∈ I then x i else s * x i
    have dy : Differentiable ℂ y := by
      apply differentiable_pi.mpr
      intro i; by_cases h : i ∈ I <;> simp [y,h] <;> fun_prop
    let T := y ⁻¹' UnitPolydisc n
    have ot : IsOpen T := isOpen_ball.preimage dy.continuous
    have ct : Convex ℝ T := by
      intro p hp q hq u v hu hv huv
      have eq : y (u • p + v • q) = u • y p + v • y q := by
        funext i; by_cases hi : i ∈ I
        · simp only [y,hi,if_pos,Pi.add_apply,Pi.smul_apply,← add_smul,huv,one_smul]
        · simp [y,hi,add_mul,mul_assoc]
      change y _ ∈ UnitPolydisc n; rw [eq]; exact convex_ball _ _ hp hq hu hv huv
    have e1 : y 1 = x := by ext i; simp [y]
    have e0 : (0 : ℂ) ∈ T := by
      apply p013_l32.mpr; intro i; by_cases hi : i ∈ I <;>
        simp [y,hi,p013_l32.mp hx i]
    have result {g} (hg : fits I a x g) :
        DifferentiableOn ℂ (average f g ∘ y) T ∧
        (average f g ∘ y) =ᶠ[𝓝 0] (f ∘ y) := by
      have ok {s} (hs : s ∈ T) : fits I a (y s) g := by
        refine ⟨hg.1,hg.2.1,hg.2.2.1,?_,?_⟩
        · intro t ht; apply p013_l32.mpr; intro i; by_cases hi : i ∈ I
          · simpa [y,hi] using p013_l32.mp (hg.2.2.2.1 t ht) i
          · simpa [hg.2.1 i hi t] using p013_l32.mp hs i
        · intro t ht i hi; simpa [y,hi] using hg.2.2.2.2 t ht i hi
      constructor
      · exact fun s hs => ((average_diff o hf (fun t ht =>
          hg.2.2.1 t (sphere_subset_closedBall ht))
          (inH (ok hs))).comp s (dy s)).differentiableWithinAt
      · filter_upwards [ot.mem_nhds e0,ball_mem_nhds (0 : ℂ) hb.1] with s hs hb'
        refine average_eq o hf (fun t ht => (hg.2.2.1 t ht).self_of_nhds) hg.1 ?_
        intro t ht
        refine ⟨(ok hs).2.2.2.1 t ht,Or.inr fun i hi => ?_⟩
        simp only [Pi.add_apply,hg.2.1 i hi t,add_zero,y,if_neg hi,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (p013_l32.mp hx i).le).trans_lt
          (by simpa [mem_ball] using hb')
    have eq := ((result hc).1.analyticOnNhd ot).eqOn_of_preconnected_of_eventuallyEq
      ((result he).1.analyticOnNhd ot) ct.isPreconnected e0
      ((result hc).2.trans (result he).2.symm)
    simpa [e1] using eq (x := 1) (show (1 : ℂ) ∈ T by change y 1 ∈ UnitPolydisc n; rwa [e1])
  refine ⟨fun _ hx => hx.1,F,?_,?_⟩
  · intro x hx
    let c := d x hx
    have hc := hd x hx
    have cont (t) (ht : t ∈ closedBall (0 : ℂ) 1) :
        ContinuousAt (fun p : Space n × ℂ => p.1 + c p.2) (x,t) :=
      continuousAt_fst.add ((hc.2.2.1 t ht).self_of_nhds.continuousAt.comp continuousAt_snd)
    have core : ∀ᶠ z in 𝓝 x, ∀ t ∈ closedBall (0 : ℂ) 1, z + c t ∈ UnitPolydisc n :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t ht =>
        (cont t ht).preimage_mem_nhds (isOpen_ball.mem_nhds (hc.2.2.2.1 t ht))
    have rim : ∀ᶠ z in 𝓝 x, ∀ t ∈ sphere (0 : ℂ) 1, ∀ i ∈ I, a < ‖(z + c t) i‖ := by
      apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      intro t ht; apply eventually_all.mpr; intro i; by_cases hi : i ∈ I
      · have cc := ((continuous_apply i).continuousAt.comp
          (cont t (sphere_subset_closedBall ht))).norm
        exact (cc.eventually (lt_mem_nhds (hc.2.2.2.2 t ht i hi))).mono fun _ h _ => h
      · exact .of_forall fun _ h => (hi h).elim
    apply DifferentiableAt.differentiableWithinAt
    refine (average_diff o hf (fun t ht => hc.2.2.1 t (sphere_subset_closedBall ht))
      (inH hc)).congr_of_eventuallyEq ?_
    filter_upwards [core,rim,isOpen_ball.mem_nhds hx] with z hz hz' h
    simp only [F,dif_pos h]
    exact unique z h _ _ (hd z h) ⟨hc.1,hc.2.1,hc.2.2.1,hz,hz'⟩
  · intro x hx
    simp only [F,dif_pos hx.1]
    rcases hx.2 with r | r
    · have h0 : fits I a x (fun _ => 0) := by
        refine ⟨rfl,fun _ _ _ => rfl,fun t _ => .of_forall fun _ => differentiableAt_const _,
          fun _ _ => by simpa using hx.1,fun _ _ => by simpa using r⟩
      exact (unique x hx.1 _ _ (hd x hx.1) h0).trans
        (average_eq o hf (fun _ _ => differentiableAt_const _) rfl (fun _ _ => by simpa using hx))
    · have hc := hd x hx.1
      apply average_eq o hf (fun t ht => (hc.2.2.1 t ht).self_of_nhds) hc.1
      exact fun t ht => ⟨hc.2.2.2.1 t ht,Or.inr fun i hi => by
        simpa [hc.2.1 i hi t] using r i hi⟩
abbrev HartogsExtension := @theorem_2_1_4

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
