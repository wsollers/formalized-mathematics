import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Comparison
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Bornology InnerProductSpace
open scoped Topology
variable {U : Set ℂ} {u : ℂ → ℝ} {f : ℂ → Value} {p : ℂ} {r : ℝ}

lemma finiteUSC (k : UpperSemicontinuousOn u U) :
    UpperSemicontinuousOn (fun z => (u z : Value)) U := by
  intro z hz b j
  cases b with
  | bot => exact False.elim (not_lt_bot j)
  | coe b => exact (k z hz b (WithBot.coe_lt_coe.mp j)).mono fun _ h => WithBot.coe_lt_coe.mpr h

lemma subAtFinite (o : IsOpen U) (k : UpperSemicontinuousOn f U)
    (d : ∀ z ∈ U, f z ≠ ⊥ → ∃ u : ℂ → ℝ, HarmonicAt u z ∧
      f =ᶠ[𝓝 z] fun w => ↑(u w)) : Subharmonic f U := by
  apply (theorem_7_4_3 o k).mpr
  intro z hz
  by_cases h : f z = ⊥
  · obtain ⟨R,a,s⟩ := Metric.isOpen_iff.mp o _ hz
    exact ⟨R,a,s,fun _ _ _ => h.le.trans bot_le⟩
  obtain ⟨u,b,e⟩ := d z hz h
  obtain ⟨R,a,s⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hz).and (b.eventually.and e))
  refine ⟨R,a,fun _ hw => (s hw).1,fun r j l => ?_⟩
  have t := closedBall_subset_ball (x := z) l
  have q : Harmonic u (closedBall z r) := fun w hw => (s (t hw)).2.1
  have g := sphere_subset_closedBall.trans t
  apply le_csInf (majorantExists j (k.mono (fun _ hw => (s (g hw)).1)))
  rintro _ ⟨v,c,m,rfl⟩
  have L : Real.circleAverage u z r = u z :=
    HarmonicOnNhd.circleAverage_eq (by rw [abs_of_pos j]; exact q)
  rw [e.eq_of_nhds,WithBot.coe_le_coe,← L]
  apply Real.circleAverage_mono
    ((q.contDiffOn.continuousOn.mono sphere_subset_closedBall).circleIntegrable j.le)
    (c.circleIntegrable j.le)
  intro w hw
  rw [abs_of_pos j] at hw
  exact WithBot.coe_le_coe.mp ((s (g hw)).2.2.ge.trans (m w hw))

theorem p190_l79 (o : IsOpen U) (h : Harmonic u U) :
    Subharmonic (fun z => ↑(u z)) U :=
  subAtFinite o (finiteUSC h.contDiffOn.continuousOn.upperSemicontinuousOn)
    fun z hz _ => ⟨u,h z hz,EventuallyEq.rfl⟩
abbrev HarmonicIsSubharmonic := @p190_l79

theorem proposition_7_4_4 (o : IsOpen U) (h : Subharmonic f U) (hp : p ∈ U) :
    limsup f (𝓝[≠] p) = f p := by
  have k (b) (l : f p < b) : ∀ᶠ z in 𝓝[≠] p, f z < b := by
    have t := h.1 p hp b l
    rw [nhdsWithin_eq_nhds.mpr (o.mem_nhds hp)] at t
    exact t.filter_mono nhdsWithin_le_nhds
  obtain ⟨b,l⟩ := exists_gt (f p)
  have i := isBoundedUnder_of_eventually_le ((k b l).mono fun _ j => j.le)
  refine le_antisymm ((limsup_le_iff (h₂ := i)).mpr k) ?_
  by_contra! e
  obtain ⟨a,v,w⟩ := exists_between e
  cases a using WithBot.recBotCoe with
  | bot => exact not_lt_bot v
  | coe a =>
    obtain ⟨R,A,s⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (eventually_lt_of_limsup_lt v i))
    obtain ⟨t,B,T,L⟩ := smallUpper o h p hp
    obtain ⟨r,d,b⟩ := exists_between (lt_min A B)
    have y := averageDominates (L r d (lt_min_iff.mp b).2)
      (continuousOn_const (c := a)) (fun z hz =>
        (s (mem_ball.mpr ((mem_sphere.mp hz).trans_lt (lt_min_iff.mp b).1))
          (show z ≠ p from dist_pos.mp ((mem_sphere.mp hz).symm ▸ d))).le)
    rw [Real.circleAverage_const] at y
    exact w.not_ge y
abbrev NoUpwardSpikes := @proposition_7_4_4
abbrev exercise_7_4_5 := @proposition_7_4_4
abbrev LimsupExercise := @exercise_7_4_5

theorem exercise_7_4_8 (a : 0 < r) (k : ContinuousOn u (closedBall p r))
    (h : Harmonic u (ball p r)) {ε : ℝ} (e : 0 < ε) :
    ∃ V : Set ℂ, IsOpen V ∧ closedBall p r ⊆ V ∧ ∃ g : ℂ → ℝ, Harmonic g V ∧
      ∀ z ∈ closedBall p r, u z ≤ g z ∧ g z ≤ u z + ε := by
  obtain ⟨δ,d,j⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall p r).uniformContinuousOn_of_continuous k) (ε/2) (half_pos e)
  obtain ⟨t,b,l⟩ := exists_between (lt_min one_pos (div_pos d a))
  obtain ⟨b₁,b₂⟩ := lt_min_iff.mp l
  let G := fun z : ℂ => p + ((1-t:ℝ):ℂ)*(z-p)
  have D : Continuous G := by unfold G; fun_prop
  have S : MapsTo G (closedBall p r) (ball p r) := by
    intro z hz
    have m := mem_closedBall.mp hz
    rw [mem_ball,dist_eq_norm]
    simp only [G,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr b₁)]
    rw [dist_eq_norm] at m
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (sub_pos.mpr b₁).le) (by nlinarith)
  refine ⟨G ⁻¹' ball p r,isOpen_ball.preimage D,S,(u ∘ G) + fun _ => ε/2,
    (exercise_7_1_4_a (isOpen_ball.preimage D) (fun z _ => by unfold G; fun_prop)
      (mapsTo_preimage G _) h).add (hc _),fun z hz => ?_⟩
  have q : dist (G z) z < δ := by
    rw [dist_eq_norm,show G z-z = -(t:ℂ)*(z-p) by unfold G; push_cast; ring,norm_mul,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos b,← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) b.le)
      ((lt_div_iff₀ a).mp b₂)
  have y := j _ (ball_subset_closedBall (S hz)) _ hz q
  rw [Real.dist_eq,abs_lt] at y
  simp only [Pi.add_apply,Function.comp_apply]
  constructor <;> linarith
abbrev OuterHarmonicApproximation := @exercise_7_4_8

theorem p191_l28 (k : UpperSemicontinuousOn f U)
    (t : ∀ p r, 0 < r → closedBall p r ⊆ U → ∀ V : Set ℂ, IsOpen V → closedBall p r ⊆ V →
      ∀ g : ℂ → ℝ, Harmonic g V → (∀ z ∈ sphere p r, f z ≤ ↑(g z)) →
        ∀ z ∈ closedBall p r, f z ≤ ↑(g z)) : Subharmonic f U := by
  refine ⟨k,fun p r a s g c h b z hz => ?_⟩
  cases e : f z using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    apply WithBot.coe_le_coe.mpr
    by_contra! m
    obtain ⟨V,o,j,u,d,l⟩ := exercise_7_4_8 a c h (half_pos (sub_pos.mpr m))
    have q := t _ _ a s _ o j u d (fun y hy =>
      (b y hy).trans (WithBot.coe_le_coe.mpr (l y (sphere_subset_closedBall hy)).1)) z hz
    rw [e,WithBot.coe_le_coe] at q
    linarith [(l z hz).2]
abbrev NeighborhoodTestsSuffice := @p191_l28

theorem proposition_7_4_7_infinite {ι : Type*} {F : ι → ℂ → Value}
    (h : ∀ i, Subharmonic (F i) U) (k : UpperSemicontinuousOn f U)
    (e : ∀ z ∈ U, IsLUB (range fun i => F i z) (f z)) : Subharmonic f U := by
  refine ⟨k,fun p r a s u c d l z hz => (e _ (s hz)).2 ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (h i).2 p r a s u c d (fun w hw =>
    ((e _ (s (sphere_subset_closedBall hw))).1 (mem_range_self i)).trans (l w hw)) z hz
abbrev SubharmonicEnvelope := @proposition_7_4_7_infinite

theorem proposition_7_4_7_finite {ι : Type*} [Finite ι] {F : ι → ℂ → Value}
    (h : ∀ i, Subharmonic (F i) U) :
    Subharmonic (fun z => ⨆ i, F i z) U := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl j =>
    haveI := j
    simp [Subharmonic,definition_7_4_1,upperSemicontinuousOn_const]
  | inr j =>
    haveI := j
    have b (z) : BddAbove (range fun i => F i z) := (finite_range _).bddAbove
    apply proposition_7_4_7_infinite h _ (fun z _ => isLUB_ciSup (b z))
    intro z hz a l
    have g : ∀ᶠ w in 𝓝[U] z, ∀ i, F i w < a :=
      eventually_all.mpr fun i => (h i).1 _ hz a ((le_ciSup (b z) i).trans_lt l)
    filter_upwards [g] with w hw
    obtain ⟨i,e⟩ := exists_eq_ciSup_of_finite (f := fun i => F i w)
    exact e ▸ hw i
abbrev FiniteMaximum := @proposition_7_4_7_finite

theorem p190_l81 :
    ∃ f : ℂ → Value, Subharmonic f univ ∧ IsMinOn f univ 0 ∧ f 1 ≠ f 0 ∧
      IsLocalMax f (-1) := by
  let u := fun z : ℂ => max (0:ℝ) z.re
  have k : Continuous u := by unfold u; fun_prop
  have t := p190_l79 isOpen_univ p169_l48.1
  have l := p190_l79 isOpen_univ (hc 0)
  refine ⟨fun z => ↑(u z),⟨finiteUSC k.continuousOn.upperSemicontinuousOn,?_⟩,
    fun z _ => WithBot.coe_le_coe.mpr (by simp [u]),by simp [u],?_⟩
  · intro p r a s g c d h z hz
    simp only [u,WithBot.coe_le_coe,max_le_iff] at h ⊢
    exact ⟨WithBot.coe_le_coe.mp (l.2 p r a s g c d
      (fun w hw => WithBot.coe_le_coe.mpr (h w hw).1) z hz),
      WithBot.coe_le_coe.mp (t.2 p r a s g c d
        (fun w hw => WithBot.coe_le_coe.mpr (h w hw).2) z hz)⟩
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (gt_mem_nhds (show (-1:ℂ).re < 0 by simp))] with z hz
  simp [u,max_eq_left hz.le]
abbrev FlatButNotConstant := p190_l81

theorem exercise_7_4_11 (o : IsOpen U) {φ : ℝ → ℝ} (m : Monotone φ)
    (c : ConvexOn ℝ univ φ) (d : Subharmonic (fun z => ↑(u z)) U) :
    Subharmonic (fun z => ↑(φ (u z))) U := by
  have C : Continuous φ := continuousOn_univ.mp (c.continuousOn isOpen_univ)
  have k : UpperSemicontinuousOn (φ ∘ u) U := by
    intro z hz a j
    obtain ⟨b,l,t⟩ := ((C.continuousAt.eventually (gt_mem_nhds j)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (u z))) |>.and
      (eventually_mem_nhdsWithin (s := Ioi (u z)))).exists
    exact (d.1 z hz b (WithBot.coe_lt_coe.mpr t)).mono fun _ h =>
      lt_of_le_of_lt (m (WithBot.coe_lt_coe.mp h).le) l
  refine ⟨finiteUSC k,fun p r a s g K H t z hz => WithBot.coe_le_coe.mpr ?_⟩
  have q (w) (hw : w ∈ sphere p r) := WithBot.coe_le_coe.mp (t w hw)
  let x := u z
  let A := {b : ℝ | ∃ y, y < x ∧ b = (φ x-φ y)/(x-y)}
  have N : A.Nonempty := ⟨_,x-1,by linarith,rfl⟩
  have bound (v : ℝ) (hv : x < v) : (φ v-φ x)/(v-x) ∈ upperBounds A := by
    rintro _ ⟨y,l,rfl⟩
    exact c.slope_mono_adjacent (mem_univ y) (mem_univ v) l hv
  let B := sSup A
  have W : BddAbove A := ⟨_,bound (x+1) (by linarith)⟩
  have L (y : ℝ) : B*(y-x)+φ x ≤ φ y := by
    rcases lt_trichotomy y x with j | j | j
    · have b := (div_le_iff₀ (sub_pos.mpr j)).mp
        (le_csSup W (show (φ x-φ y)/(x-y) ∈ A from ⟨_,j,rfl⟩))
      unfold B; linarith
    · rw [j]; simp
    have b := (le_div_iff₀ (sub_pos.mpr j)).mp (csSup_le N (bound y j))
    unfold B; linarith
  have n : 0 ≤ B := le_trans (div_nonneg (sub_nonneg.mpr (m (show x-1 ≤ x by linarith)))
    (by linarith : 0 ≤ x-(x-1))) (le_csSup W ⟨x-1,by linarith,rfl⟩)
  rcases n.eq_or_lt with b | b
  · have T := p190_l79 isOpen_univ (hc (φ x))
    exact WithBot.coe_le_coe.mp (T.2 _ _ a (subset_univ _) g K H
      (fun w hw => WithBot.coe_le_coe.mpr (by simpa [← b] using (L (u w)).trans (q _ hw))) z hz)
  let v := ((B⁻¹) • (g - fun _ => φ x)) + fun _ => x
  have E := d.2 _ _ a s v (((K.sub continuousOn_const).const_smul _).add continuousOn_const)
    (((H.sub (hc _)).const_smul).add (hc _)) (fun w hw => by
      rw [WithBot.coe_le_coe]
      simp only [v,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul,
        ← sub_le_iff_le_add,le_div_iff₀ b]
      nlinarith [(L (u w)).trans (q w hw)]) z hz
  have J : x ≤ (g z-φ x)/B + x := by
    simpa [v,x,div_eq_inv_mul] using WithBot.coe_le_coe.mp E
  have T := (le_div_iff₀ b).mp (show 0 ≤ (g z-φ x)/B by linarith)
  linarith
abbrev IncreasingConvexComposition := @exercise_7_4_11

def candidates (U : Set ℂ) (u : ℂ → ℝ) (p : ℂ) : Set Value :=
  {x | ∃ v, UpperSemicontinuousOn v (closure U) ∧ Subharmonic v U ∧
    (∀ z ∈ frontier U, v z ≤ ↑(u z)) ∧ x = v p}

theorem exercise_7_4_15 (o : IsOpen U) (b : IsBounded U) (k : ContinuousOn u (closure U))
    (d : Harmonic u U) (hp : p ∈ U) : sSup (candidates U u p) = ↑(u p) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_,finiteUSC k.upperSemicontinuousOn,p190_l79 o d,fun _ _ => le_rfl,rfl⟩,?_⟩
  rintro _ ⟨v,c,h,t,rfl⟩
  exact exercise_7_4_7 o b c h k d t p (subset_closure hp)
abbrev PerronForSolvableData := @exercise_7_4_15

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
