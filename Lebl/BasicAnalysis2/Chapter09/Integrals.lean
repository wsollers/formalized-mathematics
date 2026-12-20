import Lebl.BasicAnalysis2.Chapter09.Paths

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Topology
variable {n : ℕ} {a b c d : ℝ} {γ β v : ℝ → E n} {h : ℝ → ℝ}

abbrev Form (n : ℕ) := E n → Fin n → ℝ
def definition_9_2_7 (ω : Form n) (S : Set (E n)) :=
  ∀ i, ContinuousOn (fun p => ω p i) S
abbrev OneFormOn := @definition_9_2_7 -- 74:20-25 One continuous real coefficient per coordinate on the specified set.

def pairing (ω : Form n) (p v : E n) := ∑ i, ω p i*v i
def density (f : E n → ℝ) (p v : E n) := f p*‖v‖
def pull (L : E n → E n → ℝ) (γ : ℝ → E n) (t : ℝ) := L (γ t) (deriv γ t)
def integral (L : E n → E n → ℝ) (γ : ℝ → E n) (a b : ℝ) := area (pull L γ) a b

def definition_9_2_9 (ω : Form n) := integral (pairing ω)
abbrev Work := @definition_9_2_9 -- 74:33-75:5 Apply the coefficients to velocity and integrate; finite corner values do not matter.

def definition_9_2_14 (f : E n → ℝ) := integral (density f)
abbrev Along := @definition_9_2_14 -- 78:10-42 Signed height times nonnegative speed gives the scalar path integral.

def length (γ : ℝ → E n) := Along (fun _ => 1) γ
def definition_9_2_17 (Γ : Set (E n)) (l : ℝ) :=
  ∃ (γ : ℝ → E n) (a b : ℝ), Pieces γ a b ∧ SimplePath γ a b ∧ Trace γ a b = Γ ∧
    length γ a b = l
abbrev HasCurveLength := @definition_9_2_17 -- 79:89-98 A simple regular-by-pieces presentation assigns the integral of one to its image.

variable {ω : Form n} {f : E n → ℝ} {L : E n → E n → ℝ} {S : Set (E n)}

def OnTrace (L : E n → E n → ℝ) (S : Set (E n)) :=
  ∀ (γ v : ℝ → E n) (a b : ℝ), MapsTo γ (Icc a b) S → Velocity γ v a b →
    ContinuousOn (fun t => L (γ t) (v t)) (Icc a b)

theorem workOn (w : OneFormOn ω S) : OnTrace (pairing ω) S := by
  intro γ v a b m j
  have c : ContinuousOn γ (Icc a b) := fun _ ht => (j.1 _ ht).continuousWithinAt
  exact continuousOn_finsetSum _ fun i _ =>
    ((w i).comp c m).mul (continuousCoords.mp j.2 i)

theorem alongOn (w : ContinuousOn f S) : OnTrace (density f) S := by
  intro γ v a b m j
  exact (w.comp (fun _ ht => (j.1 _ ht).continuousWithinAt) m).mul j.2.norm

theorem p077_l53 (p : a ≤ b) (j : Velocity γ v a b)
    (C : ContinuousOn (fun t => L (γ t) (v t)) (Icc a b)) :
    Has (pull L γ) a b (area (fun t => L (γ t) (v t)) a b) := by
  apply exercise_5_2_3 (lemma_5_2_7 p C)
  intro t ht
  rw [pull,((j.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
abbrev IntegralWithStops := @p077_l53 -- 77:53-78:3 The relative velocity formula holds for any C¹ curve, including stationary times.

theorem p074_l73 (k : Pieces γ a b) (w : OnTrace L S) (m : MapsTo γ (Icc a b) S) :
    RI (pull L γ) a b := by
  refine k.induct (P := fun x y => RI (pull L γ) x y)
    (fun _ _ _ _ i j _ u v => (proposition_5_2_2 i.le j.le).1.mpr ⟨u,v⟩) ?_
  rintro x y l r ⟨p,v,j,_⟩
  exact (p077_l53 p.le j (w γ v x y (fun _ ht => m (Icc_subset_Icc l r ht)) j)).1
abbrev PiecewisePullbackIntegrable := @p074_l73 -- 74:73-87 Piecewise pullbacks are Riemann integrable by gluing the closed-piece integrals.

theorem p075_l06 (k : Pieces γ a c) (w : OnTrace L S) (m : MapsTo γ (Icc a c) S)
    (i : b ∈ Icc a c) :
    integral L γ a c = integral L γ a b + integral L γ b c :=
  (proposition_5_2_2 i.1 i.2).2 (p074_l73 k w m)
abbrev SplitPullback := @p075_l06 -- 75:6-9 Any additional cut preserves the value, so minimality of the partition is unnecessary.

theorem proposition_9_2_10 (k : Pieces γ a c) (i : b ∈ Ioo a c)
    (w : OneFormOn ω (Trace γ a c)) :
    Pieces γ a b ∧ Pieces γ b c ∧ Work ω γ a c = Work ω γ a b + Work ω γ b c :=
  ⟨k.restrict le_rfl i.1 i.2.le,k.restrict i.1.le i.2 le_rfl,
    p075_l06 k (workOn w) (mapsTo_image _ _) (Ioo_subset_Icc_self i)⟩
abbrev SplitWork := @proposition_9_2_10 -- 75:10-22 Both restrictions remain paths and add to the original oriented integral.

theorem exercise_9_2_3 (k : Pieces γ a c) (i : b ∈ Ioo a c) (w : OneFormOn ω (Trace γ a c)) :
    Work ω γ a c = Work ω γ a b + Work ω γ b c := (proposition_9_2_10 k i w).2.2
abbrev WorkCutExercise := @exercise_9_2_3 -- 81:3-4 Apply Riemann additivity to the integrable pullback.

theorem exercise_9_2_6 (k : Pieces γ a c) (i : b ∈ Icc a c) (w : ContinuousOn f (Trace γ a c)) :
    RI (pull (density f) γ) a c ∧ Along f γ a c = Along f γ a b + Along f γ b c :=
  ⟨p074_l73 k (alongOn w) (mapsTo_image _ _),p075_l06 k (alongOn w) (mapsTo_image _ _) i⟩
abbrev ScalarIntegralByPieces := @exercise_9_2_6 -- 81:13-17 The whole scalar integral exists and implements recursive addition over every cut.

theorem p078_l03 (p : a ≤ b) (z : E n) (ω : Form n) :
    Trace (fun _ => z) a b = {z} ∧ Work ω (fun _ => z) a b = 0 ∧ length (fun _ => z) a b = 0 := by
  have e : area (fun _ => (0:ℝ)) a b = 0 := by simpa using (example_5_1_11 p 0).2
  refine ⟨?_,by simp [Work,definition_9_2_9,integral,show pull (pairing ω) (fun _ => z) = (fun _ => 0) by funext; simp [pull,pairing],e],
    by simp [length,Along,definition_9_2_14,integral,show pull (density (fun _ => 1)) (fun _ => z) = (fun _ => 0) by funext; simp [pull,density],e]⟩
  exact (nonempty_Icc.mpr p).image_const _
abbrev StationaryTrace := @p078_l03 -- 78:3-7 A stationary curve has singleton image, zero circulation and zero length.

theorem p079_l99 (p : a ≤ b) (j : Velocity γ v a b) :
    length γ a b = area (fun t => ‖v t‖) a b := by
  have k := p077_l53 (L := density (fun _ => 1)) p j
    (by simpa [density] using j.2.norm)
  simpa [length,Along,definition_9_2_14,integral,density] using k.2
abbrev LengthBySpeed := @p079_l99 -- 79:99-80:12 With unit weight the smooth-piece integral is just the speed integral.

theorem p080_l03 (k : Pieces γ a b) :
    RI (fun t => ‖deriv γ t‖) a b ∧ ∃ s : Set ℝ, s.Finite ∧
      ∀ t ∈ Ioo a b \ s, DifferentiableAt ℝ γ t ∧ ContinuousAt (fun r => ‖deriv γ r‖) t := by
  refine ⟨?_,?_⟩
  · simpa [show pull (density (fun _ => 1)) γ = (fun t => ‖deriv γ t‖) by funext; simp [pull,density]] using p074_l73 k (alongOn (continuousOn_const
      (s := (univ : Set (E n))) (c := (1:ℝ)))) (fun _ _ => mem_univ _)
  obtain ⟨p,s,i,j⟩ := k
  refine ⟨s,i,fun t ht => ?_⟩
  obtain ⟨δ,m,u⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.inter i.isClosed.isOpen_compl).mem_nhds
      (show t ∈ Ioo a b ∩ sᶜ from ht))
  have sub : Icc (t-δ/2) (t+δ/2) ⊆ Ioo a b ∩ sᶜ := by
    intro x hx; apply u; rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have e : t-δ/2 < t+δ/2 := by linarith
  obtain ⟨_,v,⟨d,c⟩,_⟩ := j _ _ (sub (left_mem_Icc.mpr e.le)).1.1.le e
    (sub (right_mem_Icc.mpr e.le)).1.2.le (fun _ h => (sub (Ioo_subset_Icc_self h)).2)
  have w : t ∈ Ioo (t-δ/2) (t+δ/2) := ⟨by linarith,by linarith⟩
  have D (r) (hr : r ∈ Ioo (t-δ/2) (t+δ/2)) :=
    (d r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  exact ⟨(D _ w).differentiableAt,(c.norm.continuousAt (Icc_mem_nhds w.1 w.2)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds w) fun r hr => congrArg norm (D r hr).deriv)⟩
abbrev SpeedOutsideFiniteBreaks := @p080_l03 -- 80:3-19 Speed is bounded and Riemann integrable, and is continuous off a finite set and the ends.

private theorem eraseCut (l : Regular γ a b) (r : Regular γ b c)
    (h : DifferentiableAt ℝ γ b) : Regular γ a c := by
  obtain ⟨p,v,V,nv⟩ := l
  obtain ⟨q,w,W,nw⟩ := r
  have endValue {i j : ℝ} {u : ℝ → E n} (z : i < j) (m : b ∈ Icc i j)
      (d : Velocity γ u i j) : u b = deriv γ b :=
    ((d.1 b m).derivWithin (uniqueDiffOn_Icc z b m)).symm.trans
      (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc z b m))
  have e := (endValue p (right_mem_Icc.mpr p.le) V).trans
    (endValue q (left_mem_Icc.mpr q.le) W).symm
  let u := fun t => if t ≤ b then v t else w t
  have A : EqOn u v (Icc a b) := fun t ht => if_pos ht.2
  have B : EqOn u w (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|i
    · simp [u,e]
    exact if_neg i.not_ge
  have all : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc p.le q.le).symm
  refine ⟨p.trans q,u,⟨?_,by rw [all]; exact
    (V.2.congr A).union_of_isClosed (W.2.congr B) isClosed_Icc isClosed_Icc⟩,?_⟩
  · intro t ht
    rcases lt_trichotomy t b with i|rfl|i
    · have m := show t ∈ Icc a b from ⟨ht.1,i.le⟩
      rw [A m]
      apply (V.1 t m).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds i)]
        with x hx hxb using ⟨hx.1,hxb⟩
    · rw [A (right_mem_Icc.mpr p.le),endValue p (right_mem_Icc.mpr p.le) V]
      exact h.hasDerivAt.hasDerivWithinAt
    have m := show t ∈ Icc b c from ⟨i.le,ht.2⟩
    rw [B m]
    apply (W.1 t m).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds i)]
      with x hx hbx using ⟨hbx,hx.2⟩
  rw [all]
  rintro t (ht|ht)
  · rw [A ht]; exact nv t ht
  rw [B ht]; exact nw t ht

theorem p074_l74 (k : Pieces γ a b) :
    let s := {t ∈ Ioo a b | ¬DifferentiableAt ℝ γ t}
    s.Finite ∧ GoodCuts γ a b s := by
  intro s
  obtain ⟨u,f,h⟩ := (p080_l03 k).2
  refine ⟨f.subset (fun t ht => Classical.byContradiction fun z => ht.2 (h t ⟨ht.1,z⟩).1),?_⟩
  intro x y l p r m
  have D (t) (ht : t ∈ Ioo x y) : DifferentiableAt ℝ γ t := by
    by_contra n
    exact m t ht ⟨⟨l.trans_lt ht.1,ht.2.trans_le r⟩,n⟩
  exact (k.restrict l p r).induct
    (fun _ t _ L i j R v w => eraseCut v w (D t ⟨L.trans_lt i,j.trans_le R⟩))
    (fun _ _ _ _ h => h)
abbrev MinimalPathCuts := @p074_l74 -- 74:73-75 A differentiable join has matching limiting velocities, so the interior nondifferentiability set alone gives a finite partition.

theorem integralCongr (k : Pieces γ a b) (w : OnTrace L S) (m : MapsTo γ (Icc a b) S)
    (e : EqOn β γ (Icc a b)) : integral L β a b = integral L γ a b := by
  refine (exercise_5_2_3 (p074_l73 k w m) (g := pull L β) ?_).2
  intro t ht
  have j : β =ᶠ[𝓝 t] γ := eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ h => e h
  rw [pull,pull,j.deriv_eq,j.eq_of_nhds]

def splice (γ β : ℝ → E n) (b : ℝ) (t : ℝ) := if t ≤ b then γ t else β t

theorem exercise_9_2_12 (k : Pieces γ a b) (l : Pieces β b c) (e : γ b = β b) :
    Pieces (splice γ β b) a c ∧ ∀ ω, OneFormOn ω (Trace (splice γ β b) a c) →
    Work ω (splice γ β b) a c = Work ω γ a b + Work ω β b c := by
  have u : EqOn (splice γ β b) γ (Icc a b) := fun t ht => if_pos ht.2
  have v : EqOn (splice γ β b) β (Icc b c) := by
    intro t ht; rcases ht.1.eq_or_lt with r|r
    · subst t; simp [splice,e]
    exact if_neg r.not_ge
  have p := (k.congr u).join (l.congr v)
  refine ⟨p,fun ω w => ?_⟩
  rw [(proposition_9_2_10 p ⟨k.1,l.1⟩ w).2.2]
  exact congrArg₂ (· + ·)
    (integralCongr k (workOn w) (fun t ht => ⟨t,⟨ht.1,ht.2.trans l.1.le⟩,u ht⟩) u)
    (integralCongr l (workOn w) (fun t ht => ⟨t,⟨k.1.le.trans ht.1,ht.2⟩,v ht⟩) v)
abbrev ConcatenateWork := @exercise_9_2_12 -- 82:3-20 Matching endpoint values suffice for splicing; one-sided velocities may differ.

theorem exercise_9_2_8 (k : Regular γ 0 1) (w : OneFormOn ω (Trace γ 0 1)) :
    ∃ g, COne (Work ω γ 0) g 0 1 := by
  obtain ⟨p,v,j,_⟩ := k
  let g := fun t => pairing ω (γ t) (v t)
  have c : ContinuousOn g (Icc 0 1) := workOn w γ v _ _ (mapsTo_image _ _) j
  have e : EqOn (Work ω γ 0) (area g 0) (Icc 0 1) := by
    intro t ht
    have s := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
    exact (p077_l53 (L := pairing ω) ht.1
      (show Velocity γ v 0 t from ⟨fun x hx => (j.1 _ (s hx)).mono s,j.2.mono s⟩)
      (c.mono s)).2
  exact ⟨g,fun t ht => (exercise_5_3_4 c (left_mem_Icc.mpr p.le) t ht).congr_of_mem
    (fun _ h => e h) ht,c⟩
abbrev AccumulatedWorkDerivative := @exercise_9_2_8 -- 81:26-31 Varying the upper limit gives a relative C¹ primitive on the entire unit interval.

end Lebl.BasicAnalysis2.Chapter09
