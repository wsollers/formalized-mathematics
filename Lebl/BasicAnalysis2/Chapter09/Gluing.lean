import Lebl.BasicAnalysis2.Chapter09.Star

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05 Metric
open scoped Topology Classical
variable {n : ℕ} {U V : Set (E n)} {f g : E n → ℝ} {ω : Form n}
  {a b : ℝ} {γ : ℝ → E n}

theorem localDifferential {x : E n} (h : f =ᶠ[𝓝 x] g) :
    Differential f x = Differential g x := by
  funext i
  have m : Tendsto (fun t : ℝ => x+t • axis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • axis i) by fun_prop).tendsto 0
  exact (h.comp_tendsto m).deriv_eq

theorem shiftDifferential (f : E n → ℝ) (c : ℝ) (x : E n) :
    Differential (fun z => c+f z) x = Differential f x := by
  funext i
  change deriv (fun t : ℝ => c+f (x+t • axis i)) 0 = deriv (fun t : ℝ => f (x+t • axis i)) 0
  rw [deriv_const_add]

theorem exercise_9_3_6 (o : IsOpen U) (v : IsOpen V) (m : (U ∩ V).Nonempty)
    (j : Joined (U ∩ V)) (h : ContDiffOn ℝ 2 f U) (k : ContDiffOn ℝ 2 g V)
    (e : EqOn (Differential f) (Differential g) (U ∩ V)) :
    ∃ F, ContDiffOn ℝ 2 F (U ∪ V) ∧ EqOn (Differential F) (Differential f) U ∧
      EqOn (Differential F) (Differential g) V := by
  obtain ⟨p,hp⟩ := m
  let c := f p-g p
  let F := fun x => if x ∈ U then f x else c+g x
  have A (x) (hx : x ∈ U) : F =ᶠ[𝓝 x] f :=
    (o.eventually_mem hx).mono fun _ hz => if_pos hz
  have B (x) (hx : x ∈ V) : F =ᶠ[𝓝 x] (fun z => c+g z) := by
    filter_upwards [v.eventually_mem hx] with z hz
    by_cases t : z ∈ U
    · have d := (p084_l07 (o.inter v) j
        (show PotentialOn (U ∩ V) (Differential g) f from
          ⟨(h.mono inter_subset_left).of_le (by norm_num),e⟩) hp ⟨t,hz⟩).1
      have r := (p084_l07 (o.inter v) j
        (show PotentialOn (U ∩ V) (Differential g) g from
          ⟨(k.mono inter_subset_right).of_le (by norm_num),fun _ _ => rfl⟩) hp ⟨t,hz⟩).1
      rw [show F z = f z from if_pos t]; unfold c; linarith
    exact if_neg t
  refine ⟨F,(o.union v).contDiffOn_iff.mpr ?_,fun x hx => localDifferential (A x hx),
    fun x hx => (localDifferential (B x hx)).trans (shiftDifferential g c x)⟩
  rintro x (hx|hx)
  · exact (o.contDiffOn_iff.mp h hx).congr_of_eventuallyEq (A x hx)
  exact (contDiffAt_const.add (v.contDiffOn_iff.mp k hx)).congr_of_eventuallyEq (B x hx)
abbrev GluePotentials := @exercise_9_3_6 -- 89:14-17 On a joined nonempty overlap the primitives differ by one constant, so adjusting one gives a C² function on the union.

theorem p089_l26 (k : Pieces γ a b) : IsCompact (Trace γ a b) :=
  isCompact_Icc.image_of_continuousOn (exercise_9_2_1 k)
abbrev CompactTrace := @p089_l26 -- 89:26-27 Continuity on the compact parameter interval makes the trace compact.

theorem p089_l27 (o : IsOpen V) (k : Pieces γ a b) (m : MapsTo γ (Icc a b) V)
    (w : ClosedForm ω V) :
    ∃ (r : Icc a b → ℝ) (S : Finset (Icc a b)),
      Trace γ a b ⊆ ⋃ t ∈ S, ball (γ t) (r t) ∧
      ∀ t ∈ S, 0 < r t ∧ ball (γ t) (r t) ⊆ V ∧
        ∃ f, ContDiffOn ℝ 2 f (ball (γ t) (r t)) ∧ EqOn (Differential f) ω (ball (γ t) (r t)) := by
  choose r p h using fun t : Icc a b => p086_l35 o w (m t.property)
  obtain ⟨S,K⟩ := (p089_l26 k).elim_finite_subcover (fun t : Icc a b => ball (γ t) (r t))
    (fun _ => isOpen_ball) (by
      rintro _ ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (p _)⟩)
  exact ⟨r,S,K,fun t _ => ⟨p t,h t⟩⟩
abbrev FinitePotentialCover := @p089_l27 -- 89:26-29 Extract finitely many potential balls covering the trace, without prescribing which pairs intersect.

private theorem nearby (k : Pieces γ a b) (i : InjOn γ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    {R : ℝ} (hR : 0 < R) :
    ∃ r > 0, 2*r < R ∧ ∀ u ∈ Icc a b, dist (γ u) (γ t) < 2*r →
      ∀ v ∈ Icc a b, v ∈ uIcc t u → γ v ∈ ball (γ t) R := by
  have C := exercise_9_2_1 k
  obtain ⟨δ,p,D⟩ := Metric.continuousWithinAt_iff.mp (C t ht) R hR
  have O : IsClosed (γ '' (Icc a b \ ball t δ)) :=
    ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn (C.mono sdiff_subset)).isClosed
  have A : γ t ∉ γ '' (Icc a b \ ball t δ) := by
    rintro ⟨z,hz,e⟩
    exact hz.2 (by rw [i hz.1 ht e]; exact mem_ball_self p)
  obtain ⟨η,q,H⟩ := Metric.isOpen_iff.mp O.isOpen_compl _ A
  let r := min R η / 4
  have L : 2*r < η := by unfold r; linarith [min_le_right R η]
  refine ⟨r,by unfold r; positivity,by unfold r; linarith [min_le_left R η],?_⟩
  intro u hu m v hv w
  have uδ : dist u t < δ := by
    by_contra z
    exact H (mem_ball.mpr (m.trans L)) ⟨u,⟨hu,z⟩,rfl⟩
  apply D hv
  rw [Real.dist_eq,abs_lt] at uδ ⊢
  rw [uIcc,mem_Icc] at w
  rcases le_total t u with h|h
  · rw [min_eq_left h,max_eq_right h] at w; constructor <;> linarith [w.1,w.2,uδ.2]
  rw [min_eq_right h,max_eq_left h] at w; constructor <;> linarith [w.1,w.2,uδ.1]

private theorem subarc (o : IsOpen U) (h : PotentialOn U ω f) (k : Pieces γ a b)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (m : ∀ v ∈ Icc a b, v ∈ uIcc t u → γ v ∈ U) :
    Work ω γ t u = f (γ u)-f (γ t) := by
  rcases lt_trichotomy t u with l|e|l
  · exact exercise_9_3_3 o h (k.restrict ht.1 l hu.2) fun v hv =>
      m v (Icc_subset_Icc ht.1 hu.2 hv) (by rwa [uIcc_of_le l.le])
  · subst u; exact (p188_l49 _ t t).2.trans (sub_self _).symm
  change area _ t u = _
  rw [(p188_l49 _ t u).1,← neg_sub (f (γ t)) (f (γ u))]
  exact congrArg Neg.neg (exercise_9_3_3 o h (k.restrict hu.1 l ht.2) fun v hv =>
    m v (Icc_subset_Icc hu.1 ht.2 hv) (by rwa [uIcc_of_ge l.le]))

theorem exercise_9_3_7 (o : IsOpen V) (k : Pieces γ a b) (i : InjOn γ (Icc a b))
    (m : MapsTo γ (Icc a b) V) (w : ClosedForm ω V) :
    ∃ U, IsOpen U ∧ Trace γ a b ⊆ U ∧ U ⊆ V ∧
      ∃ f, ContDiffOn ℝ 2 f U ∧ EqOn (Differential f) ω U := by
  let T := Icc a b
  let z := fun t : T => γ t
  let W := Work ω γ a
  have I := p074_l73 k (workOn (show OneFormOn ω V from fun j => (w.1 j).continuousOn)) m
  choose R H S G C D using fun t : T => p086_l35 o w (m t.property)
  choose r P L M using fun t : T => nearby k i t.property (H t)
  let B := fun t : T => ball (z t) (R t)
  let A := fun t : T => ball (z t) (r t)
  let F := fun (t : T) x => (W t-G t (z t))+G t x
  have sub (t) : A t ⊆ B t := ball_subset_ball (by linarith [P t,L t])
  have reg (t) : ContDiffOn ℝ 2 (F t) (B t) := contDiffOn_const.add (C t)
  have pot (t) : PotentialOn (B t) ω (F t) :=
    ⟨(reg t).of_le (by norm_num),fun x hx => (shiftDifferential _ _ _).trans (D t hx)⟩
  have atCenter (t : T) : F t (z t) = W t := by unfold F; ring
  have same {t u : T} {x} (hx : x ∈ A t) (hy : x ∈ A u) (l : r u ≤ r t) : F t x = F u x := by
    have d : dist (z u) (z t) < 2*r t := by
      have q := mem_ball.mp hy
      rw [dist_comm] at q
      linarith [mem_ball.mp hx,dist_triangle (z u) x (z t)]
    have X := subarc isOpen_ball (pot t) k t.property u.property (M t _ u.property d)
    have Y : W u = W t+Work ω γ t u :=
      exercise_5_2_8 I (left_mem_Icc.mpr k.1.le) t.property u.property
    have eq : F t (z u) = F u (z u) := by
      change Work ω γ t u = F t (z u)-F t (z t) at X
      rw [atCenter] at X
      rw [atCenter]; linarith
    by_cases E : z u = x
    · rwa [← E]
    have J := (chordRegular E).pieces
    have K (s : T) (hu : z u ∈ B s) (h : x ∈ A s) :
        Work ω (chord (z u) x) 0 1 = F s x-F s (z u) := by
      have s₀ := (convex_ball (z s) (R s)).segment_subset hu (sub s h)
      rw [← (example_9_2_18 _ _).1] at s₀
      simpa [chord] using exercise_9_3_3 isOpen_ball (pot s) J (mapsTo_iff_image_subset.mpr s₀)
    linarith [K t (mem_ball.mpr (d.trans (L t))) hx,K u (mem_ball_self (H u)) hy]
  let U := ⋃ t, A t
  have O : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  let f := fun x => if h : ∃ t, x ∈ A t then F h.choose x else 0
  have E (t) (x) (hx : x ∈ A t) : f =ᶠ[𝓝 x] F t := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have h : ∃ u, y ∈ A u := ⟨t,hy⟩
    rw [show f y = F h.choose y by simp only [f,dif_pos h]]
    exact (le_total (r t) (r h.choose)).elim (same h.choose_spec hy)
      (fun l => (same hy h.choose_spec l).symm)
  refine ⟨U,O,?_,iUnion_subset fun t => (sub t).trans (S t),f,O.contDiffOn_iff.mpr ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩; exact mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (P _)⟩
  · intro x hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    exact (isOpen_ball.contDiffOn_iff.mp (reg t) (sub t ht)).congr_of_eventuallyEq (E t x ht)
  intro x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  exact (localDifferential (E t x ht)).trans ((pot t).2 (sub t ht))
abbrev SimpleArcNeighborhood := @exercise_9_3_7 -- 89:18-30 Normalize local primitives by accumulated work; shrink each ball so overlapping centers see their connecting subarc in the larger chart, then glue.

end Lebl.BasicAnalysis2.Chapter09
