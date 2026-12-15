import Bartle.RealAnalysis.Chapter05.Extrema
import Bartle.RealAnalysis.Chapter04.Growth
import Bartle.RealAnalysis.Chapter02.Nested

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
variable {I : Set ℝ} {f g : ℝ → ℝ} {a b k : ℝ}

theorem theorem_5_3_5 (l : a ≤ b) (p : ContinuousOn f (Icc a b))
    (s : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) : ∃ c ∈ Ioo a b, f c = 0 :=
  s.elim (fun h => intermediate_value_Ioo l p h)
    (fun h => intermediate_value_Ioo' l p ⟨h.2,h.1⟩)

theorem theorem_5_3_7 (i : OrdConnected I) (p : ContinuousOn f I) (ha : a ∈ I) (hb : b ∈ I)
    (l : f a < k) (r : k < f b) : ∃ x ∈ I, x ∈ Ioo a b ∪ Ioo b a ∧ f x = k := by
  rcases le_total a b with e|e
  · obtain ⟨x,hx,z⟩ := intermediate_value_Ioo e (p.mono (i.out ha hb)) ⟨l,r⟩
    exact ⟨x,i.out ha hb (Ioo_subset_Icc_self hx),Or.inl hx,z⟩
  · obtain ⟨x,hx,z⟩ := intermediate_value_Ioo' e (p.mono (i.out hb ha)) ⟨l,r⟩
    exact ⟨x,i.out hb ha (Ioo_subset_Icc_self hx),Or.inr hx,z⟩

theorem theorem_5_3_10 (i : OrdConnected I) (p : ContinuousOn f I) : OrdConnected (f '' I) :=
  isPreconnected_iff_ordConnected.mp ((isPreconnected_iff_ordConnected.mpr i).image f p)
theorem corollary_5_3_8 (l : a ≤ b) (p : ContinuousOn f (Icc a b))
    (hk : k ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b))) :
    ∃ c ∈ Icc a b, f c = k :=
  (theorem_5_3_10 ordConnected_Icc p).out (p143_l33 l p).1 (p143_l33 l p).2.1 hk
theorem theorem_5_3_9 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) :
    f '' Icc a b = Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) :=
  Subset.antisymm (fun _ hx => ⟨csInf_le (isCompact_Icc.bddBelow_image p) hx,
    le_csSup (isCompact_Icc.bddAbove_image p) hx⟩) (fun _ hk => corollary_5_3_8 l p hk)

theorem p131_l20 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) :
    (HasMax f (Icc a b) ∧ HasMin f (Icc a b)) ∧ OrdConnected (f '' Icc a b) ∧
    ∃ g : ℝ → ℝ, ¬ ContinuousOn g (Icc 0 1) ∧ ¬ OrdConnected (g '' Icc 0 1) := by
  let g (x : ℝ) : ℝ := if x = 0 then 0 else 1
  have E : ¬ OrdConnected (g '' Icc 0 1) := by
    intro h
    have H := h.out (mem_image_of_mem g (by norm_num : (0:ℝ) ∈ Icc 0 1))
      (mem_image_of_mem g (by norm_num : (1:ℝ) ∈ Icc 0 1))
    obtain ⟨x,_,e⟩ := H (by norm_num [g] : (1/2:ℝ) ∈ Icc (g 0) (g 1))
    unfold g at e; split at e <;> norm_num at e
  exact ⟨theorem_5_3_4 l p,theorem_5_3_10 ordConnected_Icc p,g,
    fun t => E (theorem_5_3_10 ordConnected_Icc t),E⟩

theorem figure_5_3_3 : ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 3) ∧ f '' Icc 0 3 = Icc 0 3 ∧
    f 1 = 0 ∧ f 2 = 3 ∧ 0 < f 0 ∧ f 0 < f 3 ∧ f 3 < 3 ∧ f '' Icc 0 3 ≠ Icc (f 0) (f 3) := by
  let f (x : ℝ) := 1-x+2*(x-1+|x-1|)-2*(x-2+|x-2|)
  have t : ContinuousOn f (Icc 0 3) := by unfold f; fun_prop
  have e : f '' Icc 0 3 = Icc 0 3 := by
    refine Subset.antisymm ?_ ((theorem_5_3_10 ordConnected_Icc t).out
      (show (0:ℝ) ∈ f '' Icc 0 3 from ⟨1,by norm_num,by norm_num [f]⟩)
      ⟨2,by norm_num,by norm_num [f]⟩)
    rintro _ ⟨x,hx,rfl⟩
    simp only [mem_Icc,f,abs_eq_max_neg]; constructor <;> grind
  refine ⟨f,t,e,by norm_num [f],by norm_num [f],by norm_num [f],by norm_num [f],
    by norm_num [f],fun H => ?_⟩
  have h : (0:ℝ) ∈ Icc (f 0) (f 3) := H ▸ (show (0:ℝ) ∈ f '' Icc 0 3 by rw [e]; norm_num)
  norm_num [f] at h

theorem exercise_5_3_1 (l : a ≤ b) (p : ContinuousOn f (Icc a b)) (z : ∀ x ∈ Icc a b, 0 < f x) :
    ∃ α > 0, ∀ x ∈ Icc a b, α ≤ f x :=
  ⟨_,(isCompact_Icc.lt_sInf_iff_of_continuous (nonempty_Icc.mpr l) p 0).mpr z,
    fun x hx => csInf_le (isCompact_Icc.bddBelow_image p) (mem_image_of_mem _ hx)⟩
theorem exercise_5_3_2 (p : ContinuousOn f (Icc a b)) (q : ContinuousOn g (Icc a b))
    {u : SeqR} (e : ∀ n ≥ 1, u n ∈ Icc a b ∧ f (u n) = g (u n)) (t : Lim u k) :
    k ∈ Icc a b ∧ f k = g k := by
  have h := (eventually_ge_atTop 1).mono e
  have m := isClosed_Icc.mem_of_tendsto t (h.mono fun _ hx => hx.1)
  have v := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ t (h.mono fun _ hx => hx.1)
  exact ⟨m,tendsto_nhds_unique (((p k m).tendsto.comp v).congr' (h.mono fun _ hx => hx.2))
    ((q k m).tendsto.comp v)⟩
theorem exercise_5_3_3 (l : a ≤ b) (p : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ y ∈ Icc a b, |f y| ≤ |f x|/2) : ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l) p.abs
  obtain ⟨y,hy,e⟩ := h x hx
  have s : |f x| ≤ |f y| := m y hy
  exact ⟨x,hx,abs_eq_zero.mp (by linarith [abs_nonneg (f x)])⟩
theorem hint_5_3_3 (l : a ≤ b) (h : ∀ x ∈ Icc a b, ∃ y ∈ Icc a b, |f y| ≤ |f x|/2) :
    ∃ u : SeqR, u 1 = a ∧ ∀ n ≥ 1, u n ∈ Icc a b ∧ |f (u (n+1))| ≤ |f (u n)|/2 ∧
      |f (u n)|/2 ≤ (1/2:ℝ)^n*|f (u 1)| := by
  choose! F H D using h
  let u (n : ℕ) := F^[n-1] a
  have step (n : ℕ) (hn : 1 ≤ n) : u (n+1) = F (u n) := by
    unfold u; rw [show n+1-1 = (n-1)+1 by omega,Function.iterate_succ_apply']
  refine ⟨u,rfl,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base =>
    have ha : u 1 ∈ Icc a b := left_mem_Icc.mpr l
    exact ⟨ha,by rw [step 1 le_rfl]; exact D _ ha,by ring_nf; exact le_rfl⟩
  | succ n hn ih =>
    have e := step n hn
    have m : u (n+1) ∈ Icc a b := e.symm ▸ H _ ih.1
    exact ⟨m,by rw [step (n+1) (by omega)]; exact D _ m,by rw [pow_succ]; linarith [ih.2.1,ih.2.2]⟩

theorem hint_5_3_4 (p : Polynomial ℝ) (h : Odd p.natDegree) (e : 0 < p.leadingCoeff) :
    Tendsto p.eval atTop atTop ∧ Tendsto p.eval atBot atBot :=
  ⟨(example_4_3_16_c p h.pos).1 e,(example_4_3_16_d p h.pos e).2 h⟩
theorem exercise_5_3_4 (p : Polynomial ℝ) (h : Odd p.natDegree) : ∃ x, p.eval x = 0 := by
  have H (q : Polynomial ℝ) (o : Odd q.natDegree) (s : 0 < q.leadingCoeff) : ∃ x, q.eval x = 0 := by
    obtain ⟨t,u⟩ := hint_5_3_4 q o s
    obtain ⟨a,l⟩ := (u.eventually (eventually_le_atBot 0)).exists
    obtain ⟨b,r⟩ := (t.eventually (eventually_ge_atTop 0)).exists
    exact intermediate_value_univ a b q.continuous ⟨l,r⟩
  rcases lt_trichotomy 0 p.leadingCoeff with l|e|r
  · exact H p h l
  · have : p = 0 := Polynomial.leadingCoeff_eq_zero.mp e.symm
    exact ⟨0,by simp [this]⟩
  · obtain ⟨x,hx⟩ := H (-p) (by simpa using h) (by simpa using r)
    exact ⟨x,by simpa using hx⟩

theorem exercise_5_3_5 :
    ∃ x ∈ Ioo (1.035:ℝ) 1.040, ∃ y ∈ Ioo (-7.026:ℝ) (-7.025),
      x^4+7*x^3-9 = 0 ∧ y^4+7*y^3-9 = 0 ∧ x ≠ y ∧ |x-1.04| < 0.005 ∧ |y+7.03| < 0.005 := by
  let p (x : ℝ) := x^4+7*x^3-9
  obtain ⟨x,hx,e⟩ := theorem_5_3_5 (f := p) (by norm_num : (1.035:ℝ) ≤ 1.040)
    (by unfold p; fun_prop) (by norm_num [p])
  obtain ⟨y,hy,d⟩ := theorem_5_3_5 (f := p) (by norm_num : (-7.026:ℝ) ≤ -7.025)
    (by unfold p; fun_prop) (by norm_num [p])
  exact ⟨x,hx,y,hy,e,d,by linarith [hx.1,hy.2],abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2]),
    abs_lt.mpr (by constructor <;> linarith [hy.1,hy.2])⟩

theorem exercise_5_3_6 (p : ContinuousOn f (Icc 0 1)) (e : f 0 = f 1) :
    ∃ c ∈ Icc 0 (1/2:ℝ), f c = f (c+1/2) := by
  let g x := f x-f (x+1/2)
  have q : ContinuousOn g (Icc 0 (1/2:ℝ)) := by
    refine (p.mono (Icc_subset_Icc le_rfl (by norm_num))).sub
      (p.comp (continuousOn_id.add continuousOn_const) ?_)
    intro x hx; change x+1/2 ∈ Icc (0:ℝ) 1; constructor <;> linarith [hx.1,hx.2]
  have E : g 0 = -g (1/2) := by norm_num [g,e]; ring
  have H : (0:ℝ) ∈ g '' Icc 0 (1/2) := by
    rcases le_total (g 0) 0 with l|l
    · exact intermediate_value_Icc (by norm_num) q ⟨l,by linarith⟩
    · exact intermediate_value_Icc' (by norm_num) q ⟨by linarith,l⟩
  obtain ⟨c,hc,z⟩ := H
  exact ⟨c,hc,sub_eq_zero.mp z⟩
theorem p147_l46 {T : Type*} (temp : T → ℝ → ℝ) (p : ∀ t, ContinuousOn (temp t) (Icc 0 1))
    (e : ∀ t, temp t 0 = temp t 1) (t : T) :
    ∃ c ∈ Icc 0 (1/2:ℝ), temp t c = temp t (c+1/2) := exercise_5_3_6 (p t) (e t)

abbrev LocateRoot := @theorem_5_3_5
abbrev Bolzano := @theorem_5_3_7
abbrev PreserveIntervals := @theorem_5_3_10
abbrev AllBetweenBounds := @corollary_5_3_8
abbrev CompactIntervalImage := @theorem_5_3_9
abbrev IntervalPreview := @p131_l20
abbrev InteriorExtremes := @figure_5_3_3
abbrev PositiveMinimum := @exercise_5_3_1
abbrev CoincidenceLimits := @exercise_5_3_2
abbrev HalvingZero := @exercise_5_3_3
abbrev HalvingSequence := @hint_5_3_3
abbrev OddTails := @hint_5_3_4
abbrev OddPolynomialRoot := @exercise_5_3_4
abbrev QuarticBrackets := @exercise_5_3_5
abbrev AntipodalValues := @exercise_5_3_6
abbrev EquatorialTemperatures := @p147_l46

end
end Bartle.RealAnalysis.Chapter05
