import Bartle.RealAnalysis.Chapter07.Classes
import Bartle.RealAnalysis.Chapter05.Intermediate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c d e u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

theorem exercise_7_2_1 (l : a < b) :
    ¬ R f a b ↔ ∃ ε > 0, ∀ n : ℕ, 0 < n → Apart f a b ε (1/n) := by
  rw [p216_l06 l]
  constructor
  · rintro ⟨ε,he,H⟩; exact ⟨ε,he,fun n hn => H _ (by positivity)⟩
  rintro ⟨ε,he,H⟩
  refine ⟨ε,he,fun d hd => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  obtain ⟨P,Q,p,q,m,r,w⟩ := H _ (Nat.succ_pos n)
  push_cast at m r
  exact ⟨P,Q,p,q,m.trans hn,r.trans hn,w⟩

abbrev ramp := splitRat (fun x => x+1) (fun _ => 0)
theorem hint_7_2_2 (p : Chain 0 1 P) (q : Chain 0 1 Q)
    (h : ∀ I ∈ P, ¬ Irrational I.tag) (k : ∀ I ∈ Q, Irrational I.tag) :
    1 ≤ S ramp P ∧ S ramp Q = 0 := by
  constructor
  · have H := sMono (f := fun _ => 1) (g := ramp) p (by
      intro I i; simp [ramp,splitRat,h I i,(tagIn p i).1])
    simpa [sConst p] using H
  simpa using sumTags (f := ramp) (c := 0) q (fun _ i => if_pos (k _ i))

theorem exercise_7_2_2 : ¬ R ramp 0 1 := by
  apply (p216_l06 zero_lt_one).2
  refine ⟨1,zero_lt_one,fun d hd => ?_⟩
  obtain ⟨n,t⟩ := exists_nat_one_div_lt hd
  obtain ⟨P,Q,p,q,m,r,_,h,k,_,_⟩ := hint_7_1_12 n
  obtain ⟨A,B⟩ := hint_7_2_2 p q h k
  exact ⟨P,Q,p,q,m.trans_lt t,r.trans_lt (m.trans_lt t),by rw [B,sub_zero]; exact A.trans (le_abs_self _)⟩

def tall (x : ℝ) : ℝ := if ∃ n : ℕ, 0 < n ∧ x = 1/(n:ℝ) then 1/x else 0
theorem hint_7_2_3 (n : ℕ) (hn : 1 < n) :
    ∃ P Q, Chain 0 1 P ∧ Chain 0 1 Q ∧ mesh P = 1/n ∧ mesh Q = mesh P ∧
      Q.map Panel.r = P.map Panel.r ∧ 1 ≤ S tall P ∧ S tall Q = 0 := by
  let d : ℝ := 1/n
  have h : 0 < d := by unfold d; positivity
  have k : d < 1 := by unfold d; exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hn)
  obtain ⟨T,t,m,w⟩ := uniformCells (a := d) (d := d) h (show 0 < n-1 by omega)
  rw [show d+↑(n-1:ℕ)*d = 1 by rw [Nat.cast_sub (by omega)]; unfold d; field_simp; ring] at t
  have p := definition_5_5_1.join (definition_5_5_1.single h (right_mem_Icc.mpr h.le)) t
  obtain ⟨Q,q,r,s,B⟩ := denseTags p _ irrationalTags
  refine ⟨_,Q,p,q,by rw [mappend,m]; simp [mesh,max_eq_left h.le,d],r,s,?_,?_⟩
  · have A := sMono (f := fun _ => 0) (g := tall) t (by
      intro I i; have l := h.trans_le (tagIn t i).1; unfold tall; split <;> positivity)
    rw [sConst t] at A
    rw [sAppend,sOne,show tall d = 1/d from if_pos ⟨n,by omega,rfl⟩,sub_zero,one_div,inv_mul_cancel₀ h.ne']
    linarith
  have Z (I) (i : I ∈ Q) : tall I.tag = 0 := by
    apply if_neg
    rintro ⟨j,_,e⟩
    exact B I i ⟨1/j,by push_cast; exact e.symm⟩
  simpa using sumTags q Z

theorem exercise_7_2_3 : ¬ R tall 0 1 := by
  apply (exercise_7_2_1 zero_lt_one).mpr
  refine ⟨1,zero_lt_one,fun n hn => ?_⟩
  obtain ⟨P,Q,p,q,m,r,_,u,v⟩ := hint_7_2_3 (n+1) (by omega)
  have w : mesh P < 1/n := by rw [m]; exact one_div_lt_one_div_of_lt (by positivity) (by norm_num)
  exact ⟨_,_,p,q,w,r.trans_lt w,by rw [v,sub_zero]; exact u.trans (le_abs_self _)⟩

theorem exercise_7_2_4 :
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, -x ≤ f x ∧ f x ≤ x) ∧ ¬ R f 0 1 := by
  let f := splitRat id (fun _ => 0)
  refine ⟨f,fun x hx => by unfold f splitRat; split <;> simp <;> linarith [hx.1],?_⟩
  intro h
  have H := corollary_7_2_9 h (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1:ℝ)/2 < 1) le_rfl
  apply (p216_l06 (by norm_num : (1:ℝ)/2 < 1)).mpr _ H
  refine ⟨1/4,by norm_num,fun d hd => ?_⟩
  obtain ⟨T,t,m⟩ := small (by norm_num : (1:ℝ)/2 < 1) hd
  obtain ⟨P,p,r,_,u⟩ := denseTags t _ rationalTags
  obtain ⟨Q,q,s,_,v⟩ := denseTags t _ irrationalTags
  have A := sMono (f := fun _ => 1/2) (g := f) p (fun I i => by simpa [f,splitRat,u I i] using (tagIn p i).1)
  rw [sConst p] at A
  refine ⟨P,Q,p,q,r.trans_lt m,s.trans_lt m,?_⟩
  rw [sumTags (f := f) (c := 0) q (fun I i => if_pos (v I i))]
  exact le_trans (by linarith) (le_abs_self _)

theorem exercise_7_2_6 : (dirichlet '' Icc 0 1).Finite ∧ ¬ Steps dirichlet (Icc 0 1) := by
  refine ⟨(show ({0,1} : Set ℝ).Finite by simp).subset ?_,fun h => exercise_7_1_12 (theorem_7_2_5 h)⟩
  rintro _ ⟨x,_,rfl⟩; unfold dirichlet splitRat; split <;> simp

theorem exercise_7_2_7 (p : Chain a b P) (f : ℝ → ℝ) :
    ∃ g, Steps g (Icc a b) ∧ HasR g a b (S f P) := by
  let k := S f P/(b-a)
  exact ⟨fun _ => k,⟨ordConnected_Icc,{Icc a b},by simp,by simp,by
    simp; exact ⟨ordConnected_Icc,k,fun _ _ _ => rfl⟩⟩,by
      simpa [k,div_mul_cancel₀ _ (sub_pos.mpr (chainLt p)).ne'] using example_7_1_3_a k a b⟩

theorem patchAbove (l : a < b) (h : ContinuousOn f (Icc a b)) (hc : c ∈ Icc a b)
    (ht : e < f c) : ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ ∀ x ∈ Icc u v, e ≤ f x := by
  obtain ⟨d,hd,H⟩ := Metric.continuousWithinAt_iff.mp (h c hc) (f c-e) (by linarith)
  refine ⟨max a (c-d/2),min b (c+d/2),le_max_left _ _,?_,min_le_left _ _,?_⟩
  · rw [max_lt_iff]; constructor <;> rw [lt_min_iff] <;> constructor <;> linarith [hc.1,hc.2]
  intro x hx
  rw [mem_Icc,max_le_iff,le_min_iff] at hx
  have z := H ⟨hx.1.1,hx.2.1⟩ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1.2,hx.2.2])
  rw [Real.dist_eq,abs_lt] at z; linarith [z.1]

theorem hint_7_2_8 (l : a < b) (h : ContinuousOn f (Icc a b)) (p : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hc : c ∈ Icc a b) (t : 0 < f c) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ (f c/2)*(v-u) ≤ J f a b := by
  obtain ⟨u,v,A,B,C,D⟩ := patchAbove l h hc (show f c/2 < f c by linarith)
  refine ⟨u,v,A,B,C,theorem_7_1_4_c l (exercise_7_1_15 A B.le C (half_pos t))
    (value l (theorem_7_2_6 l h)) ?_⟩
  intro x hx; unfold box; split
  · rw [mul_one]; exact D _ ‹_›
  rw [mul_zero]; exact p _ hx

theorem exercise_7_2_8 (l : a < b) (h : ContinuousOn f (Icc a b)) (p : ∀ x ∈ Icc a b, 0 ≤ f x)
    (z : J f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  apply le_antisymm _ (p x hx)
  by_contra! t
  obtain ⟨u,v,_,w,_,k⟩ := hint_7_2_8 l h p hx t
  exact (mul_pos (half_pos t) (sub_pos.mpr w)).not_ge (k.trans z.le)

theorem exercise_7_2_9 : (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ box 0 0 x) ∧ HasR (box 0 0) 0 1 0 ∧
    box 0 0 0 ≠ 0 ∧ ¬ ContinuousOn (box 0 0) (Icc 0 1) := by
  have H : HasR (box 0 0) 0 1 0 := by simpa using boxR (a := 0) le_rfl le_rfl zero_le_one
  have w : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ box 0 0 x := by intro x _; unfold box; split <;> norm_num
  exact ⟨w,H,by simp [box],fun C => by
    simpa [box] using exercise_7_2_8 zero_lt_one C w (HasR.val zero_lt_one H) 0 (by simp)⟩

theorem exercise_7_2_10 (l : a < b) (F : ContinuousOn f (Icc a b)) (G : ContinuousOn g (Icc a b))
    (h : J f a b = J g a b) : ∃ c ∈ Icc a b, f c = g c := by
  by_contra! n
  have H (x y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (p : f x < g x) (q : g y < f y) : False := by
    obtain ⟨z,hz,_,w⟩ := theorem_5_3_7 ordConnected_Icc (F.sub G) hx hy (sub_neg.mpr p) (sub_pos.mpr q)
    exact n z hz (sub_eq_zero.mp w)
  have ha := left_mem_Icc.mpr l.le
  rcases (n a ha).lt_or_gt with p|p
  · exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt l F G
      (fun x hx => le_of_not_gt (H a x ha (Ioc_subset_Icc_self hx) p)) ⟨a,ha,p⟩).ne h
  exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt l G F
    (fun x hx => le_of_not_gt fun q => H x a (Ioc_subset_Icc_self hx) ha q p) ⟨a,ha,p⟩).ne h.symm

theorem exercise_7_2_11 (l : a < b) (h : Bnd f a b) (k : ∀ c ∈ Ioo a b, R f c b) :
    R f a b ∧ Tendsto (fun c => J f c b) (𝓝[>] a) (𝓝 (J f a b)) := by
  have H : R f a b := by
    apply (theorem_7_2_3 l).mpr
    intro ε he
    obtain ⟨M,hM,B⟩ := h
    obtain ⟨c,ac,ct⟩ := exists_between (lt_min l (show a < a+ε/(2*M) by
      exact lt_add_of_pos_right _ (by positivity)))
    obtain ⟨cb,w⟩ := lt_min_iff.mp ct
    obtain ⟨L,H⟩ := k c ⟨ac,cb⟩
    let g r x := if x < c then r else f x
    have A (r) : HasR (g r) a b (r*(c-a)+L) := by
      refine joined ac cb (exercise_7_1_14 (example_7_1_3_a r a c) ?_) (H.congr ?_)
      · apply (finite_singleton c).subset; simp [g]; grind
      intro x hx; simp [g,hx.1.not_gt]
    refine ⟨_,_,_,_,A (-M),A M,?_,?_⟩
    · intro x hx; unfold g; split <;> simp [abs_le.mp (B x hx)]
    nlinarith [(lt_div_iff₀ (by positivity)).mp (show c-a < ε/(2*M) by linarith)]
  have C := intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff' (by finiteness)).mp (ii l H))
  rw [uIcc_of_le l.le] at C
  exact ⟨H,(C a (left_mem_Icc.mpr l.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT l))⟩

theorem hint_7_2_12 : (∀ x : ℝ, |Real.sin (1/x)| ≤ 1) ∧
    ∀ c ∈ Ioo (0:ℝ) 1, ContinuousOn (fun x => Real.sin (1/x)) (Icc c 1) :=
  ⟨fun _ => Real.abs_sin_le_one _,fun c hc =>
    Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Icc c 1) => (hc.1.trans_le hx.1).ne')⟩
theorem exercise_7_2_12 : R (fun x => Real.sin (1/x)) 0 1 ∧ Real.sin (1/(0:ℝ)) = 0 :=
  ⟨(exercise_7_2_11 zero_lt_one ⟨1,zero_lt_one,fun _ _ => hint_7_2_12.1 _⟩
    (fun c hc => theorem_7_2_6 hc.2 (hint_7_2_12.2 c hc))).1,by simp⟩
theorem exercise_7_2_13 : (∀ c ∈ Ioo (0:ℝ) 1, R (fun x => 1/x) c 1) ∧ ¬ R (fun x => 1/x) 0 1 := by
  refine ⟨fun c hc => theorem_7_2_6 hc.2 (continuousOn_const.div continuousOn_id
    fun _ hx => (hc.1.trans_le hx.1).ne'),fun h => ?_⟩
  obtain ⟨M,p,B⟩ := theorem_7_1_5 zero_lt_one h
  have t := B (1/(M+1)) ⟨by positivity,one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans (by simp)⟩
  simp [abs_of_pos (show 0 < M+1 by positivity)] at t
  linarith

theorem exercise_7_2_15 (l : a < b) (h : Bnd f a b) {E : Set ℝ} (n : E.Finite)
    (C : ∀ x ∈ Icc a b, x ∉ E → ContinuousWithinAt f (Icc a b) x) : R f a b := by
  refine ⟨_,regularHasR l ⟨h,?_⟩⟩
  filter_upwards [show ∀ᵐ x : ℝ, x ∉ E from ae_iff.mpr (by simpa using n.measure_zero volume)] with x hx t
  exact (C x (Ioo_subset_Icc_self t) hx).continuousAt (Icc_mem_nhds t.1 t.2)

abbrev ReciprocalMeshFailure := @exercise_7_2_1
abbrev RationalRampFailure := @exercise_7_2_2
abbrev GrowingSpikeFailure := @exercise_7_2_3
abbrev FixedBoundsInsufficient := @exercise_7_2_4
abbrev FiniteRangeNotStep := @exercise_7_2_6
abbrev SumAsStepIntegral := @exercise_7_2_7
abbrev ZeroAreaRigidity := @exercise_7_2_8
abbrev SingletonException := @exercise_7_2_9
abbrev EqualIntegralContact := @exercise_7_2_10
abbrev BoundedEndpointCompletion := @exercise_7_2_11
abbrev OscillatoryEndpointIntegral := @exercise_7_2_12
abbrev UnboundedPrefixFailure := @exercise_7_2_13
abbrev FiniteDiscontinuities := @exercise_7_2_15
abbrev RampTagBounds := @hint_7_2_2
abbrev ReciprocalFirstTag := @hint_7_2_3
abbrev PositivePatchBound := @hint_7_2_8
abbrev ReciprocalSineTails := @hint_7_2_12

end
end Bartle.RealAnalysis.Chapter07
