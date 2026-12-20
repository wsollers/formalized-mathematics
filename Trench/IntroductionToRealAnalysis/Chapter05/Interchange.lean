import Trench.IntroductionToRealAnalysis.Chapter05.Tables
import Lebl.BasicAnalysis1.Chapter04.RoughCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real Metric
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial rectangle Mixed CoordinateSmooth
  IteratedPartial p061_l46)
variable {n : ℕ} {f : E n → ℝ} {U : Set (E n)} {p : E n}

abbrev p331_l03 := @Lebl.BasicAnalysis2.Chapter08.p061_l07

private theorem iteratedLimit {r : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (lim : Tendsto (fun z : ℝ × ℝ => r z.1 z.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 v))
    (h : ∀ᶠ k in 𝓝[≠] (0:ℝ), Tendsto (fun z => r z k) (𝓝[≠] 0) (𝓝 (g k))) :
    Tendsto g (𝓝[≠] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨S,hs,T,ht,u⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp lim _ (half_pos e))
  filter_upwards [ht,h] with k hk a
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply le_of_tendsto (a.dist (tendsto_const_nhds (x := v)))
  filter_upwards [hs] with z hz
  exact (show dist (r z k) v < ε/2 from u (show (z,k) ∈ S ×ˢ T from ⟨hz,hk⟩)).le

set_option maxHeartbeats 450000 in
theorem p331_l52 (i j : Fin n) (o : IsOpen U) (w : p ∈ U)
    (a : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (b : ∀ x ∈ U, HasPartial f (part f x i) x i)
    (d : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (c : ContinuousAt (Mixed f i j) p) :
    HasPartial (fun z => part f z i) (Mixed f i j p) p j := by
  let F := 𝓝[≠] (0:ℝ)
  have s : Tendsto (fun z : ℝ × ℝ => z.1) (F ×ˢ F) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have t : Tendsto (fun z : ℝ × ℝ => z.2) (F ×ˢ F) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have lim := p061_l46 p i j o w a d c s t
    (by filter_upwards [tendsto_fst.eventually (eventually_mem_set.mpr self_mem_nhdsWithin),
      tendsto_snd.eventually (eventually_mem_set.mpr self_mem_nhdsWithin)] with y hy hz using ⟨hy,hz⟩)
  have close : ∀ᶠ k : ℝ in F, p+k • axis j ∈ U := by
    have h : Tendsto (fun k : ℝ => p+k • axis j) F (𝓝 p) := by
      simpa using ((show Continuous (fun k : ℝ => p+k • axis j) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    exact h.eventually (o.mem_nhds w)
  rw [HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,
    hasLineDerivAt_iff_tendsto_slope_zero]
  apply iteratedLimit (r := rectangle f p i j) lim
  filter_upwards [close] with k h
  have l := ((hasLineDerivAt_iff_tendsto_slope_zero.mp (b _ h)).sub
    (hasLineDerivAt_iff_tendsto_slope_zero.mp (b _ w))).const_mul k⁻¹
  have r : Tendsto (fun z => rectangle f p i j z k) F
      (𝓝 (k⁻¹ * (part f (p+k • axis j) i-part f p i))) := by
    apply l.congr'
    exact Eventually.of_forall fun z => by
      simp only [rectangle,smul_eq_mul,add_right_comm p (k • axis j),div_eq_mul_inv,mul_inv_rev]
      ring
  simpa only [smul_eq_mul] using! r

theorem theorem_5_3_3 {f : E 2 → ℝ} {U : Set (E 2)} {p : E 2}
    (o : IsOpen U) (w : p ∈ U)
    (a : ∀ x ∈ U, HasPartial f (part f x 0) x 0)
    (b : ∀ x ∈ U, HasPartial f (part f x 1) x 1)
    (d : ∀ x ∈ U, HasPartial (fun z => part f z 0) (Mixed f 1 0 x) x 1)
    (c : ContinuousAt (Mixed f 1 0) p) :
    HasPartial (fun z => part f z 1) (Mixed f 1 0 p) p 0 :=
  p331_l52 1 0 o w a b d c

theorem exercise_5_3_10 (i j : Fin n) (o : IsOpen U) (w : p ∈ U)
    (a : ∀ x ∈ U, HasPartial f (part f x j) x j)
    (b : ∀ x ∈ U, HasPartial f (part f x i) x i)
    (d : ∀ x ∈ U, HasPartial (fun z => part f z j) (Mixed f i j x) x i)
    (c : ContinuousAt (Mixed f i j) p) :
    HasPartial (fun z => part f z i) (Mixed f i j p) p j := by
  let G : E 2 → E n := fun x => p+x 0 • axis j+x 1 • axis i
  have g : Continuous G := by unfold G; fun_prop
  have e : G 0 = p := by simp [G]
  have l (x : E 2) (t : ℝ) : G (x+t • axis 0) = G x+t • axis j := by
    simp [G,axis,EuclideanSpace.single_apply,add_smul,add_assoc,add_left_comm,add_comm]
  have r (x : E 2) (t : ℝ) : G (x+t • axis 1) = G x+t • axis i := by
    simp [G,axis,EuclideanSpace.single_apply,add_smul,add_assoc]
  have u (x : E 2) : part (f ∘ G) x 0 = part f (G x) j := by
    simp [part,lineDeriv,Function.comp_def,l]
  have v (x : E 2) : part (f ∘ G) x 1 = part f (G x) i := by
    simp [part,lineDeriv,Function.comp_def,r]
  have m : Mixed (f ∘ G) 1 0 = Mixed f i j ∘ G := by
    funext x
    simp only [Mixed,Lebl.BasicAnalysis2.Chapter08.p060_l06,u,Function.comp_apply]
    simp [part,lineDeriv,r]
  have h := theorem_5_3_3 (f := f ∘ G) (p := 0) (o.preimage g)
    (by simpa [e] using w)
    (fun x hx => by rw [u]; unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt; simp only [Function.comp_apply,l]; exact a _ hx)
    (fun x hx => by rw [v]; unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt; simp only [Function.comp_apply,r]; exact b _ hx)
    (fun x hx => by simp only [u,m,Function.comp_apply]; unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt; simp only [r]; exact d _ hx)
    (by rw [m]; exact (show ContinuousAt (Mixed f i j) (G 0) by rwa [e]).comp g.continuousAt)
  simp only [v,m,Function.comp_apply,e] at h
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt at h
  simpa only [l,e] using! h

abbrev theorem_5_3_4 := @Lebl.BasicAnalysis2.Chapter08.exercise_8_6_3

theorem p332_l36 (o : IsOpen U) (h : CoordinateSmooth U 4 f) (i j : Fin n)
    {l : List (Fin n)} (e : l.Perm [i,i,j,j]) :
    EqOn (IteratedPartial f l) (IteratedPartial f [i,i,j,j]) U :=
  theorem_5_3_4 o e (by simpa [e.length_eq] using h)

-- Induct on derivative order. At fixed order, split a permutation into
-- head interchanges and permutations of a strictly shorter tail.
theorem byOrder {α : Type*} {l r : List α} (P : List α → List α → Prop)
    (nil : P [] [])
    (step : ∀ i (l r : List α), l.Perm r → P l r → P (i :: l) (i :: r))
    (swap : ∀ i j l, P (j :: i :: l) (i :: j :: l))
    (join : ∀ u v w : List α, u.Perm v → P u v → P v w → P u w) (e : l.Perm r) : P l r := by
  have all : ∀ k : ℕ, ∀ a b : List α, a.Perm b → a.length = k → P a b := by
    intro k
    induction k with
    | zero =>
      intro a b h ha
      have hb := h.length_eq.symm.trans ha
      simp only [List.length_eq_zero_iff] at ha hb
      simpa [ha,hb] using nil
    | succ k ih =>
      intro a b h
      induction h with
      | nil => simp
      | cons i h _ => exact fun m => step i _ _ h (ih _ _ h (Nat.succ.inj m))
      | swap i j l => exact fun _ => swap i j l
      | trans h _ u v => exact fun m => join _ _ _ h (u m) (v (h.length_eq.symm.trans m))
  exact all _ _ _ e rfl

theorem exercise_5_3_11 (o : IsOpen U) {l r : List (Fin n)} (e : l.Perm r)
    (h : CoordinateSmooth U l.length f) : EqOn (IteratedPartial f l) (IteratedPartial f r) U := by
  have congr (l : List (Fin n)) {f g : E n → ℝ} (h : EqOn f g U) :
      EqOn (IteratedPartial f l) (IteratedPartial g l) U := by
    induction l generalizing f g with
    | nil => exact h
    | cons i l ih =>
      apply ih
      intro x hx
      exact (show f =ᶠ[𝓝 x] g from (eventually_mem_set.mpr (o.mem_nhds hx)).mono fun _ hy => h hy).lineDeriv_eq
  refine byOrder (fun a b => ∀ g : E n → ℝ, CoordinateSmooth U a.length g →
    EqOn (IteratedPartial g a) (IteratedPartial g b) U)
    (fun _ _ => fun _ _ => rfl) (fun i _ _ _ ih _ g => ih _ (g i).2) ?_
    (fun _ _ _ q a b g u => (a g u).trans (b g (q.length_eq ▸ u))) e f h
  · intro i j l f h
    apply congr l
    have u : CoordinateSmooth U 2 f :=
      (Lebl.BasicAnalysis2.Chapter08.p060_l51 o 2).mpr
        (((Lebl.BasicAnalysis2.Chapter08.p060_l51 o _).mp h).of_le (by simp; norm_cast; omega))
    intro x hx
    exact (exercise_5_3_10 i j o hx (u j).1 (u i).1 ((u j).2 i).1
      (((u j).2 i).2.continuousAt (o.mem_nhds hx))).lineDeriv.symm

abbrev exercise_5_3_12_a := @Finset.sum_pow_eq_sum_piAntidiag

theorem exercise_5_3_12_b_counterexample :
    (¬∃ l : List (Fin 2), l.length = 2 ∧ l.count 0 = 3) ∧
      Nat.multinomial Finset.univ ![3,0] = 1 := by
  constructor
  · rintro ⟨l,e,h⟩; have := List.count_le_length (a := (0:Fin 2)) (l := l); omega
  · norm_num [Nat.multinomial_univ_two]

theorem exercise_5_3_8 : ∃ f : E 2 → ℝ, (∀ x, HasPartial f 0 x 0 ∧
    HasPartial (fun y => part f y 0) 0 x 1) ∧ ∀ x a, ¬HasPartial f a x 1 := by
  obtain ⟨g,_,r⟩ := Lebl.BasicAnalysis1.Chapter04.p157_l11
  let f := fun x : E 2 => g (x 1)
  have h (x) : HasPartial f 0 x 0 := by
    change HasDerivAt (fun t : ℝ => f (x+t • axis 0)) 0 0
    simpa [f,axis,EuclideanSpace.single_apply] using (hasDerivAt_const (0:ℝ) (g (x 1)))
  refine ⟨f,fun x => ⟨h x,?_⟩,fun x a d => ?_⟩
  · simp_rw [show ∀ y, part f y 0 = 0 from fun y => (h y).lineDeriv]
    exact hasDerivAt_const _ _
  · have e : HasDerivAt (fun t => g (x 1+t)) a 0 := by
      simpa [HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,HasLineDerivAt,
        f,axis,EuclideanSpace.single_apply] using d
    have k := e.scomp_of_eq (x 1) ((hasDerivAt_id' (x 1)).sub_const (x 1)) (by simp)
    exact r (x 1) (by simpa [Function.comp_def] using k.differentiableAt)

theorem harmonicOnInterior {u v : E 2 → ℝ} {S : Set (E 2)}
    (c : CoordinateSmooth S 2 u) (d : CoordinateSmooth S 2 v)
    (a : ∀ x ∈ S, part u x 0 = part v x 1)
    (b : ∀ x ∈ S, part u x 1 = -part v x 0) {x : E 2} (hx : x ∈ interior S) :
    Mixed u 0 0 x+Mixed u 1 1 x = 0 ∧ Mixed v 0 0 x+Mixed v 1 1 x = 0 := by
  have h := mem_interior_iff_mem_nhds.mp hx
  have e (f : E 2 → ℝ) (k : CoordinateSmooth S 2 f) :
      Mixed f 0 1 x = Mixed f 1 0 x :=
    Lebl.BasicAnalysis2.Chapter08.p062_l24 x 0 1 isOpen_interior hx
      (fun y hy => (k 1).1 y (interior_subset hy)) (fun y hy => (k 0).1 y (interior_subset hy))
      (fun y hy => ((k 1).2 0).1 y (interior_subset hy))
      (fun y hy => ((k 0).2 1).1 y (interior_subset hy))
      (((k 1).2 0).2.continuousAt h) (((k 0).2 1).2.continuousAt h)
  have r (i : Fin 2) : Mixed u i 0 x = Mixed v i 1 x :=
    (show (fun y => part u y 0) =ᶠ[𝓝 x] (fun y => part v y 1) from (eventually_mem_set.mpr h).mono (fun y hy => a y hy)).lineDeriv_eq
  have s (i : Fin 2) : Mixed u i 1 x = -Mixed v i 0 x := by
    have k := ((d 0).2 i).1 x (interior_subset hx)
    have l : HasPartial (fun y => -part v y 0) (-Mixed v i 0 x) x i := HasDerivAt.neg k
    exact (l.congr_of_eventuallyEq ((eventually_mem_set.mpr h).mono (fun y hy => b y hy))).lineDeriv
  constructor <;> linarith [e u c,e v d,r 0,r 1,s 0,s 1]

theorem exercise_5_3_9 {u v : E 2 → ℝ} {S : Set (E 2)} (s : definition_5_1_21 S)
    (c : CoordinateSmooth S 2 u) (d : CoordinateSmooth S 2 v)
    (a : ∀ x ∈ S, part u x 0 = part v x 1)
    (b : ∀ x ∈ S, part u x 1 = -part v x 0) {x : E 2} (hx : x ∈ S) :
    Mixed u 0 0 x+Mixed u 1 1 x = 0 ∧ Mixed v 0 0 x+Mixed v 1 1 x = 0 := by
  have h {g : E 2 → ℝ} (r : CoordinateSmooth S 2 g)
      (p : ∀ y ∈ interior S, Mixed g 0 0 y+Mixed g 1 1 y = 0) :
      Mixed g 0 0 x+Mixed g 1 1 x = 0 := by
    have q : EqOn (fun y => Mixed g 0 0 y+Mixed g 1 1 y) (fun _ => 0) (interior S) :=
      fun _ hy => p _ hy
    exact q.of_subset_closure (((r 0).2 0).2.add ((r 1).2 1).2) continuousOn_const
      interior_subset (p307_l22 s).2 hx
  exact ⟨h c (fun _ hy => (harmonicOnInterior c d a b hy).1),
    h d (fun _ hy => (harmonicOnInterior c d a b hy).2)⟩

abbrev RectangleQuotientMeanValue := @p331_l03 -- 331:3-51
abbrev MixedDerivativeFromOneContinuousOrder := @p331_l52 -- 331:52-332:5
abbrev PlaneMixedPartialInterchange := @theorem_5_3_3 -- 330:79-332:5
abbrev FreezeTheOtherCoordinates := @exercise_5_3_10 -- 346:39-42
abbrev MultiplicitiesDetermineTheValue := @theorem_5_3_4 -- 332:8-35
abbrev FourthOrderTwoPlusTwo := @p332_l36 -- 332:33-38
abbrev PermutationInductionViaThePlaneTheorem := @exercise_5_3_11 -- 346:43-44
abbrev MultinomialExpansion := @exercise_5_3_12_a -- 346:48-61
abbrev TupleLengthMismatch := @exercise_5_3_12_b_counterexample -- 346:62-67
abbrev EverywhereMixedWithNoVerticalDerivative := @exercise_5_3_8 -- 346:29-32
abbrev ConjugateComponentsAreHarmonic := @exercise_5_3_9 -- 346:33-38

end Trench.IntroductionToRealAnalysis.Chapter05
