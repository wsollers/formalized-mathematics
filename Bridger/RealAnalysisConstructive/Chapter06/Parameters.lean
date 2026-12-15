import Bridger.RealAnalysisConstructive.Chapter06.IntegralTools

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05
variable {E T : Set ℝ} {f g : ℝ → ℝ → ℝ} {F G B : ℝ → ℝ} {a b c d x y e : ℝ}

def definition_6_5_9 (f : ℝ → ℝ → ℝ) (E T : Set ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ x ∈ E, ∀ y ∈ E, ∀ t ∈ T, ∀ s ∈ T,
    |y-x| < d → |s-t| < d → |f y s-f x t| < e
abbrev Joint := definition_6_5_9

theorem p230_l53 : (∀ x : ℝ, UC (fun t => x*t) univ ∧ UC (fun t => t*x) univ) ∧
    ¬ Joint (fun x t => x*t) univ univ := by
  constructor
  · intro x
    have U := proposition_6_1_13 (M := |x|) (exercise_6_1_1_b x) (fun _ _ => le_rfl)
    exact ⟨U,by simpa [mul_comm] using U⟩
  · intro h
    obtain ⟨r,q,l⟩ := h 1 one_pos
    have A := l 0 trivial (r/2) trivial (2/r) trivial (2/r) trivial
      (by rw [sub_zero,abs_of_pos (half_pos q)]; linarith) (by simpa)
    dsimp only at A
    rw [zero_mul,sub_zero,show r/2*(2/r) = 1 by field_simp,abs_one] at A
    exact lt_irrefl _ A

lemma slice (u : Joint f E T) (i : x ∈ E) : UC (f x) T := by
  intro e p
  obtain ⟨d,q,k⟩ := u e p
  exact ⟨d,q,fun t j s l h => (k x i x i s l t j (by simpa) h).le⟩

lemma swapJoint (u : Joint f E T) : Joint (fun t x => f x t) T E := by
  intro e p
  obtain ⟨d,q,k⟩ := u e p
  exact ⟨d,q,fun t j s l x i y m h r => k x i y m t j s l r h⟩

lemma budget (p : 0 < e) (o : a ≤ b) :
    0 < e/(b-a+1) ∧ e/(b-a+1)*(b-a) ≤ e := by
  have k : 0 < b-a+1 := by linarith
  exact ⟨by positivity,by field_simp; linarith⟩

theorem proposition_6_5_10 (o : a ≤ b) (u : Joint f E (Icc a b)) : UC (p230_l25 f a b) E := by
  intro e p
  obtain ⟨r,q,h⟩ := u _ (budget p o).1
  refine ⟨r,q,fun x i y j t => ?_⟩
  have A := ucCont (slice u i)
  have B := ucCont (slice u j)
  unfold p230_l25
  rw [← areaSub o A B]
  exact (areaBound o (A.sub B) (fun z k => (h y j x i z k z k t (by simpa)).le)).trans (budget p o).2

def definition_6_5_11 (f g : ℝ → ℝ → ℝ) (E T : Set ℝ) :=
  ∀ t ∈ T, UD (fun x => f x t) (fun x => g x t) E
abbrev PartialD := definition_6_5_11

theorem p231_l51 (s : OrdConnected E) (u : PartialD f g E T) (v : Joint g E T) (p : 0 < e) :
    ∃ d > 0, ∀ t ∈ T, DR (fun x => f x t) (fun x => g x t) E e d := by
  obtain ⟨d,q,k⟩ := v e p
  exact ⟨d,q,fun t i => exercise_6_1_10 s (u t i)
    ⟨q,fun x j y l h => (k y l x j t i t i h (by simpa)).le⟩⟩

theorem theorem_6_5_12 (o : a ≤ b) (s : OrdConnected E)
    (u : ∀ x ∈ E, UC (f x) (Icc a b)) (v : PartialD f g E (Icc a b)) (w : Joint g E (Icc a b)) :
    UD (p230_l25 f a b) (p230_l25 g a b) E := by
  intro e p
  obtain ⟨d,q,h⟩ := p231_l51 s v w (budget p o).1
  refine ⟨d,ofRem q ?_⟩
  intro x i y j t
  have A := ucCont (u x i)
  have C := ucCont (u y j)
  have D := ucCont (slice w i)
  unfold p230_l25
  rw [← areaSub o C A,mul_comm (area _ _ _),← areaScale o D,← areaSub (f := fun z => f y z-f x z) (g := fun z => (y-x)*g x z) o (C.sub A) (continuousOn_const.mul D)]
  have R := areaBound (f := fun z => f y z-f x z-(y-x)*g x z) o ((C.sub A).sub ((continuousOn_const (c := y-x)).mul D))
    (B := e/(b-a+1)*|y-x|) (fun z l => by simpa only [mul_comm (y-x)] using remBound (h z l) i j t)
  exact R.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (budget p o).2 (abs_nonneg _))

theorem corollary_6_5_13 (o : a ≤ b) (p : c ≤ d) (u : Joint f (Icc a b) (Icc c d)) :
    area (fun y => area (fun x => f x y) a b) c d = area (fun x => area (f x) c d) a b := by
  let H := fun y x => area (f x) c y
  have i := left_mem_Icc.mpr p
  have j := right_mem_Icc.mpr p
  have A : ∀ y ∈ Icc c d, UC (H y) (Icc a b) := by
    intro y t
    apply proposition_6_5_10 t.1
    intro e q
    obtain ⟨r,l,w⟩ := u e q
    have m : Icc c y ⊆ Icc c d := fun _ j => ⟨j.1,j.2.trans t.2⟩
    exact ⟨r,l,fun x k z h v n s b => w x k z h v (m n) s (m b)⟩
  have D := theorem_6_5_12 o ordConnected_Icc A
    (fun x k => theorem_6_3_1 ordConnected_Icc (slice u k) i) (swapJoint u)
  change area (p230_l25 (fun y x => f x y) a b) c d = _
  simpa [p230_l25,H,areaSelf,areaConst] using corollary_6_3_6 ordConnected_Icc D i j

abbrev exercise_6_5_4 := @corollary_6_5_13

def definition_6_5_14 (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  ∀ e > 0, ∃ R, ∀ M > R, ∀ x ∈ E, |F x-area (f x) a M| ≤ e

def CommonLimit (l : Filter ℝ) (H : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (E : Set ℝ) :=
  ∀ e > 0, ∀ᶠ M in l, ∀ x ∈ E, |F x-H M x| ≤ e

theorem p232_l12 : definition_6_5_14 f F E a ↔ CommonLimit atTop (p230_l25 f a) F E := by
  constructor
  · intro h e p
    obtain ⟨R,k⟩ := h e p
    exact (eventually_gt_atTop R).mono k
  · intro h e p
    obtain ⟨R,k⟩ := eventually_atTop.mp (h e p)
    exact ⟨R,fun _ t => k _ t.le⟩

lemma commonUC {l : Filter ℝ} [l.NeBot] (u : ∀ᶠ M in l, UC (f M) E)
    (h : CommonLimit l f F E) : UC F E := by
  intro e p
  have r : 0 < e/3 := by positivity
  obtain ⟨M,t,k⟩ := (u.and (h _ r)).exists
  obtain ⟨d,q,w⟩ := t _ r
  refine ⟨d,q,fun x i y j m => ?_⟩
  obtain ⟨A,B⟩ := abs_le.mp (k x i)
  obtain ⟨C,D⟩ := abs_le.mp (k y j)
  obtain ⟨P,Q⟩ := abs_le.mp (w x i y j m)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem theorem_6_5_15 (u : ∀ M ≥ a, Joint f E (Icc a M)) (h : definition_6_5_14 f F E a) : UC F E :=
  commonUC ((eventually_ge_atTop a).mono fun _ t => proposition_6_5_10 t (u _ t)) (p232_l12.mp h)

theorem p232_l70 : Joint (fun _ t => t) (Icc 0 1) (Ici 0) ∧
    ¬ ∃ M : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Ici (0:ℝ), |t| ≤ M := by
  constructor
  · exact fun e p => ⟨e,p,fun _ _ _ _ _ _ _ _ _ h => h⟩
  · rintro ⟨M,h⟩
    have H := h 0 ⟨le_rfl,zero_le_one⟩ (|M|+1) (mem_Ici.mpr (by positivity))
    linarith [le_abs_self M,le_abs_self (|M|+1)]

variable {l : Filter ℝ} [l.NeBot]

lemma majorant (s : OrdConnected T) (i : a ∈ T) (m : T ∈ l)
    (u : ∀ x ∈ E, LocalUC (f x) T) (v : LocalUC B T) (k : ∀ x ∈ E, ∀ t ∈ T, |f x t| ≤ B t)
    (h : Converges l (area B a)) :
    ∃ F, (∀ x ∈ E, Tendsto (area (f x) a) l (𝓝 (F x))) ∧ CommonLimit l (p230_l25 f a) F E := by
  choose! F w using fun x j => dominated s (u x j) v i m (k x j) h
  refine ⟨F,w,fun e p => ?_⟩
  obtain ⟨S,z,r⟩ := smallIff.mpr h e p
  filter_upwards [m,z] with M q t
  intro x j
  apply le_of_tendsto (((w x j).sub_const (area (f x) a M)).abs)
  filter_upwards [m,z] with N n y using
    (p197_l19 s (u x j) v i n q (k x j)).trans (r N y M t).le

theorem theorem_6_5_16 (u : Joint f E (Ici a)) (v : LocalUC B (Ici a))
    (k : ∀ x ∈ E, ∀ t ≥ a, |f x t| ≤ B t) (h : AtRight B a) :
    ∃ F, (∀ x ∈ E, Upper (f x) a (F x)) ∧ definition_6_5_14 f F E a ∧ UC F E := by
  obtain ⟨F,t,r⟩ := majorant ordConnected_Ici (mem_Ici.mpr le_rfl) (Ici_mem_atTop a)
    (fun x j _ n _ y => restrictUC (slice u j) (ordConnected_Ici.out n y)) v k h
  refine ⟨F,t,p232_l12.mpr r,theorem_6_5_15 ?_ (p232_l12.mpr r)⟩
  intro M o e p
  obtain ⟨d,q,w⟩ := u e p
  exact ⟨d,q,fun x j y r t z s m => w x j y r t z.1 s m.1⟩

abbrev exercise_6_5_5 := @theorem_6_5_16

theorem theorem_6_5_17 (r : ℝ → ℝ → ℝ → ℝ) (u : ∀ x ∈ E, ∀ y ∈ E, UC (r x y) (Ici a))
    (v : LocalUC B (Ici a)) (k : ∀ x ∈ E, ∀ y ∈ E, ∀ t ≥ a, |r x y t| ≤ B t) (h : AtRight B a)
    (w : ∀ M ≥ a, ∀ e > 0, ∃ d > 0, ∀ x ∈ E, ∀ y ∈ E, |y-x| < d → ∀ t ∈ Icc a M, |r x y t| ≤ e) :
    ∃ R : ℝ → ℝ → ℝ, (∀ x ∈ E, ∀ y ∈ E, Upper (r x y) a (R x y)) ∧
      ∀ e > 0, ∃ d > 0, ∀ x ∈ E, ∀ y ∈ E, |y-x| < d → |R x y| ≤ e := by
  have U (x) (i : x ∈ E) (y) (j : y ∈ E) : LocalUC (r x y) (Ici a) :=
    fun _ n _ m => restrictUC (u x i y j) (ordConnected_Ici.out n m)
  choose! R L using fun x i y j => dominated ordConnected_Ici (U x i y j) v (mem_Ici.mpr le_rfl) (Ici_mem_atTop a) (k x i y j) h
  refine ⟨R,L,fun e p => ?_⟩
  obtain ⟨S,z,m⟩ := smallIff.mpr h _ (half_pos p)
  obtain ⟨M,o,t⟩ := ((eventually_ge_atTop a).and (show ∀ᶠ x in atTop, x ∈ S from z)).exists
  obtain ⟨d,q,A⟩ := w M o _ (budget (half_pos p) o).1
  refine ⟨d,q,fun x i y j n => ?_⟩
  have D := (areaBound o (ucCont (U x i y j (mem_Ici.mpr le_rfl) o)) (A x i y j n)).trans (budget (half_pos p) o).2
  apply le_of_tendsto (L x i y j).abs
  filter_upwards [Ici_mem_atTop a,z] with N b l
  have K := (p197_l19 ordConnected_Ici (U x i y j) v (mem_Ici.mpr le_rfl) b o (k x i y j)).trans (m N l M t).le
  have T := abs_sub_le (area (r x y) a N) (area (r x y) a M) 0
  simp only [sub_zero] at T; linarith

lemma commonDerivative (s : OrdConnected E) (u : ∀ᶠ M in l, UD (f M) (g M) E)
    (w : ∀ x ∈ E, Tendsto (fun M => f M x) l (𝓝 (F x))) (h : CommonLimit l g G E) : UD F G E := by
  have A := commonUC (u.mono fun _ t => proposition_6_1_11 t) h
  intro e p
  have P : 0 < e/3 := by positivity
  obtain ⟨d,q,k⟩ := A _ P
  refine ⟨d,q,fun x i y j n m => ?_⟩
  have t := ((((w y j).sub (w x i)).div_const (y-x)).sub_const (G x)).abs
  apply le_of_tendsto t
  filter_upwards [u,h _ P] with M D L
  have C := meshSlope (a := G x-2*(e/3)) (b := G x+2*(e/3)) s D i j n (by
    intro z r
    have b := s.uIcc_subset i j r
    have l := k z b x i (by
      rcases mem_uIcc.mp r with t|t <;> exact abs_lt.mpr
        ⟨by linarith [t.1,t.2,(abs_lt.mp m).1],by linarith [t.1,t.2,(abs_lt.mp m).2]⟩)
    exact ⟨by linarith [(abs_le.mp l).1,(abs_le.mp (L z b)).2],
      by linarith [(abs_le.mp l).2,(abs_le.mp (L z b)).1]⟩)
  change |dq (f M) x y-G x| ≤ e
  exact abs_le.mpr ⟨by linarith [C.1],by linarith [C.2]⟩

theorem proposition_6_5_18_counterexample :
    (∀ M : ℝ, Joint (fun _ _ => 1) (Icc 0 1) (Icc 0 M)) ∧
    PartialD (fun _ _ => 1) (fun _ _ => 0) (Icc 0 1) (Ici 0) ∧
    Joint (fun _ _ => 0) (Icc 0 1) (Ici 0) ∧ AtRight (fun _ => 0) 0 ∧ ¬ AtRight (fun _ => 1) 0 := by
  refine ⟨fun _ e p => ⟨1,one_pos,by intros; simpa⟩,fun _ _ =>
    restrictD (exercise_6_1_1_a _) (subset_univ _),fun e p => ⟨1,one_pos,by intros; simpa⟩,
    ⟨0,by change Tendsto (fun t : ℝ => area (fun _ => 0) 0 t) _ _; simpa only [areaConst,zero_mul] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))⟩,?_⟩
  rintro ⟨L,t⟩
  apply not_tendsto_atTop_of_tendsto_nhds t
  change Tendsto (fun t : ℝ => area (fun _ => 1) 0 t) atTop atTop
  simpa only [areaConst,sub_zero,one_mul,id_eq,Function.id_def] using (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)

theorem proposition_6_5_18_corrected (s : OrdConnected E) (u : ∀ M ≥ a, Joint f E (Icc a M))
    (v : PartialD f g E (Ici a)) (w : ∀ M ≥ a, Joint g E (Icc a M))
    (b : LocalUC B (Ici a)) (k : ∀ x ∈ E, ∀ t ≥ a, |g x t| ≤ B t) (h : AtRight B a)
    (z : ∀ x ∈ E, Upper (f x) a (F x)) : ∃ G, (∀ x ∈ E, Upper (g x) a (G x)) ∧ UD F G E := by
  obtain ⟨G,L,H⟩ := majorant ordConnected_Ici (mem_Ici.mpr le_rfl) (Ici_mem_atTop a)
    (fun x i _ j M m => restrictUC (slice (w M m) i) (Icc_subset_Icc_left j)) b k h
  exact ⟨G,L,commonDerivative (f := p230_l25 f a) s ((eventually_ge_atTop a).mono fun M o =>
    theorem_6_5_12 o s (fun _ i => slice (u M o) i) (fun _ i => v _ i.1) (w M o)) z H⟩

theorem exercise_6_5_8 (o : a < b) (u : ∀ x ∈ E, LocalUC (f x) (Ico a b)) (v : LocalUC B (Ico a b))
    (k : ∀ x ∈ E, ∀ t ∈ Ico a b, |f x t| ≤ B t) (h : Converges (𝓝[<] b) (area B a)) :
    ∃ F, (∀ x ∈ E, Tendsto (area (f x) a) (𝓝[<] b) (𝓝 (F x))) ∧
      CommonLimit (𝓝[<] b) (p230_l25 f a) F E :=
  majorant ordConnected_Ico ⟨le_rfl,o⟩ (Ico_mem_nhdsLT o) u v k h

theorem exercise_6_5_8_vanishing (o : a < b) (r : ℝ → ℝ → ℝ → ℝ)
    (u : ∀ x ∈ E, ∀ y ∈ E, LocalUC (r x y) (Ico a b))
    (v : LocalUC B (Ico a b)) (k : ∀ x ∈ E, ∀ y ∈ E, ∀ t ∈ Ico a b, |r x y t| ≤ B t)
    (h : Converges (𝓝[<] b) (area B a))
    (w : ∀ e > 0, ∃ d > 0, ∀ x ∈ E, ∀ y ∈ E, |y-x| < d → ∀ t ∈ Ico a b, |r x y t| ≤ e) :
    ∃ R : ℝ → ℝ → ℝ, (∀ x ∈ E, ∀ y ∈ E, Tendsto (area (r x y) a) (𝓝[<] b) (𝓝 (R x y))) ∧
      ∀ e > 0, ∃ d > 0, ∀ x ∈ E, ∀ y ∈ E, |y-x| < d → |R x y| ≤ e := by
  choose! R L using fun x i y j => dominated ordConnected_Ico (u x i y j) v
    ⟨le_rfl,o⟩ (Ico_mem_nhdsLT o) (k x i y j) h
  refine ⟨R,L,fun e p => ?_⟩
  obtain ⟨d,q,W⟩ := w _ (budget p o.le).1
  refine ⟨d,q,fun x i y j t => le_of_tendsto (L x i y j).abs ?_⟩
  filter_upwards [Ico_mem_nhdsLT o] with M m
  exact (areaBound m.1 (ucCont (u x i y j ⟨le_rfl,o⟩ m))
    (fun z l => W x i y j t z ⟨l.1,l.2.trans_lt m.2⟩)).trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right m.2.le a) (budget p o.le).1.le).trans (budget p o.le).2)

theorem exercise_6_5_9 (o : a < b) (s : OrdConnected E)
    (u : ∀ M ∈ Ico a b, Joint f E (Icc a M)) (v : PartialD f g E (Ico a b))
    (w : ∀ M ∈ Ico a b, Joint g E (Icc a M)) (t : LocalUC B (Ico a b))
    (k : ∀ x ∈ E, ∀ t ∈ Ico a b, |g x t| ≤ B t) (h : Converges (𝓝[<] b) (area B a))
    (z : ∀ x ∈ E, Tendsto (area (f x) a) (𝓝[<] b) (𝓝 (F x))) :
    ∃ G, (∀ x ∈ E, Tendsto (area (g x) a) (𝓝[<] b) (𝓝 (G x))) ∧ UD F G E := by
  obtain ⟨G,L,H⟩ := exercise_6_5_8 o
    (fun x i _ j M m => restrictUC (slice (w M m) i) (Icc_subset_Icc_left j.1)) t k h
  refine ⟨G,L,commonDerivative (f := p230_l25 f a) s ?_ z H⟩
  filter_upwards [Ico_mem_nhdsLT o] with M r using theorem_6_5_12 r.1 s
    (fun _ i => slice (u M r) i) (fun _ i => v _ ⟨i.1,i.2.trans_lt r.2⟩) (w M r)

abbrev JointUniformContinuity := @definition_6_5_9
abbrev SeparateNotJoint := @p230_l53
abbrev UniformParameterIntegral := @proposition_6_5_10
abbrev UniformPartialDerivative := @definition_6_5_11
abbrev CommonPartialRadius := @p231_l51
abbrev IntegralPartialDerivative := @theorem_6_5_12
abbrev RectangleFubini := @corollary_6_5_13
abbrev RectangleExercise := @exercise_6_5_4
abbrev CommonCutoff := @definition_6_5_14
abbrev CutoffFilter := @p232_l12
abbrev UniformTailContinuity := @theorem_6_5_15
abbrev UnboundedUniformStrip := @p232_l70
abbrev DominatedConvergenceOne := @theorem_6_5_16
abbrev UniformDominationExercise := @exercise_6_5_5
abbrev DominatedConvergenceTwo := @theorem_6_5_17
abbrev ConstantDivergentFamily := @proposition_6_5_18_counterexample
abbrev ImproperPartialDerivative := @proposition_6_5_18_corrected
abbrev FiniteEndpointDomination := @exercise_6_5_8
abbrev FiniteEndpointPartialDerivative := @exercise_6_5_9

abbrev FiniteEndpointVanishing := @exercise_6_5_8_vanishing

end
end Bridger.RealAnalysisConstructive.Chapter06
