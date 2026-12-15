import Bridger.RealAnalysisConstructive.Chapter04.Density

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter Chapter01 Chapter02 Chapter03
open scoped Topology

variable {S T : Set ℝ} {f F G D : ℝ → ℝ} {x y e d : ℝ}

def p167_l09 (f : ℝ → ℝ) (S : Set ℝ) (D : ℝ → ℝ) (x : ℝ) : Set Panel :=
  {I | ∃ e > 0, ∃ s ∈ S, |s-x| < D e ∧ I = (f s-e,f s+e)}
abbrev boxesAt := p167_l09
def Scale (f : ℝ → ℝ) (S : Set ℝ) (D : ℝ → ℝ) := ∀ e > 0, Radius f S e (D e)

theorem p167_l10 (h : DenseIn S T) (m : Scale f S D) (i : x ∈ T) :
    Fine (boxesAt f S D x) := by
  intro e p
  have q : 0 < e/3 := by linarith
  obtain ⟨s,j,k⟩ := near h x i _ (m _ q).1
  exact ⟨_,⟨_,q,s,j,k,rfl⟩,show f s+e/3-(f s-e/3) < e by linarith⟩

theorem p167_l12 (h : DenseIn S T) (m : Scale f S D) (i : x ∈ T) :
    Coherent (boxesAt f S D x) := by
  rintro _ ⟨a,p,s,j,u,rfl⟩ _ ⟨b,q,t,k,v,rfl⟩
  obtain ⟨z,l,w⟩ := near h x i _ (lt_min (sub_pos.mpr u) (sub_pos.mpr v))
  obtain ⟨c,r⟩ := lt_min_iff.mp w
  have aux (s : ℝ) : |s-z| ≤ |s-x|+|z-x| := by
    rw [abs_sub_comm z]; exact abs_sub_le _ _ _
  have y := (m a p).2 _ j _ l (by linarith [aux s])
  have z' := (m b q).2 _ k _ l (by linarith [aux t])
  change f s-a ≤ f t+b
  linarith [(abs_le.mp y).2,(abs_le.mp z').1]

def p167_l24 (h : DenseIn S T) (m : Scale f S D) (i : x ∈ T) : Number :=
  complete _ (p167_l10 h m i) (p167_l12 h m i)

theorem p167_l25 (h : DenseIn S T) (m : Scale f S D) (i : x ∈ S) :
    val (p167_l24 h m (h.1 i)) = f x := by
  apply Common.value
  rintro _ ⟨e,p,s,j,k,rfl⟩
  have w := abs_le.mp ((m e p).2 _ j _ i k)
  exact ⟨show f s-e ≤ f x by linarith,show f x ≤ f s+e by linarith⟩

def Approaches (f : ℝ → ℝ) (S : Set ℝ) (x y : ℝ) :=
  ∀ r > 0, ∀ e > 0, ∃ s ∈ S, |s-x| < r ∧ |f s-y| ≤ e

theorem p167_l33 (h : DenseIn S T) (m : Scale f S D) (i : x ∈ T) :
    Approaches f S x (val (p167_l24 h m i)) := by
  intro r u e v
  obtain ⟨s,j,k⟩ := near h x i _ (lt_min u (m e v).1)
  obtain ⟨a,b⟩ := lt_min_iff.mp k
  have z := commonValue (p167_l10 h m i) (p167_l12 h m i) _ ⟨e,v,s,j,b,rfl⟩
  change f s-e ≤ val (p167_l24 h m i) ∧ val (p167_l24 h m i) ≤ f s+e at z
  exact ⟨s,j,a,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem p167_l31 (r : Radius f S e d) (u : ∀ x ∈ T, Approaches f S x (F x))
    (i : x ∈ T) (j : y ∈ T) (k : |x-y| < d) {μ : ℝ} (p : 0 < μ) :
    |F x-F y| ≤ e+μ := by
  let σ := min (d-|x-y|) (μ/2)
  have q : 0 < σ := lt_min (sub_pos.mpr k) (half_pos p)
  obtain ⟨s,a,b,c⟩ := u x i _ (half_pos q) _ (half_pos q)
  obtain ⟨t,l,m,n⟩ := u y j _ (half_pos q) _ (half_pos q)
  have w : |s-t| < d := by
    rw [abs_sub_comm t] at m
    linarith [abs_sub_le s x t,abs_sub_le x y t,show σ ≤ d-|x-y| from min_le_left _ _]
  have z := r.2 _ a _ l w
  rw [abs_sub_comm] at c
  linarith [abs_sub_le (F x) (f s) (F y),abs_sub_le (f s) (f t) (F y),
    show σ ≤ μ/2 from min_le_right _ _]

theorem p167_l68 (h : |x-y| < d) {s t σ : ℝ} (u : |s-x| < σ/2)
    (v : |t-y| < σ/2) (w : σ ≤ d-|x-y|) : |s-t| < d := by
  rw [abs_sub_comm] at v
  linarith [abs_sub_le s x t,abs_sub_le x y t]

theorem p168_l03 (r : Radius f S e d) (u : ∀ x ∈ T, Approaches f S x (F x)) :
    Radius F T e d := by
  refine ⟨r.1,fun x i y j t => ?_⟩
  by_contra! k
  linarith [p167_l31 r u i j t (half_pos (sub_pos.mpr k))]

theorem p168_l04 (h : DenseIn S T) (u : UC F T) (v : UC G T) (a : EqOn F G S) :
    EqOn F G T := by
  intro x i
  by_contra t
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr t))
  obtain ⟨d,q,r⟩ := remark_4_1_5 u p
  obtain ⟨b,c,k⟩ := remark_4_1_5 v p
  obtain ⟨s,j,l⟩ := near h _ i _ (lt_min q c)
  obtain ⟨m,n⟩ := lt_min_iff.mp l
  have w := r s (h.1 j) x i m
  rw [abs_sub_comm,a j] at w
  linarith [abs_sub_le (F x) (G s) (G x),k s (h.1 j) x i n]

def Extension (f : ℝ → ℝ) (S T : Set ℝ) :=
  ∃ F : ℝ → ℝ, UC F T ∧ EqOn F f S ∧
    (∀ e d, Radius f S e d → Radius F T e d) ∧
    ∀ G, UC G T → EqOn G f S → EqOn G F T

lemma assemble (h : DenseIn S T) (k : UC f S) (a : EqOn F f S)
    (u : ∀ x ∈ T, Approaches f S x (F x)) : Extension f S T := by
  have v : UC F T := by
    intro e p
    obtain ⟨_,r⟩ := k e p
    exact ⟨_,p168_l03 r u⟩
  exact ⟨F,v,a,fun _ _ r => p168_l03 r u,fun _ w z => p168_l04 h w v (z.trans a.symm)⟩

theorem theorem_4_2_11 (k : UC f S) (h : DenseIn S T) : Extension f S T := by
  have continuous := k
  choose! D m using k
  have point (x : ℝ) (i : x ∈ T) :
      ∃ Y : Number, Approaches f S x (val Y) ∧ (x ∈ S → val Y = f x) :=
    ⟨p167_l24 h m i,p167_l33 h m i,fun j => p167_l25 h m j⟩
  have : Nonempty Number := ⟨0⟩
  choose! Y u using point
  exact assemble (F := fun x => val (Y x)) h continuous (fun _ j => (u _ (h.1 j)).2 j)
    (fun _ i => (u _ i).1)

def SeqValue (f : ℝ → ℝ) (S : Set ℝ) (x y : ℝ) :=
  ∃ s : SeqR, (∀ n, s n ∈ S) ∧ Lim s x ∧ Lim (f ∘ s) y

theorem exercise_4_2_1 (k : UC f S) (h : DenseIn S T) :
    ∃ F : ℝ → ℝ, ∀ x ∈ T, SeqValue f S x (F x) := by
  have point (x) (i : x ∈ T) : ∃ y, SeqValue f S x y := by
    obtain ⟨s,j,l⟩ := proposition_4_2_8_12 h x i
    obtain ⟨Y,u,_⟩ := proposition_4_2_1_2 k j l
    exact ⟨_,s,j,l,u⟩
  choose! F w using point
  exact ⟨F,w⟩

theorem exercise_4_2_1_a (k : UC f S) (w : SeqValue f S x y) :
    (∀ s : SeqR, (∀ n, s n ∈ S) → Lim s x → Lim (f ∘ s) y) ∧ (x ∈ S → y = f x) := by
  obtain ⟨s,i,l,m⟩ := w
  obtain ⟨Y,u,v⟩ := proposition_4_2_1_2 k i l
  refine ⟨fun t j r => ?_,fun z => proposition_4_2_1_3 k i l z m⟩
  rw [tendsto_nhds_unique m u]
  exact v.comp (tendsto_nhdsWithin_iff.mpr ⟨r,Eventually.of_forall j⟩)

lemma seqApproaches (w : SeqValue f S x y) : Approaches f S x y := by
  obtain ⟨s,i,l,m⟩ := w
  intro d q e p
  obtain ⟨n,u,v⟩ := ((Metric.tendsto_nhds.mp l d q).and (Metric.tendsto_nhds.mp m e p)).exists
  rw [Real.dist_eq] at u v
  exact ⟨s n,i n,u,v.le⟩

theorem exercise_4_2_1_b (k : UC f S) (w : ∀ x ∈ T, SeqValue f S x (F x)) :
    UC F T ∧ ∀ e d, Radius f S e d → Radius F T e d := by
  have v : ∀ e d, Radius f S e d → Radius F T e d :=
    fun _ _ r => p168_l03 r (fun _ i => seqApproaches (w _ i))
  exact ⟨fun e p => (k e p).imp (v e),v⟩

theorem exercise_4_2_1_c (h : DenseIn S T) (w : ∀ x ∈ T, SeqValue f S x (F x))
    (u : UC G T) (v : EqOn G f S) : EqOn G F T := by
  intro x i
  obtain ⟨s,j,l,m⟩ := w x i
  exact (proposition_4_2_1_3 u (fun n => h.1 (j n)) l i
    (show Lim (G ∘ s) (F x) by rwa [show G ∘ s = f ∘ s from funext (fun n => v (j n))])).symm

theorem p168_l20 (k : UC f S) (h : DenseIn S T) : Extension f S T := by
  obtain ⟨F,w⟩ := exercise_4_2_1 k h
  obtain ⟨u,v⟩ := exercise_4_2_1_b k w
  exact ⟨F,u,fun _ i => (exercise_4_2_1_a k (w _ (h.1 i))).2 i,v,
    fun _ => exercise_4_2_1_c h w⟩

theorem corollary_4_2_12 {a b : ℚ} (k : UC f (rationals a b)) :
    Extension f (rationals a b) (Icc a b) := theorem_4_2_11 k (example_4_2_10_interval a b)
theorem corollary_4_2_13_open {a b : ℝ} (p : a < b) (k : UC f (Ioo a b)) :
    Extension f (Ioo a b) (Icc a b) := theorem_4_2_11 k (example_4_2_10_open p)
theorem corollary_4_2_13_left {a b : ℝ} (p : a < b) (k : UC f (Ioc a b)) :
    Extension f (Ioc a b) (Icc a b) := theorem_4_2_11 k (example_4_2_10_left p)
theorem corollary_4_2_13_right {a b : ℝ} (p : a < b) (k : UC f (Ico a b)) :
    Extension f (Ico a b) (Icc a b) := theorem_4_2_11 k (example_4_2_10_right p)
theorem corollary_4_2_16_corrected {a b : ℝ} (p : a < b) {c : List ℝ}
    (k : UC f (Punctured a b c)) : Extension f (Punctured a b c) (Icc a b) :=
  theorem_4_2_11 k (exercise_4_2_2 p c)
theorem corollary_4_2_16_counterexample : UC f ∅ ∧ ¬ Extension f ∅ (Icc 0 0) := by
  refine ⟨fun e p => ⟨1,one_pos,by simp⟩,?_⟩
  rintro ⟨F,_,_,_,k⟩
  have z (c : ℝ) : c = F 0 := k _ (constantUC c _) (by simp [EqOn]) ⟨le_rfl,le_rfl⟩
  exact zero_ne_one ((z 0).trans (z 1).symm)

abbrev ExtensionPanels := @p167_l09
abbrev ExtensionFineness := @p167_l10
abbrev CommonDenseSample := @p167_l12
abbrev CompletedValue := @p167_l24
abbrev AgreesOnSource := @p167_l25
abbrev SimultaneousPrecision := @p167_l33
abbrev ExtensionSlack := @p167_l31
abbrev StrictSampleDistance := @p167_l68
abbrev PreserveEveryRadius := @p168_l03
abbrev ExtensionUniqueness := @p168_l04
abbrev UniformExtension := @theorem_4_2_11
abbrev ConstructBySequences := @exercise_4_2_1
abbrev SamplingIndependence := @exercise_4_2_1_a
abbrev SequentialRadius := @exercise_4_2_1_b
abbrev SequentialUniqueness := @exercise_4_2_1_c
abbrev SequentialExtension := @p168_l20
abbrev ExtendRationalInterval := @corollary_4_2_12
abbrev ExtendOpen := @corollary_4_2_13_open
abbrev ExtendMissingLeft := @corollary_4_2_13_left
abbrev ExtendMissingRight := @corollary_4_2_13_right
abbrev ExtendFiniteHoles := @corollary_4_2_16_corrected
abbrev NoSingletonUniqueness := @corollary_4_2_16_counterexample
end
end Bridger.RealAnalysisConstructive.Chapter04
