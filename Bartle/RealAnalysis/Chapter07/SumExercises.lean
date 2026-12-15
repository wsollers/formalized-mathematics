import Bartle.RealAnalysis.Chapter07.Steps
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology
open scoped Classical
variable {a b c d u v x L K : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

abbrev firstCuts : Panels := [⟨0,1,0⟩,⟨1,2,1⟩,⟨2,4,2⟩]
abbrev nextCuts : Panels := [⟨0,2,0⟩,⟨2,3,2⟩,⟨3,4,3⟩]

theorem exercise_7_1_1_a : mesh firstCuts = 2 := by norm_num [mesh,firstCuts]
theorem exercise_7_1_1_b : mesh nextCuts = 2 := by norm_num [mesh,nextCuts]
theorem exercise_7_1_1_c :
    mesh [⟨0,1,0⟩,⟨1,1.5,1⟩,⟨1.5,2,2⟩,⟨2,3.4,2⟩,⟨3.4,4,4⟩] = 1.4 := by norm_num [mesh]
theorem exercise_7_1_1_d :
    mesh [⟨0,0.5,0⟩,⟨0.5,2.5,1⟩,⟨2.5,3.5,3⟩,⟨3.5,4,4⟩] = 2 := by norm_num [mesh]
theorem p207_l11 : firstCuts.map Panel.r ≠ nextCuts.map Panel.r ∧ mesh firstCuts = mesh nextCuts :=
  ⟨by norm_num [firstCuts,nextCuts],exercise_7_1_1_a.trans exercise_7_1_1_b.symm⟩

theorem exercise_7_1_2_a : S (fun x => x^2) firstCuts = 9 := by norm_num [S,firstCuts]
theorem exercise_7_1_2_b : S (fun x => x^2) (retag Panel.r firstCuts) = 37 := by norm_num [S,retag,firstCuts]
theorem exercise_7_1_2_c : S (fun x => x^2) nextCuts = 13 := by norm_num [S,nextCuts]
theorem exercise_7_1_2_d : S (fun x => x^2) (retag Panel.r nextCuts) = 33 := by norm_num [S,retag,nextCuts]

theorem exercise_7_1_3 : R f a b ↔
    ∃ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ P, Chain a b P → mesh P ≤ δ → |S f P-L| ≤ ε := by
  apply exists_congr; intro y
  constructor <;> intro h ε he
  · obtain ⟨d,hd,H⟩ := h ε he
    exact ⟨d/2,by positivity,fun P p m => (H P p (by linarith)).le⟩
  obtain ⟨d,hd,H⟩ := h (ε/2) (by positivity)
  exact ⟨d,hd,fun P p m => (H P p m.le).trans_lt (by linarith)⟩

theorem exercise_7_1_8 (l : a < b) (h : HasR f a b L) (w : ∀ x ∈ Icc a b, |f x| ≤ K) :
    |L| ≤ K*(b-a) := by
  have A := theorem_7_1_4_c l (example_7_1_3_a (-K) a b) h (fun x hx => (abs_le.mp (w x hx)).1)
  exact abs_le.mpr ⟨by linarith,theorem_7_1_4_c l h (example_7_1_3_a K a b)
    (fun x hx => (abs_le.mp (w x hx)).2)⟩

def Shrinking (a b : ℝ) (T : ℕ → Panels) :=
  (∀ n, Chain a b (T n)) ∧ Tendsto (fun n => mesh (T n)) atTop (𝓝 0)

theorem exercise_7_1_9 (h : HasR f a b L) {T} (t : Shrinking a b T) :
    Tendsto (fun n => S f (T n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d,hd,H⟩ := h ε he
  filter_upwards [t.2.eventually (gt_mem_nhds hd)] with n hn
  exact Real.dist_eq .. ▸ H _ (t.1 n) hn

theorem exercise_7_1_11 (_hf : Bnd f a b) {T W} (p : Shrinking a b T) (q : Shrinking a b W)
    (s : Tendsto (fun n => S f (T n)) atTop (𝓝 L))
    (t : Tendsto (fun n => S f (W n)) atTop (𝓝 K)) (ne : L ≠ K) : ¬ R f a b := by
  rintro ⟨z,h⟩
  exact ne ((tendsto_nhds_unique s (exercise_7_1_9 h p)).trans
    (tendsto_nhds_unique t (exercise_7_1_9 h q)).symm)

theorem uniformCells (h : 0 < d) {n : ℕ} (hn : 0 < n) :
    ∃ P, Chain a (a+n*d) P ∧ mesh P = d ∧ ∀ I ∈ P, I.r-I.l = d := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨[⟨a,a+1*d,a⟩],?_,?_,?_⟩
    · norm_num; exact .single (by linarith) (by simp [h.le])
    · simp [mesh,max_eq_left h.le]
    simp
  | succ n _ ih =>
    obtain ⟨P,p,m,A⟩ := ih
    let c := a+n*d
    have l : c < a+(↑(n+1 : ℕ):ℝ)*d := by unfold c; push_cast; linarith
    refine ⟨_,.join p (.single l (left_mem_Icc.mpr l.le)),?_,?_⟩
    · rw [mappend,m]; simp [mesh,c,add_mul,max_eq_left h.le]
    simpa [c,add_mul,or_imp,forall_and] using A

abbrev dirichlet := splitRat (fun _ => 1) (fun _ => 0)
abbrev unboundedTrace := splitRat (fun _ => 0) (fun x => 1/x)

theorem denseTags (p : Chain a b P) (D : ℝ → Prop) (h : ∀ u v, u < v → ∃ t ∈ Icc u v, D t) :
    ∃ Q, Chain a b Q ∧ mesh Q = mesh P ∧ Q.map Panel.r = P.map Panel.r ∧ ∀ I ∈ Q, D I.tag := by
  choose! T H using fun I i => h I.l I.r (panelIn p I i).1
  obtain ⟨r,m⟩ := retagged p T (fun _ i => (H _ i).1)
  exact ⟨_,r,m,by simp [retag,Function.comp_def],by
    simp only [retag,List.forall_mem_map]; exact fun I i => (H I i).2⟩

theorem rationalTags (u v : ℝ) (h : u < v) : ∃ t ∈ Icc u v, ¬ Irrational t := by
  obtain ⟨q,l,r⟩ := exists_rat_btwn h
  exact ⟨q,⟨l.le,r.le⟩,fun z => z ⟨q,rfl⟩⟩

theorem irrationalTags (u v : ℝ) (h : u < v) : ∃ t ∈ Icc u v, Irrational t := by
  obtain ⟨t,i,l,r⟩ := Chapter02.corollary_2_4_9 u v h
  exact ⟨t,⟨l.le,r.le⟩,i⟩

theorem sumTags (p : Chain a b P) (h : ∀ I ∈ P, f I.tag = c) : S f P = c*(b-a) := by
  rw [← sConst p c]
  exact le_antisymm (sMono p fun _ i => (h _ i).le) (sMono p fun _ i => (h _ i).ge)

theorem hint_7_1_12 (n : ℕ) :
    ∃ P Q, Chain 0 1 P ∧ Chain 0 1 Q ∧ mesh P = 1/(n+1:ℝ) ∧ mesh Q = mesh P ∧
      Q.map Panel.r = P.map Panel.r ∧ (∀ I ∈ P, ¬ Irrational I.tag) ∧
      (∀ I ∈ Q, Irrational I.tag) ∧ S dirichlet P = 1 ∧ S dirichlet Q = 0 := by
  obtain ⟨T,t,m,_⟩ := uniformCells (a := 0) (d := 1/(n+1:ℝ)) (by positivity) (Nat.succ_pos n)
  rw [show (0:ℝ)+↑(n+1:ℕ)*(1/(n+1:ℝ)) = 1 by push_cast; field_simp; norm_num] at t
  obtain ⟨P,p,M,r,H⟩ := denseTags t _ rationalTags
  obtain ⟨Q,q,N,s,G⟩ := denseTags t _ irrationalTags
  exact ⟨P,Q,p,q,M.trans m,N.trans M.symm,s.trans r.symm,H,G,
    by simpa using sumTags (f := dirichlet) (c := 1) p (fun _ i => if_neg (H _ i)),
    by simpa using sumTags (f := dirichlet) (c := 0) q (fun _ i => if_pos (G _ i))⟩

theorem exercise_7_1_12 : ¬ R dirichlet 0 1 := by
  choose P Q p q m n _ _ _ H G using hint_7_1_12
  refine exercise_7_1_11 ⟨1,zero_lt_one,by intro x _; unfold dirichlet splitRat; split <;> norm_num⟩
    (L := 1) (K := 0) (T := P) (W := Q) ⟨p,?_⟩ ⟨q,?_⟩ ?_ ?_ one_ne_zero
  · simpa only [m] using tendsto_one_div_add_atTop_nhds_zero_nat
  · simpa only [n,m] using tendsto_one_div_add_atTop_nhds_zero_nat
  · simp [H,tendsto_const_nhds]
  simp [G,tendsto_const_nhds]

theorem exercise_7_1_10 : ¬ R unboundedTrace 0 1 ∧
    ∃ T, Shrinking 0 1 T ∧ Tendsto (fun n => S unboundedTrace (T n)) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨M,hM,B⟩ := theorem_7_1_5 zero_lt_one h
    obtain ⟨z,i,l,r⟩ := Chapter02.corollary_2_4_9 0 (1/(M+1)) (by positivity)
    have k := (lt_div_iff₀ (by positivity)).mp r
    have u := B z ⟨l.le,by nlinarith⟩
    rw [unboundedTrace,splitRat,if_pos i,abs_of_pos (by positivity),div_le_iff₀ l] at u
    nlinarith
  choose P Q p q m n _ H _ _ _ using hint_7_1_12
  refine ⟨P,⟨p,by simpa only [m] using tendsto_one_div_add_atTop_nhds_zero_nat⟩,?_⟩
  have E (k) := sumTags (f := unboundedTrace) (c := 0) (p k) (fun _ i => if_neg (H k _ i))
  simp [E,tendsto_const_nhds]

def translate (c : ℝ) (P : Panels) := P.map (fun I => (⟨I.l+c,I.r+c,I.tag+c⟩ : Panel))

theorem hint_7_1_18 (p : Chain a b P) (c : ℝ) (f : ℝ → ℝ) :
    Chain (a+c) (b+c) (translate c P) ∧ mesh (translate c P) = mesh P ∧
    S (fun x => f (x-c)) (translate c P) = S f P := by
  induction p with
  | single l h =>
    exact ⟨.single (by linarith) ⟨by linarith [h.1],by linarith [h.2]⟩,
      by simp [translate,mesh],by simp [translate]⟩
  | join _ _ L R =>
    simp only [translate,List.map_append,sAppend,mappend] at *
    exact ⟨.join L.1 R.1,by rw [L.2.1,R.2.1],by rw [L.2.2,R.2.2]⟩

theorem exercise_7_1_18 (h : HasR f a b L) (c : ℝ) : HasR (fun x => f (x-c)) (a+c) (b+c) L := by
  intro ε he
  obtain ⟨d,hd,D⟩ := h ε he
  refine ⟨d,hd,fun P p m => ?_⟩
  obtain ⟨q,M,E⟩ := hint_7_1_18 p (-c) (fun x => f (x-c))
  simp only [sub_neg_eq_add,add_sub_cancel_right,add_neg_cancel_right] at q E
  rw [← E]; exact D _ q (M ▸ m)

abbrev SameMeshDifferentCuts := @p207_l11
abbrev FirstMesh := @exercise_7_1_1_a
abbrev SecondMesh := @exercise_7_1_1_b
abbrev ThirdMesh := @exercise_7_1_1_c
abbrev FourthMesh := @exercise_7_1_1_d
abbrev FirstLeftSquares := @exercise_7_1_2_a
abbrev FirstRightSquares := @exercise_7_1_2_b
abbrev SecondLeftSquares := @exercise_7_1_2_c
abbrev SecondRightSquares := @exercise_7_1_2_d
abbrev ClosedErrorTest := @exercise_7_1_3
abbrev IntegralBound := @exercise_7_1_8
abbrev VanishingMeshLimit := @exercise_7_1_9
abbrev RationalTagsMislead := @exercise_7_1_10
abbrev ConflictingSumLimits := @exercise_7_1_11
abbrev DirichletIntegralFailure := @exercise_7_1_12
abbrev TranslateIntegral := @exercise_7_1_18
abbrev DenseTagConflict := @hint_7_1_12
abbrev ShiftPanels := @hint_7_1_18

end
end Bartle.RealAnalysis.Chapter07
