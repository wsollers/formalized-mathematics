import Bartle.RealAnalysis.Chapter07.Sums

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter05 Set Filter Topology
open scoped Classical
variable {a b c d e u v x L K α : ℝ} {P Q : Panels} {f g : ℝ → ℝ}

theorem hint_7_1_5_a (p : Chain a b P) {I : Panel} (i : I ∈ P)
    (h : I.tag ∈ Icc c d) : c-mesh P ≤ I.l ∧ I.r ≤ d+mesh P := by
  have t := (panelIn p I i).2.1
  constructor <;> linarith [h.1,h.2,t.1,t.2,width i]

theorem exercise_7_1_5_a (p : Chain a b P) {I : Panel} (i : I ∈ P)
    (hx : x ∈ I.span) (h : I.tag ∈ Icc c d) : x ∈ Icc (c-mesh P) (d+mesh P) :=
  ⟨(hint_7_1_5_a p i h).1.trans hx.1,hx.2.trans (hint_7_1_5_a p i h).2⟩

theorem exercise_7_1_5_b (p : Chain a b P) {I : Panel} (i : I ∈ P)
    (hx : x ∈ I.span) (h : x ∈ Icc (c+mesh P) (d-mesh P)) : I.tag ∈ Icc c d := by
  have t := (panelIn p I i).2.1
  constructor <;> linarith [h.1,h.2,hx.1,hx.2,t.1,t.2,width i]

def U (P : Panels) (c d : ℝ) := {x | ∃ I ∈ P, I.tag ∈ Icc c d ∧ x ∈ I.span}

theorem containment (p : Chain a b P) (ac : a ≤ c) (db : d ≤ b) :
    Icc (c+mesh P) (d-mesh P) ⊆ U P c d ∧ U P c d ⊆ Icc (c-mesh P) (d+mesh P) := by
  constructor
  · intro x h
    obtain ⟨I,i,hx⟩ := (p157_l27 p).2 x |>.mp
      ⟨by linarith [h.1,mpos P],by linarith [h.2,mpos P]⟩
    exact ⟨I,i,exercise_7_1_5_b p i hx h,hx⟩
  rintro x ⟨I,i,t,hx⟩
  exact exercise_7_1_5_a p i hx t

theorem exercise_7_1_4_b (p : Chain 0 3 P) :
    Icc (1+mesh P) (2-mesh P) ⊆ U P 1 2 ∧ U P 1 2 ⊆ Icc (1-mesh P) (2+mesh P) :=
  containment p (by norm_num) (by norm_num)

theorem exercise_7_1_4_a (p : Chain 0 3 P) :
    Icc 0 (1-mesh P) ⊆ U P 0 1 ∧ U P 0 1 ⊆ Icc 0 (1+mesh P) := by
  constructor
  · intro x h
    obtain ⟨I,i,hx⟩ := ((p157_l27 p).2 x).mp ⟨h.1,by linarith [h.2,mpos P]⟩
    have t := (panelIn p I i).2.1
    exact ⟨I,i,⟨(tagIn p i).1,by linarith [h.2,t.2,hx.1,width i]⟩,hx⟩
  rintro x ⟨I,i,t,hx⟩
  exact ⟨((panelIn p I i).2.2 hx).1,(exercise_7_1_5_a p i hx t).2⟩

def box (c d : ℝ) (x : ℝ) : ℝ := if x ∈ Icc c d then 1 else 0
def clip (c d x : ℝ) := min d (max c x)

theorem boxBounds (p : Chain a b P) (m : mesh P ≤ e) (he : 0 ≤ e) (cd : c ≤ d) :
    clip (c+e) (d-e) b - clip (c+e) (d-e) a ≤ S (box c d) P ∧
    S (box c d) P ≤ clip (c-e) (d+e) b - clip (c-e) (d+e) a := by
  induction p with
  | single l t =>
    simp only [mesh,max_le_iff,sOne,box,mem_Icc,clip] at *
    split <;> simp only [one_mul,zero_mul] <;> grind
  | join _ _ l r =>
    rw [mappend,max_le_iff] at m
    rw [sAppend]
    exact ⟨by linarith [(l m.1).1,(r m.2).1],by linarith [(l m.1).2,(r m.2).2]⟩

theorem hint_7_1_15 (p : Chain a b P) (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b)
    (ha : 0 < α) (m : mesh P ≤ e) :
    Icc (c+e) (d-e) ⊆ U P c d ∧ U P c d ⊆ Icc (c-e) (d+e) ∧
    |S (fun x => α * box c d x) P - α*(d-c)| ≤ 2*α*e := by
  obtain ⟨A,B⟩ := containment p ac db
  have he := (mpos P).trans m
  refine ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans A,
    B.trans (Icc_subset_Icc (by linarith) (by linarith)),?_⟩
  obtain ⟨l,r⟩ := boxBounds p m he cd
  unfold clip at l r
  have h : |S (box c d) P - (d-c)| ≤ 2*e := by rw [abs_le]; grind
  rw [sScale,← mul_sub,abs_mul,abs_of_pos ha]
  nlinarith

theorem exercise_7_1_15 (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) (ha : 0 < α) :
    HasR (fun x => α*box c d x) a b (α*(d-c)) := by
  intro ε he
  refine ⟨ε/(4*α),by positivity,fun P p m => ?_⟩
  exact ((hint_7_1_15 p ac cd db ha m.le).2.2).trans_lt (by field_simp; linarith)

theorem boxR (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) : HasR (box c d) a b (d-c) := by
  simpa using exercise_7_1_15 ac cd db zero_lt_one

theorem exercise_7_1_7 {ι : Type*} (T : Finset ι) (k V : ι → ℝ) (F : ι → ℝ → ℝ)
    (h : ∀ i ∈ T, HasR (F i) a b (V i)) :
    HasR (fun x => ∑ i ∈ T, k i*F i x) a b (∑ i ∈ T, k i*V i) := by
  induction T using Finset.induction_on with
  | empty => simpa using example_7_1_3_a 0 a b
  | @insert i T ni ih =>
    simp only [Finset.sum_insert ni]
    exact theorem_7_1_4_b (theorem_7_1_4_a (h i (by simp)) _)
      (ih fun j hj => h j (by simp [hj]))

theorem exercise_7_1_13 (h : {x ∈ Icc a b | f x ≠ 0}.Finite) : HasR f a b 0 := by
  let T := h.toFinset
  have H := exercise_7_1_7 T f (fun _ => 0) (fun i => box i i)
    (fun i hi => by
      have z := (h.mem_toFinset.mp hi).1
      simpa using boxR z.1 le_rfl z.2)
  simp only [mul_zero,Finset.sum_const_zero] at H
  apply H.congr
  intro x hx
  by_cases k : f x = 0
  · simp [box,Icc_self,k]
  have hxT : x ∈ T := h.mem_toFinset.mpr ⟨hx,k⟩
  simp [box,Icc_self,hxT]

theorem exercise_7_1_14 (h : HasR g a b L) (w : {x ∈ Icc a b | f x ≠ g x}.Finite) :
    HasR f a b L := by
  have z := exercise_7_1_13 (f := fun x => f x-g x) (a := a) (b := b) (by simpa [sub_eq_zero] using w)
  simpa using theorem_7_1_4_b z h

def jump (x : ℝ) : ℝ := if x ≤ 1 then 2 else 3
theorem figure_7_1_4 : (∀ x ∈ Icc (0:ℝ) 1, jump x = 2) ∧ ∀ x ∈ Ioc (1:ℝ) 3, jump x = 3 :=
  ⟨fun _ h => if_pos h.2,fun _ h => if_neg h.1.not_ge⟩

theorem p209_l31 (p : Chain 0 3 P) (m : mesh P < e) :
    let l := S (fun x => 2*box 0 1 x) P
    let r := S (fun x => 3*(1-box 0 1 x)) P
    S jump P = l+r ∧ 2*(1-e) ≤ l ∧ l ≤ 2*(1+e) ∧ 3*(2-e) ≤ r ∧ r ≤ 3*(2+e) := by
  have he := (mpos P).trans_lt m
  obtain ⟨u,v⟩ := boxBounds p m.le he.le (show (0:ℝ) ≤ 1 by norm_num)
  have Ebox : S (box (-e) 1) P = S (box 0 1) P := by
    unfold S; congr 1; apply List.map_congr_left
    intro I i
    have hn := (tagIn p i).1
    simp [box,hn,show -e ≤ I.tag by linarith]
  have better := (boxBounds p m.le he.le (show -e ≤ (1:ℝ) by linarith)).1
  rw [Ebox] at better
  unfold clip at u v better
  have A : 1-e ≤ S (box 0 1) P ∧ S (box 0 1) P ≤ 1+e := by grind
  have E : S jump P = S (fun x => 2*box 0 1 x + 3*(1-box 0 1 x)) P := by
    unfold S; congr 1; apply List.map_congr_left
    intro I i
    simp [jump,box,(tagIn p i).1]; split <;> norm_num
  dsimp only
  rw [E,sAdd]
  have G : S (fun x => 1-box 0 1 x) P = 3-S (box 0 1) P := by
    simpa [sub_eq_add_neg,sAdd,sScale,sConst p] using
      (show S (fun x => 1+(-1)*box 0 1 x) P = 3-S (box 0 1) P by rw [sAdd,sScale,sConst p]; ring)
  rw [sScale,sScale,G]
  constructor
  · rfl
  all_goals split_ands <;> linarith [A.1,A.2]

theorem example_7_1_3_b : HasR jump 0 3 8 := by
  intro ε h
  refine ⟨ε/10,by positivity,fun P p m => ?_⟩
  obtain ⟨E,A,B,C,D⟩ := p209_l31 p m
  rw [abs_lt]; constructor <;> linarith

theorem exercise_7_1_6_a : HasR (fun x => if x < 1 then 2 else 1) 0 2 3 := by
  have H := theorem_7_1_4_b (example_7_1_3_a 1 0 2) (boxR (c := 0) le_rfl zero_le_one (by norm_num : (1:ℝ) ≤ 2))
  norm_num at H
  apply exercise_7_1_14 H
  apply (finite_singleton 1).subset
  simp [box]; grind

theorem exercise_7_1_6_b : HasR (fun x => if x < 1 then 2 else if x = 1 then 3 else 1) 0 2 3 := by
  apply exercise_7_1_14 exercise_7_1_6_a
  apply (finite_singleton 1).subset
  simp; grind

theorem example_7_1_3_d :
    HasR (fun x => if x ∈ ({1/5,2/5,3/5,4/5} : Set ℝ) then 1 else 0) 0 1 0 := by
  apply exercise_7_1_13
  simp; exact (Set.toFinite ({1/5,2/5,3/5,4/5} : Set ℝ)).subset (by grind)

theorem tails (h : ∀ t > 0, {x ∈ Icc (0:ℝ) 1 | t ≤ |f x|}.Finite) : HasR f 0 1 0 := by
  intro ε he
  let g x := if ε/2 ≤ |f x| then f x else 0
  have G := exercise_7_1_13 (f := g) (a := 0) (b := 1)
    ((h (ε/2) (by positivity)).subset (by simp [g]; grind))
  obtain ⟨d,hd,H⟩ := G (ε/2) (by positivity)
  refine ⟨d,hd,fun P p m => ?_⟩
  have A := sMono (f := fun x => g x+-ε/2) (g := f) p (by
    intro I _; simp [g]; split <;> linarith [neg_le_abs (f I.tag)])
  have B := sMono (f := f) (g := fun x => g x+ε/2) p (by
    intro I _; simp [g]; split <;> linarith [le_abs_self (f I.tag)])
  rw [sAdd,sConst p] at A B
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp (H P p m)]

def spikes (x : ℝ) := if ∃ n : ℕ, 0 < n ∧ x = 1/(n:ℝ) then x else 0

theorem example_7_1_3_e : HasR spikes 0 1 0 := by
  apply tails
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  apply ((finite_Iio N).image fun n : ℕ => 1/(n:ℝ)).subset
  rintro x ⟨hx,hx'⟩
  unfold spikes at hx'
  split at hx'
  · rename_i e
    obtain ⟨n,hn,rfl⟩ := e
    refine ⟨n,?_,rfl⟩
    rw [abs_of_nonneg hx.1,le_div_iff₀ (by positivity)] at hx'
    exact_mod_cast (show (n:ℝ) < N by nlinarith [(div_lt_iff₀ ht).mp hN])
  simp at hx'; linarith

theorem p211_l05_counterexample :
    ∃ P, Chain 0 1 P ∧ mesh P < (1/2:ℝ)/(2*2) ∧
    S spikes P ≠ S (fun x => if 1/2 ≤ spikes x then spikes x else 0) P := by
  let g x := if 1/2 ≤ spikes x then spikes x else 0
  obtain ⟨P,p,m⟩ := small (show (1/10:ℝ) < 1 by norm_num) (show (0:ℝ) < 1/8 by norm_num)
  have H : S g P ≤ S spikes P := sMono p (by
    intro I i
    have t := (tagIn p i).1
    unfold g spikes; split_ifs <;> linarith)
  have w : spikes (1/10) = 1/10 := if_pos ⟨10,by norm_num,by norm_num⟩
  have l : (0:ℝ) < 1/10 := by norm_num
  refine ⟨_,.join (.single l (right_mem_Icc.mpr l.le)) p,?_,?_⟩
  · rw [mappend,max_lt_iff]; norm_num [mesh]; linarith
  change S spikes _ ≠ S g _
  rw [sAppend,sAppend,sOne,sOne,show g (1/10) = 0 by norm_num [g,w],w]
  linarith

theorem p211_l05_corrected (p : Chain 0 1 P) (ht : 0 < e) :
    |S spikes P-S (fun x => if e ≤ |spikes x| then spikes x else 0) P| ≤ e := by
  let g := fun x => if e ≤ |spikes x| then spikes x else 0
  have A := sMono (f := fun x => g x + -e) (g := spikes) p (by
    intro I _; dsimp [g]; split <;> linarith [neg_le_abs (spikes I.tag)])
  have B := sMono (f := spikes) (g := fun x => g x + e) p (by
    intro I _; dsimp [g]; split <;> linarith [le_abs_self (spikes I.tag)])
  rw [sAdd,sConst p] at A B
  change |S spikes P - S g P| ≤ e
  rw [abs_le]; constructor <;> linarith

theorem example_7_1_6 : HasR popcorn 0 1 0 := by
  apply tails
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  apply (p135_l09 (-1) 2 N).subset
  rintro x ⟨hx,h⟩
  by_cases z : Irrational x
  · rw [figure_5_1_2.2 x z,abs_zero] at h; linarith
  refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,z,?_⟩
  obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ ∃ q : ℚ, (q:ℝ) = x from z)
  rw [abs_of_pos (figure_5_1_2.1 q).2.1,(figure_5_1_2.1 q).1,
    le_div_iff₀ (by exact_mod_cast q.den_pos)] at h
  rw [denCast]; nlinarith [(div_lt_iff₀ ht).mp hN]

theorem p212_l42 : ¬ MonotoneOn popcorn (Icc 0 1) ∧ ¬ AntitoneOn popcorn (Icc 0 1) := by
  have A := figure_5_1_2.1 0
  have B := figure_5_1_2.1 1
  have C := figure_5_1_2.1 (1/2)
  norm_num at A B C
  constructor
  · intro h
    have k := h (a := 0) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [popcorn,A.1,C.1] at k
  intro h
  have k := h (a := 1/2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num [popcorn,B.1,C.1] at k

abbrev TwoLevelIntegral := @example_7_1_3_b
abbrev TwoLevelGraph := @figure_7_1_4
abbrev JumpSumBounds := @p209_l31
abbrev FourSpikes := @example_7_1_3_d
abbrev ReciprocalSpikeIntegral := @example_7_1_3_e
abbrev MissedSmallSpike := @p211_l05_counterexample
abbrev SmallSpikeAllowance := @p211_l05_corrected
abbrev PopcornNotMonotone := @p212_l42
abbrev PopcornIntegral := @example_7_1_6
abbrev InitialTagUnion := @exercise_7_1_4_a
abbrev MiddleTagUnion := @exercise_7_1_4_b
abbrev ExpandedTagBand := @exercise_7_1_5_a
abbrev ContractedTagBand := @exercise_7_1_5_b
abbrev DownwardStep := @exercise_7_1_6_a
abbrev ExceptionalCutValue := @exercise_7_1_6_b
abbrev FiniteLinearity := @exercise_7_1_7
abbrev FiniteSupportIntegral := @exercise_7_1_13
abbrev FiniteChanges := @exercise_7_1_14
abbrev ClosedBandIntegral := @exercise_7_1_15
abbrev ExpandedCellEndpoints := @hint_7_1_5_a
abbrev BandError := @hint_7_1_15

end
end Bartle.RealAnalysis.Chapter07
