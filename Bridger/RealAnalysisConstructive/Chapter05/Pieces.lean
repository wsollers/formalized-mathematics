import Bridger.RealAnalysisConstructive.Chapter05.Tails
import Bridger.RealAnalysisConstructive.Chapter04.Steps
import Mathlib.Data.Fin.VecNotation

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Filter Topology Set Chapter04

def CellValue (f : ℝ → ℝ) (a b V : ℝ) :=
  (UC f (Icc a b) ∧ V = area f a b) ∨
  (a < b ∧ LocalUC f (Ioc a b) ∧ Starts f a b V) ∨
  (a < b ∧ LocalUC f (Ico a b) ∧ Ends f a b V) ∨
  (∃ c, InteriorSingularity f a c b V) ∨
  (LocalUC f (Ioo a b) ∧ ∃ c ∈ Ioo a b, ∃ X Y, Starts f a c X ∧ Ends f c b Y ∧ V = X+Y)

def definition_5_3_28 (f : ℝ → ℝ) (a b L : ℝ) :=
  ∃ n : ℕ, ∃ p V : ℕ → ℝ, Partition a b n p ∧ (∀ i < n, CellValue f (p i) (p (i+1)) (V i)) ∧
    L = ∑ i ∈ Finset.range n, V i
abbrev RiemannValue := definition_5_3_28

private lemma regularSplit {f : ℝ → ℝ} {a c b : ℝ} (p : a < c) (q : c < b)
    (u : UC f (Icc a b)) : InteriorSingularity f a c b (area f a b) := by
  have v := (p156_l04.mp (p193_l32 ordConnected_Icc u
    (left_mem_Icc.mpr (p.trans q).le) (Subset.refl _))).continuousOn
  have l : LocalUC f (Icc a b) := localOfCont ordConnected_Icc (ucCont u)
  have x : Tendsto (area f a) (𝓝[<] c) (𝓝 (area f a c)) :=
    ((v c ⟨p.le,q.le⟩).tendsto).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ico_mem_nhdsLT p) (fun _ t => ⟨t.1,t.2.le.trans q.le⟩)))
  have y : Starts f c b (area f a b-area f a c) := by
    have h : Icc a b ∈ 𝓝[>] c :=
      mem_of_superset (Ioc_mem_nhdsGT q) (fun _ t => ⟨p.le.trans t.1.le,t.2⟩)
    apply (((v c ⟨p.le,q.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem h)).const_sub (area f a b)).congr'
    filter_upwards [h] with t j
    exact corollary_5_2_3 ordConnected_Icc u (left_mem_Icc.mpr (p.trans q).le)
      j (right_mem_Icc.mpr (p.trans q).le)
  exact ⟨p,q,localRestrict l (fun _ i => ⟨i.1,i.2.le.trans q.le⟩),
    localRestrict l (fun _ i => ⟨p.le.trans i.1.le,i.2⟩),_,_,x,y,by ring⟩

private lemma pairPieces {a m b X Y : ℝ} {f : ℝ → ℝ} (p : a ≤ m) (q : m ≤ b)
    (t : CellValue f a m X) (w : CellValue f m b Y) : RiemannValue f a b (X+Y) := by
  let P : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then m else b
  let V : ℕ → ℝ := fun i => if i = 0 then X else Y
  refine ⟨2,P,V,⟨rfl,rfl,?_⟩,?_,?_⟩
  · intro i j; interval_cases i <;> first | exact p | exact q
  · intro i j; interval_cases i <;> first | exact t | exact w
  · simp [Finset.sum_range_succ,V]

private lemma twoPoles {a b c d L M : ℝ} {f g : ℝ → ℝ} (o : c < d)
    (t : InteriorSingularity f a c b L) (w : InteriorSingularity g a d b M) (r s : ℝ) :
    RiemannValue (lin r s f g) a b (r*L+s*M) := by
  obtain ⟨p,q,u,v,x,y,i,j,rfl⟩ := t
  obtain ⟨p',q',u',v',x',y',i',j',rfl⟩ := w
  let m := (c+d)/2
  have l : c < m := by unfold m; linarith
  have h : m < d := by unfold m; linarith
  have H : m ∈ Ioc c b := ⟨l,(h.trans q').le⟩
  have K : m ∈ Ico a d := ⟨(p.trans l).le,h⟩
  have z : InteriorSingularity f a c m (x+(y-area f m b)) := by
    refine ⟨p,l,u,localRestrict v (fun _ k => ⟨k.1,k.2.trans H.2⟩),x,y-area f m b,i,?_,rfl⟩
    apply (j.sub_const (area f m b)).congr'
    filter_upwards [Ioc_mem_nhdsGT l] with a' k
    linarith [localCut ordConnected_Ioc v (show a' ∈ Ioc c b from ⟨k.1,k.2.trans H.2⟩)
      (show b ∈ Ioc c b from ⟨q,le_rfl⟩) H]
  have z' : InteriorSingularity g m d b (x'-area g a m+y') := by
    refine ⟨h,q',localRestrict u' (fun _ k => ⟨K.1.trans k.1,k.2⟩),v',x'-area g a m,y',?_,j',rfl⟩
    apply (i'.sub_const (area g a m)).congr'
    filter_upwards [Ico_mem_nhdsLT h] with b' k
    linarith [localCut ordConnected_Ico u' (show a ∈ Ico a d from ⟨le_rfl,p'⟩)
      (show b' ∈ Ico a d from ⟨K.1.trans k.1,k.2⟩) K]
  have A := proposition_5_3_17_finite z (regularSplit p l (u' ⟨le_rfl,p'⟩ K)) r s
  have B := proposition_5_3_17_finite (regularSplit h q' (v H ⟨q,le_rfl⟩)) z' r s
  have C := pairPieces (f := lin r s f g) K.1 H.2
    (.inr (.inr (.inr (.inl ⟨c,A⟩)))) (.inr (.inr (.inr (.inl ⟨d,B⟩))))
  convert C using 1
  ring

theorem proposition_5_3_17_distinct {a b c d L M : ℝ} {f g : ℝ → ℝ}
    (t : InteriorSingularity f a c b L) (w : InteriorSingularity g a d b M)
    (r s : ℝ) : RiemannValue (lin r s f g) a b (r*L+s*M) := by
  rcases lt_trichotomy c d with o|rfl|o
  · exact twoPoles o t w r s
  · have z := proposition_5_3_17_finite t w r s
    have u : UC (lin r s f g) (Icc a a) := pointUC _ _
    rw [← zero_add (r*L+s*M)]
    exact pairPieces le_rfl (t.1.trans t.2.1).le (.inl ⟨u,(areaSelf _ _).symm⟩)
      (.inr (.inr (.inr (.inl ⟨c,z⟩))))
  · rw [show lin r s f g = lin s r g f by funext; unfold lin; ring,add_comm]
    exact twoPoles o w t s r
abbrev DistinctSingularityLinearity := @proposition_5_3_17_distinct

def remark_5_3_29_right (f : ℝ → ℝ) (a : ℝ) (l : Filter ℝ) (L : ℝ) :=
  ∃ p V : ℕ → ℝ, p 0 = a ∧ Monotone p ∧ Tendsto p atTop l ∧
    (∀ i, CellValue f (p i) (p (i+1)) (V i)) ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, V i) atTop (𝓝 L)
abbrev RightSeriesIntegral := remark_5_3_29_right

def remark_5_3_29_left (f : ℝ → ℝ) (l : Filter ℝ) (b L : ℝ) :=
  ∃ p V : ℕ → ℝ, p 0 = b ∧ Antitone p ∧ Tendsto p atTop l ∧
    (∀ i, CellValue f (p (i+1)) (p i) (V i)) ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, V i) atTop (𝓝 L)
abbrev LeftSeriesIntegral := remark_5_3_29_left

def remark_5_3_29_both (f : ℝ → ℝ) (L : ℝ) :=
  ∃ c X Y, LeftSeriesIntegral f atBot c X ∧ RightSeriesIntegral f c atTop Y ∧ L = X+Y
abbrev BilateralSeriesIntegral := remark_5_3_29_both

def clip (l r x : ℝ) := max l (min x r)
lemma clipMem {l r : ℝ} (o : l ≤ r) (x : ℝ) : clip l r x ∈ Icc l r :=
  ⟨le_max_left _ _,max_le o (min_le_right _ _)⟩

def exercise_5_3_18_general {ι : Type} [Fintype ι] (l r : ι → ℝ) (F : ι → ℝ → ℝ)
    (a b : ℝ) := ∑ i, area (F i) (clip (l i) (r i) a) (clip (l i) (r i) b)
abbrev PieceIntegral := @exercise_5_3_18_general

theorem p201_l112 {ι : Type} [Fintype ι] (l r : ι → ℝ) (F : ι → ℝ → ℝ)
    (o : ∀ i, l i < r i) (k : ∀ i, UC (F i) (Ioo (l i) (r i))) :
    ∃ G : ι → ℝ → ℝ, ∀ i, UC (G i) (Icc (l i) (r i)) ∧ EqOn (G i) (F i) (Ioo (l i) (r i)) := by
  have h (i : ι) : ∃ g, UC g (Icc (l i) (r i)) ∧ EqOn g (F i) (Ioo (l i) (r i)) := by
    obtain ⟨g,u,v,_⟩ := p193_l51 (o i) (k i)
    exact ⟨g,u,v⟩
  choose G u e using h
  exact ⟨G,fun i => ⟨u i,e i⟩⟩
abbrev ExtendEachPiece := @p201_l112

theorem p201_l114 {ι : Type} [Fintype ι] (l r : ι → ℝ) (F : ι → ℝ → ℝ)
    (o : ∀ i, l i ≤ r i) (k : ∀ i, UC (F i) (Icc (l i) (r i))) (a u v : ℝ) :
    UC (exercise_5_3_18_general l r F a) (Icc u v) := by
  apply contUC
  unfold exercise_5_3_18_general
  apply continuousOn_finsetSum
  intro i _
  exact (ucCont (p193_l32 ordConnected_Icc (k i) (clipMem (o i) a) (Subset.refl _))).comp
    (show ContinuousOn (clip (l i) (r i)) (Icc u v) by unfold clip; fun_prop)
    (fun x _ => clipMem (o i) x)
abbrev ClippedPrimitivesUniform := @p201_l114

theorem p201_l115 {ι : Type} [Fintype ι] (l r : ι → ℝ) (F : ι → ℝ → ℝ)
    (o : ∀ i, l i ≤ r i) (k : ∀ i, UC (F i) (Icc (l i) (r i))) (a b c : ℝ) :
    exercise_5_3_18_general l r F a c + exercise_5_3_18_general l r F c b =
      exercise_5_3_18_general l r F a b := by
  unfold exercise_5_3_18_general
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => proposition_5_2_1 ordConnected_Icc
    (ucCont (k i)) (clipMem (o i) a) (clipMem (o i) b) (clipMem (o i) c)
abbrev PiecewiseCut := @p201_l115

theorem exercise_5_3_18_extension {n : ℕ} {p : ℕ → ℝ} {a b : ℝ} (P : Partition a b n p)
    (f : ℝ → ℝ) (o : ∀ i < n, p i < p (i+1)) (k : ∀ i < n, UC f (Ioo (p i) (p (i+1)))) :
    let l := fun i : Fin n => p i
    let r := fun i : Fin n => p (i.val+1)
    let closes := fun G : Fin n → ℝ → ℝ =>
      ∀ i, UC (G i) (Icc (l i) (r i)) ∧ EqOn (G i) f (Ioo (l i) (r i))
    ∃ G, closes G ∧
      (exercise_5_3_18_general l r G a b = ∑ i, area (G i) (l i) (r i)) ∧
      (∀ x, UC (exercise_5_3_18_general l r G x) (Icc a b)) ∧
      ∀ H, closes H → exercise_5_3_18_general l r G = exercise_5_3_18_general l r H := by
  intro l r closes
  have q (i : Fin n) : l i < r i := o _ i.isLt
  obtain ⟨G,g⟩ := p201_l112 l r (fun _ => f) q (fun i => k _ i.isLt)
  refine ⟨G,g,?_,fun x => p201_l114 l r G (fun i => (q i).le) (fun i => (g i).1) x a b,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    have m : a ≤ l i := (node P i.isLt.le).1
    have t : r i ≤ b := (node P i.isLt).2
    rw [clip,clip,min_eq_left (m.trans (q i).le),max_eq_left m,min_eq_right t,max_eq_right (q i).le]
  · intro H h
    funext x y
    apply Finset.sum_congr rfl
    intro i _
    have e := p168_l04 (example_4_2_10_open (q i)) (g i).1 (h i).1
      ((g i).2.trans (h i).2.symm)
    have sub : uIcc (clip (l i) (r i) x) (clip (l i) (r i) y) ⊆ Icc (l i) (r i) :=
      Icc_subset_Icc (le_min (clipMem (q i).le x).1 (clipMem (q i).le y).1)
        (max_le (clipMem (q i).le x).2 (clipMem (q i).le y).2)
    rw [areaEqUnordered ((ucCont (g i).1).mono sub),areaEqUnordered ((ucCont (h i).1).mono sub)]
    exact intervalIntegral.integral_congr (e.mono sub)
abbrev PiecewiseExtensionUnique := @exercise_5_3_18_extension

def jl : Fin 6 → ℝ := ![-5,-4,-1,1,2,4]
def jr : Fin 6 → ℝ := ![-4,-1,1,2,4,5]
def jumpClosed : Fin 6 → ℝ → ℝ :=
  ![fun _ => 0,fun x => Real.cos (Real.pi*x),fun x => x/3,fun _ => 0,
    fun x => (x-3)^2/2+1/2,fun _ => 13/10]

theorem p201_l78 {x : ℝ} (b : JumpBranch x) : ∃ i, x ∈ Icc (jl i) (jr i) ∧
    jumpClosed i x = example_4_2_29 b := by
  cases b with
  | first h => exact ⟨0,Ico_subset_Icc_self h,rfl⟩
  | cosine h => exact ⟨1,Ico_subset_Icc_self h,rfl⟩
  | third h => exact ⟨2,Ico_subset_Icc_self h,rfl⟩
  | fourth h => exact ⟨3,Ico_subset_Icc_self h,rfl⟩
  | bowl h => exact ⟨4,Ico_subset_Icc_self h,rfl⟩
  | last h => exact ⟨5,h,rfl⟩
abbrev JumpBranchAgreement := @p201_l78

theorem exercise_5_3_18_pieces (i : Fin 6) : jl i < jr i ∧
    UC (jumpClosed i) (Ioo (jl i) (jr i)) ∧ UC (jumpClosed i) (Icc (jl i) (jr i)) ∧
    ∀ x ∈ Ioo (jl i) (jr i), ∀ b : JumpBranch x, jumpClosed i x = example_4_2_29 b := by
  have h : UC (jumpClosed i) (Icc (jl i) (jr i)) := by
    apply contUC; fin_cases i <;> simp [jumpClosed] <;> fun_prop
  refine ⟨by fin_cases i <;> norm_num [jl,jr],restrictUC h Ioo_subset_Icc_self,h,?_⟩
  intro x t b
  fin_cases i <;> cases b <;> rename_i j <;> rcases j with ⟨j₁,j₂⟩ <;>
    norm_num [jl,jr,jumpClosed,example_4_2_29,mem_Ioo,mem_Ico,mem_Icc] at * <;> linarith
abbrev JumpOpenAndClosed := @exercise_5_3_18_pieces

def exercise_5_3_18 (a b : ℝ) := exercise_5_3_18_general jl jr jumpClosed a b
abbrev JumpArea := exercise_5_3_18

theorem exercise_5_3_18_primitive (a : ℝ) (_ : a ∈ Icc (-5:ℝ) 5) :
    UC (JumpArea a) (Icc (-5) 5) :=
  p201_l114 jl jr jumpClosed (fun i => (exercise_5_3_18_pieces i).1.le)
    (fun i => (exercise_5_3_18_pieces i).2.2.1) a _ _
abbrev JumpPrimitiveUniform := @exercise_5_3_18_primitive

end
end Bridger.RealAnalysisConstructive.Chapter05
