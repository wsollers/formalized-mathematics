import Bridger.RealAnalysisConstructive.Chapter05.Consistency
import Bridger.RealAnalysisConstructive.Chapter04.Extension

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Filter Topology Chapter01 Chapter02 Chapter04

variable {a b c d e : ℝ} {f : ℝ → ℝ} {n : ℕ} {p x : ℕ → ℝ}

theorem p184_l39 (o : a ≤ b) (s : 0 < n) :
    Partition a b n (grid a b n) ∧ ∀ i, stepSize (grid a b n) i = (b-a)/n := by
  have m : (0:ℝ) < n := by exact_mod_cast s
  have z : 0 ≤ (b-a)/n := div_nonneg (sub_nonneg.mpr o) m.le
  have t (i : ℕ) : stepSize (grid a b n) i = (b-a)/n := by
    unfold stepSize grid; push_cast; ring
  exact ⟨⟨by simp [grid],by unfold grid; field_simp; ring,
    fun i _ => sub_nonneg.mp (show 0 ≤ stepSize (grid a b n) i by rw [t]; exact z)⟩,t⟩
abbrev UniformPartition := @p184_l39

theorem p184_l41 (P : Partition a b n p) (X : Tags p x n)
    (r : Radius f (Icc a b) e d) (m : Short p n d) :
    (RiemannSum f p x n-e*(b-a),RiemannSum f p x n+e*(b-a)) ∈ IntegralFamily f a b := by
  obtain ⟨l,u⟩ := offsetSums P (fun i => f (x i)) e
  unfold RiemannSum definition_5_1_8
  rw [← l,← u]
  exact ⟨n,stripOf P (p183_l68 P X r m)⟩
abbrev SamplePanel := @p184_l41

theorem p184_l43 (S : ℝ) : span (S-e*(b-a),S+e*(b-a)) = 2*e*(b-a) := by
  change S+e*(b-a)-(S-e*(b-a)) = _; ring
abbrev SampleWidth := @p184_l43

theorem p184_l53_counterexample (o : a < b) (q : 0 < e) :
    2*(e/(2*(b-a)))*(b-a) = e ∧ ¬ 2*(e/(2*(b-a)))*(b-a) < e := by
  have t := sub_pos.mpr o
  have z : 2*(e/(2*(b-a)))*(b-a) = e := by field_simp
  exact ⟨z,not_lt.mpr z.ge⟩
abbrev ExactWidthNotStrict := @p184_l53_counterexample

def budget (a b e : ℝ) := e/(2*(b-a+1))

theorem p184_l53_corrected (o : a ≤ b) (q : 0 < e) :
    0 < budget a b e ∧ 2*budget a b e*(b-a) < e := by
  have t : 0 < b-a+1 := by linarith
  have z : 0 < budget a b e := div_pos q (by positivity)
  have h : budget a b e * (2*(b-a+1)) = e := div_mul_cancel₀ _ (by positivity)
  exact ⟨z,by linarith⟩
abbrev StrictWidthBudget := @p184_l53_corrected

def meshCount (a b d : ℝ) := ⌊(b-a)/d⌋₊ + 1

theorem p184_l38 (o : a ≤ b) (q : 0 < d) :
    0 < meshCount a b d ∧ Partition a b (meshCount a b d) (grid a b (meshCount a b d)) ∧
    Short (grid a b (meshCount a b d)) (meshCount a b d) d := by
  have p : 0 < meshCount a b d := Nat.succ_pos _
  have t : (b-a)/d < (meshCount a b d : ℝ) := by
    simpa [meshCount] using Nat.lt_floor_add_one ((b-a)/d)
  obtain ⟨P,z⟩ := p184_l39 o p
  refine ⟨p,P,fun i _ => ?_⟩
  rw [z,div_lt_iff₀ (by exact_mod_cast p : 0 < (meshCount a b d : ℝ)),mul_comm d]
  exact (div_lt_iff₀ q).mp t
abbrev SufficientMeshCount := @p184_l38

theorem p184_l32 (o : a ≤ b) (h : UC f (Icc a b)) : Fine (IntegralFamily f a b) := by
  intro ε q
  obtain ⟨z,t⟩ := p184_l53_corrected o q
  obtain ⟨δ,r⟩ := h _ z
  obtain ⟨_,P,m⟩ := p184_l38 o r.1
  exact ⟨_,p184_l41 P (x := grid a b (meshCount a b δ))
    (fun i hi => ⟨le_rfl,P.2.2 i hi⟩) r m,
    by rw [p184_l43]; exact t⟩
abbrev DarbouxFineness := @p184_l32

theorem proposition_5_1_10 (o : a ≤ b) (h : UC f (Icc a b)) :
    Coherent (IntegralFamily f a b) ∧ Fine (IntegralFamily f a b) :=
  ⟨p184_l55 f a b,p184_l32 o h⟩
abbrev ConsistentFineIntegral := @proposition_5_1_10

def definition_5_1_11 (o : a ≤ b) (h : UC f (Icc a b)) : Number :=
  complete (IntegralFamily f a b) (p184_l32 o h) (p184_l55 f a b)
abbrev IntegralNumber := @definition_5_1_11

theorem p185_l67 (o : a ≤ b) (h : UC f (Icc a b)) :
    Common (IntegralFamily f a b) (val (definition_5_1_11 o h)) :=
  commonValue _ _
abbrev IntegralCommonPoint := @p185_l67

-- Total notation; the actual construction above takes the two witnesses directly.
def direct (f : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if q : Fine (IntegralFamily f a b) then
    val (complete _ q (p184_l55 f a b)) else 0

def area (f : ℝ → ℝ) := Oriented (direct f)

lemma directValue (o : a ≤ b) (h : UC f (Icc a b)) :
    direct f a b = val (definition_5_1_11 o h) := dif_pos (p184_l32 o h)

lemma pointUC (f : ℝ → ℝ) (a : ℝ) : UC f (Icc a a) := by
  apply replaceUC (constantUC (f a) _)
  simp [EqOn]

@[simp] lemma directSelf (f : ℝ → ℝ) (a : ℝ) : direct f a a = 0 := by
  rw [directValue le_rfl (pointUC f a)]
  simpa using p185_l67 le_rfl (pointUC f a) (0,0) ⟨0,.nil a⟩

@[simp] lemma areaSelf (f : ℝ → ℝ) (a : ℝ) : area f a a = 0 := sub_self _

lemma areaFlip (f : ℝ → ℝ) (a b : ℝ) : area f b a = -area f a b := by
  simp [area,Oriented,definition_5_1_4,min_comm,neg_sub]

theorem p185_l78 (o : a ≤ b) (h : UC f (Icc a b)) :
    area f a b = val (definition_5_1_11 o h) := by
  simp [area,Oriented,definition_5_1_4,min_eq_left o,directValue o h]
abbrev IntegralNotation := @p185_l78

lemma insideArea (o : a ≤ b) (h : UC f (Icc a b)) :
    Common (IntegralFamily f a b) (area f a b) := by
  rw [p185_l78 o h]; exact p185_l67 o h

theorem p186_l98 (j : c ∈ Icc a b) (h : UC f (Icc a b)) (q : 0 < e) :
    ∃ I ∈ IntegralFamily f a c, ∃ K ∈ IntegralFamily f c b,
      span I < e ∧ span K < e ∧ span (I.1+K.1,I.2+K.2) < e ∧
      area f a c+area f c b ∈ Icc (I.1+K.1) (I.2+K.2) ∧
      area f a b ∈ Icc (I.1+K.1) (I.2+K.2) := by
  have r := restrictUC h (Icc_subset_Icc le_rfl j.2)
  have s := restrictUC h (Icc_subset_Icc j.1 le_rfl)
  obtain ⟨I,i,t⟩ := p184_l32 j.1 r _ (half_pos q)
  obtain ⟨K,k,u⟩ := p184_l32 j.2 s _ (half_pos q)
  obtain ⟨l₁,r₁⟩ := insideArea j.1 r I i
  obtain ⟨l₂,r₂⟩ := insideArea j.2 s K k
  exact ⟨I,i,K,k,t.trans (half_lt_self q),u.trans (half_lt_self q),
    by simp only [span] at *; linarith,⟨add_le_add l₁ l₂,add_le_add r₁ r₂⟩,
    insideArea (j.1.trans j.2) h _ (p186_l94 i k)⟩
abbrev NarrowCommonSum := @p186_l98

theorem p186_l103 (j : c ∈ Icc a b) (h : UC f (Icc a b)) :
    area f a c+area f c b = area f a b := by
  by_contra ne
  obtain ⟨I,_,K,_,_,_,t,⟨l,r⟩,u,v⟩ := p186_l98 j h (abs_pos.mpr (sub_ne_zero.mpr ne))
  simp only [span] at t
  exact t.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
abbrev AddContiguousIntegrals := @p186_l103

theorem proposition_5_1_12 (h : UC f (Icc a b)) :
    RectangleLaw (area f) f (Icc a b) ∧ CutLaw (area f) (Icc a b) :=
  ⟨fun _ _ _ _ o s B => insideArea o (restrictUC h s) _ (p186_l36 o B),
    fun _ _ _ i s => p186_l103 i (restrictUC h s)⟩
abbrev ConstructedIntegralLaws := @proposition_5_1_12

theorem summary_5_1_13 (o : a ≤ b) (h : UC f (Icc a b)) {J : ℝ → ℝ → ℝ}
    (r : RectangleLaw J f (Icc a b)) (s : CutLaw J (Icc a b)) :
    area f a b = J a b := by
  have t := p184_l05 r s
  rw [p185_l78 o h]
  exact t.value _ _
abbrev UniqueIntegralValue := @summary_5_1_13

theorem summary_5_1_13_1 (o : a ≤ b) (h : UC f (Icc a b)) {L U : ℝ}
    (B : BetweenBounds f a b L U) : area f a b ∈ Icc (L*(b-a)) (U*(b-a)) :=
  (proposition_5_1_12 h).1 o (Subset.refl _) B
abbrev IntegralRectangle := @summary_5_1_13_1

abbrev summary_5_1_13_2 := @p186_l103
abbrev IntegralCut := @summary_5_1_13_2

theorem summary_5_1_13_3 (h : UC f (Icc a b)) (P : Partition a b n p) (X : Tags p x n)
    (r : Radius f (Icc a b) e d) (m : Short p n d) :
    |area f a b-RiemannSum f p x n| ≤ e*(b-a) :=
  (proposition_5_1_7 P X r m (proposition_5_1_12 h).1 (proposition_5_1_12 h).2).2
abbrev IntegralApproximation := @summary_5_1_13_3

def leftApprox (f D : ℝ → ℝ) (a b e : ℝ) :=
  let n := meshCount a b (D (budget a b e))
  RiemannSum f (grid a b n) (grid a b n) n

theorem p187_l18 (o : a ≤ b) {D : ℝ → ℝ} (s : Scale f (Icc a b) D) (p : 0 < e) :
    |area f a b-leftApprox f D a b e| < e := by
  obtain ⟨q,t⟩ := p184_l53_corrected o p
  have r := s _ q
  obtain ⟨_,P,m⟩ := p184_l38 o r.1
  have k : UC f (Icc a b) := fun _ h => ⟨_,s _ h⟩
  exact (summary_5_1_13_3 k P (x := grid a b (meshCount a b (D (budget a b e))))
    (fun i j => ⟨le_rfl,P.2.2 i j⟩) r m).trans_lt (by linarith)
abbrev ExplicitIntegralApproximation := @p187_l18

theorem p183_l78 (o : a ≤ b) (h : UC f (Icc a b)) (P X : ℕ → ℕ → ℝ)
    (v : ∀ᶠ k in atTop, Partition a b k (P k) ∧ Tags (P k) (X k) k)
    (w : ∀ d > 0, ∀ᶠ k in atTop, Short (P k) k d) :
    Tendsto (fun k => RiemannSum f (P k) (X k) k) atTop (𝓝 (area f a b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε q
  obtain ⟨z,t⟩ := p184_l53_corrected o q
  obtain ⟨δ,r⟩ := h _ z
  filter_upwards [v,w δ r.1] with k vk wk
  rw [Real.dist_eq,abs_sub_comm]
  exact (summary_5_1_13_3 h vk.1 vk.2 r wk).trans_lt (by linarith)
abbrev VanishingMeshLimit := @p183_l78

end
end Bridger.RealAnalysisConstructive.Chapter05
