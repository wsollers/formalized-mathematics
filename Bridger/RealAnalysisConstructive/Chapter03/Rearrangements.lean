import Bridger.RealAnalysisConstructive.Chapter03.SeriesExercises
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

def definition_3_3_42 (s t : SeqR) := ∃ σ : Equiv.Perm ℕ, t = s ∘ σ
def swapFour (i : ℕ) := if i%4 = 1 then i+1 else if i%4 = 2 then i-1 else i
theorem p151_l59 (n : ℕ) :
    n = 4*(n/4)+n%4 ∧ n%4 < 4 ∧
      ∀ k r : ℕ, r < 4 → n = 4*k+r → k = n/4 ∧ r = n%4 := by
  refine ⟨by omega, by omega, fun k r hr h => ?_⟩
  omega
theorem example_3_3_43 (s : SeqR) :
    definition_3_3_42 s (s ∘ swapFour) ∧
    ∀ i, (swapFour (4*i),swapFour (4*i+1),swapFour (4*i+2),swapFour (4*i+3)) =
      (4*i,4*i+2,4*i+1,4*i+3) := by
  have k : Function.Involutive swapFour := by
    intro i; unfold swapFour; split_ifs <;> omega
  exact ⟨⟨⟨swapFour,swapFour,k,k⟩,rfl⟩,fun i => by
    simp only [Prod.mk.injEq,swapFour]; split_ifs <;> omega⟩

def tripleOrder (i : ℕ) :=
  if i%3 = 0 then 2*(i/3) else if i%3 = 1 then 4*(i/3)+1 else 4*(i/3)+3
def tripleBack (j : ℕ) :=
  if j%2 = 0 then 3*(j/2) else if j%4 = 1 then 3*(j/4)+1 else 3*(j/4)+2
def triples : Equiv.Perm ℕ where
  toFun := tripleOrder
  invFun := tripleBack
  left_inv i := by unfold tripleOrder tripleBack; split_ifs <;> omega
  right_inv i := by unfold tripleOrder tripleBack; split_ifs <;> omega

def paired := definition_3_3_35 ∘ triples
theorem p151_l68 : definition_3_3_42 definition_3_3_35 paired ∧
    ∀ i, triples (3*i) = 2*i ∧ triples (3*i+1) = 4*i+1 ∧ triples (3*i+2) = 4*i+3 := by
  refine ⟨⟨triples,rfl⟩,fun i => ?_⟩
  change tripleOrder (3*i) = 2*i ∧ tripleOrder (3*i+1) = 4*i+1 ∧ tripleOrder (3*i+2) = 4*i+3
  unfold tripleOrder; split_ifs <;> omega

theorem p151_l88 (n : ℕ) :
    pref paired (3*n) = pref definition_3_3_35 (2*n)/2 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,step paired (3*i+2),step paired (3*i+1),step paired (3*i),
      ih,step definition_3_3_35 (2*i+1),step definition_3_3_35 (2*i)]
    obtain ⟨p,q,r⟩ := p151_l68.2 i
    simp only [paired,Function.comp_apply,p,q,r,definition_3_3_35,signed,harm,
      pow_add,pow_mul,neg_one_sq,show (-1:ℝ)^4 = 1 by norm_num,one_pow]
    push_cast; norm_num; field_simp; ring

theorem example_3_3_44 : SumTo paired (log 2/2) ∧ log 2/2 ≠ log 2 := by
  have v : Lim paired 0 := (proposition_3_3_13 corollary_3_3_36.1).1.comp
    triples.injective.nat_tendsto_atTop
  have d : Tendsto (fun n : ℕ => 2*(n/3)) atTop atTop := by
    exact tendsto_atTop.2 fun i => (eventually_ge_atTop (3*i)).mono fun n l => by omega
  have e : Lim (fun n => pref paired (3*(n/3))) (log 2/2) :=
    ((exercise_3_3_10_a.comp d).div_const 2).congr fun i => (p151_l88 _).symm
  refine ⟨Metric.tendsto_atTop.mpr ?_,by linarith [log_pos (show (1:ℝ) < 2 by norm_num)]⟩
  intro ε h
  obtain ⟨M,k⟩ := Metric.tendsto_atTop.mp v (ε/3) (by positivity)
  obtain ⟨N,l⟩ := Metric.tendsto_atTop.mp e (ε/3) (by positivity)
  refine ⟨M+N+3,fun i t => ?_⟩
  have a := l i (by omega)
  have b := k (3*(i/3)) (by omega)
  have c := k (3*(i/3)+1) (by omega)
  rw [Real.dist_eq,abs_lt] at a ⊢
  rw [Real.dist_eq,sub_zero,abs_lt] at b c
  generalize w : 3*(i/3) = j at a b c
  rcases show i = j ∨ i = j+1 ∨ i = j+2 by omega with r|r|r
  · rw [r]; constructor <;> linarith
  · rw [r,step]; constructor <;> linarith
  · rw [r,step paired (j+1),step]; constructor <;> linarith

variable {s t : SeqR} {S T : ℝ}
lemma absoluteHasSum (h : Absolute s) (u : SumTo s S) : HasSum s S := by
  have k := (absolute_iff.mp h).hasSum
  rw [← tendsto_nhds_unique (ofSum k) u]
  exact k

theorem proposition_3_3_45 (h : Absolute s) (u : SumTo s S) (p : definition_3_3_42 s t) :
    Absolute t ∧ SumTo t S := by
  obtain ⟨σ,rfl⟩ := p
  have v := σ.hasSum_iff.mpr (absoluteHasSum h u)
  exact ⟨absolute_iff.mpr v.summable,ofSum v⟩

theorem p152_l101 (p : definition_3_3_42 s t) (h : SumTo (fun i => |s i|) S) :
    definition_3_3_42 (fun i => |s i|) (fun i => |t i|) ∧ SumTo (fun i => |t i|) S := by
  obtain ⟨σ,rfl⟩ := p
  have u := (hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg (s i)) S).mpr h
  exact ⟨⟨σ,rfl⟩,ofSum (σ.hasSum_iff.mpr u)⟩

abbrev PermuteMagnitudes := @p152_l101

def coverIndex {α : Type*} (σ : ℕ ≃ α) (D : Finset α) := D.sup (fun i => σ.symm i+1)
theorem p152_l43 {α : Type*} [DecidableEq α] (σ : ℕ ≃ α) (D : Finset α)
    {n : ℕ} (u : coverIndex σ D ≤ n) : D ⊆ (range n).image σ := by
  intro i h
  exact mem_image.mpr ⟨σ.symm i,mem_range.mpr
    ((le_sup (f := fun j => σ.symm j+1) h).trans u),σ.apply_symm_apply _⟩

theorem p152_l49_counterexample :
    let s : SeqR := fun i => if i = 1 then 1 else if i = 2 then -1 else 0
    Absolute s ∧ SumTo s 0 ∧ |pref s 2-pref s 1| > |0-pref s 1| := by
  intro s
  have a : HasSum s 0 := by
    convert (hasSum_ite_eq (1:ℕ) (1:ℝ)).add (hasSum_ite_eq (2:ℕ) (-1:ℝ)) using 1
    · ext i; unfold s; split_ifs <;> simp_all
    · norm_num
  exact ⟨absolute_iff.mpr a.summable,ofSum a,by norm_num [s,pref,sum_range_succ]⟩

theorem p152_l49_corrected {α : Type*} [DecidableEq α] (f : α → ℝ)
    (σ : ℕ ≃ α) (D : Finset α) {A : ℝ} (h : HasSum (fun i => |f i|) A)
    {n : ℕ} (u : coverIndex σ D ≤ n) :
    |pref (f ∘ σ) n-∑ i ∈ D, f i| ≤ A-∑ i ∈ D, |f i| := by
  have v := p152_l43 σ D u
  have e : pref (f ∘ σ) n = ∑ i ∈ (range n).image σ, f i := (sum_image σ.injective.injOn).symm
  rw [e,← sum_sdiff_eq_sub v]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_sdiff_eq_sub v]
  exact sub_le_sub_right
    ((h.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans_eq h.tsum_eq) _

theorem p152_l69 (σ : Equiv.Perm ℕ) {A ε : ℝ} (h : SumTo (fun i => |s i|) A)
    (k : SumTo s S) {M n : ℕ} (u : A-pref (fun i => |s i|) M < ε/2)
    (v : |pref s M-S| < ε/2) (l : coverIndex σ (range M) ≤ n) :
    |pref (s ∘ σ) n-S| < ε := by
  have w := p152_l49_corrected s σ (range M)
    ((hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg (s i)) A).mpr h) l
  unfold pref at *
  linarith [abs_sub_le (∑ i ∈ range n, (s ∘ σ) i) (∑ i ∈ range M, s i) S]

def cauchyProduct (s t : SeqR) (n : ℕ) := ∑ i ∈ range (n+1), s i*t (n-i)
theorem p153_l04 (s t : SeqR) (n : ℕ) :
    cauchyProduct s t n = ∑ p ∈ Finset.antidiagonal n, s p.1*t p.2 :=
  (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => s i*t j) n).symm

theorem p153_l30 (h : Absolute s) (k : Absolute t) (u : SumTo s S) (v : SumTo t T) :
    Absolute (cauchyProduct s t) ∧ SumTo (cauchyProduct s t) (S*T) := by
  have a := (absolute_iff.mp h).norm
  have b := (absolute_iff.mp k).norm
  have c : Summable (cauchyProduct s t) := (summable_norm_sum_mul_range_of_summable_norm a b).of_norm
  rw [← (absoluteHasSum h u).tsum_eq,← (absoluteHasSum k v).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm a b]
  exact ⟨absolute_iff.mpr c,ofSum c.hasSum⟩

theorem proposition_3_3_46 (h : Absolute s) (k : Absolute t) (u : SumTo s S) (v : SumTo t T)
    (σ : ℕ ≃ ℕ × ℕ) :
    Absolute (fun i => s (σ i).1*t (σ i).2) ∧ SumTo (fun i => s (σ i).1*t (σ i).2) (S*T) := by
  have a := summable_mul_of_summable_norm (absolute_iff.mp h).norm (absolute_iff.mp k).norm
  have b := σ.hasSum_iff.mpr ((absoluteHasSum h u).mul (absoluteHasSum k v) a)
  exact ⟨absolute_iff.mpr b.summable,ofSum b⟩

theorem p153_l54_counterexample :
    ∃ s t : SeqR, SumTo s (-1) ∧ SumTo t 1 ∧ Absolute s ∧ Absolute t ∧
      Lim (fun i => pref (fun j => |s j|) i*pref (fun j => |t j|) i) 1 ∧ (1:ℝ) ≠ -1*1 := by
  let f (a : ℝ) (i : ℕ) := if i = 0 then a else 0
  have u (a : ℝ) : HasSum (f a) a := hasSum_ite_eq _ _
  have v := ofSum (u 1)
  refine ⟨_,_,ofSum (u (-1)),v,absolute_iff.mpr (u _).summable,
    absolute_iff.mpr (u _).summable,?_,by norm_num⟩
  have a (i : ℕ) : |f (-1) i| = f 1 i := by unfold f; split <;> norm_num
  have b (i : ℕ) : |f 1 i| = f 1 i := by unfold f; split <;> norm_num
  simpa only [a,b,one_mul] using v.mul v

theorem p153_l54_corrected {A B : ℝ} (u : SumTo (fun i => |s i|) A)
    (v : SumTo (fun i => |t i|) B) :
    Lim (fun n => pref (fun i => |s i|) n*pref (fun j => |t j|) n) (A*B) ∧
    CauchySeq (fun n => pref (fun i => |s i|) n*pref (fun j => |t j|) n) :=
  ⟨u.mul v,(u.mul v).cauchySeq⟩

theorem p153_l75 {A B : ℝ} (u : SumTo (fun i => |s i|) A)
    (v : SumTo (fun i => |t i|) B) (σ : ℕ ≃ ℕ × ℕ) (m n : ℕ)
    (l : coverIndex σ (range m ×ˢ range m) ≤ n) :
    |pref (fun i => s (σ i).1*t (σ i).2) n-pref s m*pref t m| ≤
      A*B-pref (fun i => |s i|) m*pref (fun i => |t i|) m := by
  have a := (hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg (s i)) A).mpr u
  have b := (hasSum_iff_tendsto_nat_of_nonneg (fun i => abs_nonneg (t i)) B).mpr v
  have h := a.mul b (a.summable.mul_of_nonneg b.summable (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
  have k := p152_l49_corrected (A := A*B) (fun z : ℕ × ℕ => s z.1*t z.2) σ (range m ×ˢ range m)
    (by simpa [abs_mul] using h) l
  simpa [pref,Function.comp_def,abs_mul,sum_product,← mul_sum,← sum_mul] using k

theorem appendix_ii_1_counterexample : ¬ (√(0:ℝ)) ≠ 0 := by simp

theorem appendix_ii_1_corrected :
    Conditional alternatingRoot ∧ ¬Conv (cauchyProduct alternatingRoot alternatingRoot) := by
  refine ⟨p144_l93.1,corollary_3_3_14 (fun u => ?_)⟩
  have e (n : ℕ) : 1 ≤ |cauchyProduct alternatingRoot alternatingRoot n| := by
    have v : cauchyProduct alternatingRoot alternatingRoot n =
        (-1:ℝ)^n * ∑ i ∈ range (n+1), halfPower i*halfPower (n-i) := by
      rw [cauchyProduct,mul_sum]
      apply sum_congr rfl
      intro i h
      have q := Nat.add_sub_of_le (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp h))
      have a : (-1:ℝ)^i*(-1)^(n-i) = (-1)^n := by rw [← pow_add,q]
      rw [alternatingRoot,signed,signed,← a]; ring
    rw [v,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have k : (∑ _i ∈ range (n+1), harm n) = 1 := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,harm]; field_simp
    apply le_trans _ (le_abs_self _)
    rw [← k]
    apply sum_le_sum
    intro i h
    have b : harm n = halfPower n*halfPower n := by
      rw [← sq,halfPower,Real.sq_sqrt (posHarm n).le]
    rw [b]
    exact mul_le_mul (sqrt_le_sqrt (harmAnti (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp h))))
      (sqrt_le_sqrt (harmAnti (Nat.sub_le n i))) (sqrt_nonneg _) (sqrt_nonneg _)
  have h := ge_of_tendsto u.abs (Eventually.of_forall e)
  norm_num at h

def positiveIndexRoot (n : ℕ) := (-1:ℝ)^(n+1)/√((n:ℝ)+1)
theorem p154_l08 : Conditional positiveIndexRoot ∧
    ¬Conv (cauchyProduct positiveIndexRoot positiveIndexRoot) := by
  have e (n : ℕ) : positiveIndexRoot n = -alternatingRoot n := by
    simp [positiveIndexRoot,alternatingRoot,signed,halfPower,harm,one_div,
      Real.sqrt_inv,pow_succ,div_eq_mul_inv]
  obtain ⟨⟨⟨z,k⟩,l⟩,t⟩ := appendix_ii_1_corrected
  refine ⟨⟨⟨-z,?_⟩,?_⟩,?_⟩
  · apply k.neg.congr
    intro n; simp [pref,e]
  · simpa [Absolute,definition_3_3_26,e] using l
  · have eq : cauchyProduct positiveIndexRoot positiveIndexRoot = cauchyProduct alternatingRoot alternatingRoot := by
      funext n; simp [cauchyProduct,e]
    rwa [eq]

abbrev Rearrangement := @definition_3_3_42
abbrev FourTermBlocks := @example_3_3_43
abbrev UniqueRemainder := @p151_l59
abbrev HalvedHarmonic := @example_3_3_44
abbrev TriplePermutation := @p151_l68
abbrev TripleToPair := @p151_l88
abbrev AbsoluteReordering := @proposition_3_3_45
abbrev CoverFiniteIndices := @p152_l43
abbrev CanceledTail := @p152_l49_counterexample
abbrev AbsoluteTailEnvelope := @p152_l49_corrected
abbrev ReorderedBudget := @p152_l69
abbrev AntidiagonalPicture := @p153_l04
abbrev Convolution := @cauchyProduct
abbrev AbsoluteConvolution := @p153_l30
abbrev EnumerateAllProducts := @proposition_3_3_46
abbrev SignedRectangle := @p153_l54_counterexample
abbrev AbsoluteRectangles := @p153_l54_corrected
abbrev RectangleRemainder := @p153_l75
abbrev ZeroRootDenominator := @appendix_ii_1_counterexample
abbrev DivergentConvolution := @appendix_ii_1_corrected
abbrev NegativeStartRoots := @p154_l08

end
end Bridger.RealAnalysisConstructive.Chapter03
