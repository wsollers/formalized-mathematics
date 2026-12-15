import Bridger.RealAnalysisConstructive.Chapter07.ExpLog

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06
variable {s t : SeqR} {u v : FS} {S : Set ℝ} {x a r R B : ℝ}

def definition_7_3_1_1 (u : FS) (f : ℝ → ℝ) (S : Set ℝ) :=
  PW (fun n => sums u (n+1)) f S
def definition_7_3_1_2 (u : FS) (f : ℝ → ℝ) (S : Set ℝ) :=
  U (fun n => sums u (n+1)) f S

theorem p256_l29 {f} : definition_7_3_1_2 u f S ↔
    ∀ e > 0, ∃ N, ∀ n > N, ∀ x ∈ S, |f x-sums u (n+1) x| ≤ e := by
  constructor
  · intro h e p; obtain ⟨N,k⟩ := h e p
    exact ⟨N,fun n j x i => by rw [abs_sub_comm]; exact k n j.le x i⟩
  intro h e p; obtain ⟨N,k⟩ := h e p
  exact ⟨N+1,fun n j x i => by rw [abs_sub_comm]; exact k n j x i⟩

theorem proposition_7_3_2_1 : (∀ x ∈ S, Conv (fun n => u n x)) ↔
    ∀ x ∈ S, ∀ e > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m,
      |∑ j ∈ Finset.Ico m (n+1), u j x| < e := by
  constructor
  · intro h x i e p
    obtain ⟨z,l⟩ := h x i
    obtain ⟨N,k⟩ := Metric.cauchySeq_iff.mp l.cauchySeq e p
    exact ⟨N,fun m j n t => by
      rw [← p132_l49 _ (by omega : m ≤ n+1),← Real.dist_eq]
      exact k _ (by omega) _ j⟩
  intro h x i
  exact proposition_3_3_12.mpr fun e p => by
    obtain ⟨N,k⟩ := h x i e p
    exact ⟨N,fun m j n l => k _ (by omega) _ l⟩

theorem proposition_7_3_2_2 : US u S ↔ ∀ e > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m,
    ∀ x ∈ S, |∑ j ∈ Finset.Ico m (n+1), u j x| < e := by
  constructor
  · rintro ⟨f,h⟩ e p
    obtain ⟨N,k⟩ := proposition_7_1_9 h _ (half_pos p)
    refine ⟨N+1,fun m j n t x i => ?_⟩
    rw [← p132_l49 _ (by omega : m ≤ n+1)]
    exact (k _ (by omega) _ j x i).trans_lt (half_lt_self p)
  intro h
  apply proposition_7_1_10
  intro e p
  obtain ⟨N,k⟩ := h e p
  have t (n m : ℕ) (l : N < m) (r : m < n) (x) (i : x ∈ S) :
      |sums u n x-sums u m x| ≤ e := by
    rw [sums,sums,p132_l49 _ r.le]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using (k m l.le (n-1) (by omega) x i).le
  refine ⟨N,fun n j m l x i => ?_⟩
  rcases lt_trichotomy m n with z|rfl|z
  · exact t n m l z x i
  · simpa using p.le
  rw [abs_sub_comm]; exact t m n j z x i

theorem theorem_7_3_3_1 (h : ∀ n x, x ∈ S → |u n x| ≤ v n x)
    (k : ∀ x ∈ S, Conv (fun n => v n x)) : ∀ x ∈ S, Conv (fun n => u n x) :=
  fun x i => theorem_3_3_17_1 (Eventually.of_forall fun n => h n x i) (k x i)

theorem theorem_7_3_3_2 (h : ∀ n x, x ∈ S → |u n x| ≤ v n x) (k : US v S) : US u S := by
  rw [proposition_7_3_2_2] at k ⊢
  intro e p; obtain ⟨N,w⟩ := k e p
  exact ⟨N,fun m j n l x i => (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_le_sum fun a _ => h a x i).trans_lt (abs_lt.mp (w m j n l x i)).2)⟩

def term (s : SeqR) (n : ℕ) (x : ℝ) := s n*x^n
def terms (s : SeqR) (x : ℝ) := fun n => term s n x
def definition_7_3_4 (s : SeqR) (n : ℕ) := sums (term s) (n+1)
def definition_7_3_5 (s : SeqR) (x y : ℝ) := SumTo (terms s x) y
def definition_7_3_12 (s : SeqR) (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, definition_7_3_5 s x (f x)
abbrev Rep := definition_7_3_12
def Inside (s : SeqR) (R : ℝ) := ∀ x, |x| < R → Conv (terms s x)
def root (s : SeqR) (n : ℕ) := |s n|^(1/(n:ℝ))
def coeffBound (s : SeqR) (B : ℝ) := ∀ e > 0, ∀ᶠ n in atTop, |s n| ≤ (B+e)^n
def ds (s : SeqR) (n : ℕ) := (n+1:ℝ)*s (n+1)

theorem example_7_3_6_counterexample : SumTo (terms (fun _ => 1) 0) 1 ∧
    (1:ℝ) ≠ 1/(1-1/2) := by
  rw [show terms (fun _ => 1) 0 = fun n : ℕ => (0:ℝ)^n by funext; simp [terms,term]]
  simpa using And.intro (ofSum (hasSum_geometric_of_abs_lt_one
    (by norm_num : |(0:ℝ)| < 1))) (by norm_num : (1:ℝ) ≠ 1/(1-1/2))

theorem example_7_3_6_corrected (a : ℝ) (p : 0 ≤ r) (q : r < 1) :
    U (definition_7_3_4 (fun _ => a)) (fun x => a/(1-x)) (Icc (-r) r) ∧
    ∀ n x, |x| ≤ r → |a*geo n x-a/(1-x)| ≤ |a| * r^(n+1)/(1-r) := by
  have h := diskGeo (S := Icc (-r) r) p q (fun _ i => abs_le.mpr i)
  refine ⟨by change U (fun n x => ∑ k ∈ Finset.range (n+1), a*x^k) _ _; simpa [definition_7_3_4,sums,pref,term,geo,pole,Finset.mul_sum,div_eq_mul_inv] using
    exercise_7_1_17 h h a 0,fun n x i => ?_⟩
  have t := (le_abs_self x).trans i
  have z : x ≠ 1 := (t.trans_lt q).ne
  rw [geo,geom_sum_eq z,show a*((x^(n+1)-1)/(x-1))-a/(1-x) = -a*x^(n+1)/(1-x) by
    field_simp [sub_ne_zero.mpr z,sub_ne_zero.mpr z.symm]; ring,
    abs_div,abs_mul,abs_neg,abs_pow,abs_of_pos (sub_pos.mpr (t.trans_lt q))]
  gcongr

theorem p258_l44 (k : ∀ n, |terms s a n| ≤ B) (p : 0 ≤ r) (q : r < |a|) (i : |x| ≤ r)
    (n : ℕ) : |term s n x| ≤ B*(r/|a|)^n := by
  have z := (abs_pos.mp (p.trans_lt q))
  have w : term s n x = terms s a n*(x/a)^n := by
    unfold terms term; rw [div_pow]; field_simp
  rw [w,abs_mul,abs_pow,abs_div]
  exact mul_le_mul (k n) (by gcongr) (by positivity) ((abs_nonneg _).trans (k n))

lemma disk (k : ∀ n, |terms s a n| ≤ B) (p : 0 ≤ r) (q : r < |a|) :
    US (term s) (Icc (-r) r) ∧ US (mags (term s)) (Icc (-r) r) := by
  have b := (abs_nonneg _).trans (k 0)
  have d : 0 ≤ r/|a| := by positivity
  have w := (summable_geometric_of_lt_one d ((div_lt_one (p.trans_lt q)).mpr q)).mul_left B
  exact theorem_7_1_19 (fun n => mul_nonneg b (pow_nonneg d n))
    ⟨_,ofSum w.hasSum⟩ fun n _ i => p258_l44 k p q (abs_le.mpr i) n

theorem theorem_7_3_7_1 (h : Conv (terms s a)) (p : 0 ≤ r) (q : r < |a|) :
    US (term s) (Icc (-r) r) ∧ US (mags (term s)) (Icc (-r) r) := by
  obtain ⟨_,w⟩ := (proposition_3_3_13 h).2
  exact disk (fun n => (w n).le) p q

lemma diskAt (h : Conv (terms s a)) (p : |x| < |a|) :
    Conv (terms s x) ∧ Absolute (terms s x) := by
  obtain ⟨⟨_,t⟩,⟨_,w⟩⟩ := theorem_7_3_7_1 h (abs_nonneg _) p
  exact ⟨⟨_,point t x (abs_le.mp le_rfl)⟩,⟨_,point w x (abs_le.mp le_rfl)⟩⟩

theorem theorem_7_3_7_2 (h : ¬Conv (terms s a)) (q : |a| < |x|) : ¬Conv (terms s x) :=
  fun w => h (diskAt w q).1

theorem p259_l09 (p : 0 < R) (h : ∀ x, |x| < R → Lim (terms s x) 0) : coeffBound s (1/R) := by
  intro e q
  have t : 0 < 1/R+e := by positivity
  have i : |1/(1/R+e)| < R := by
    rw [abs_of_pos (by positivity : 0 < 1/(1/R+e)),div_lt_iff₀ t]; field_simp; nlinarith
  filter_upwards [(h _ i).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with n k
  unfold terms term at k
  rw [abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1/(1/R+e)),one_div,inv_pow,
    ← div_eq_mul_inv,div_lt_one (by positivity)] at k; exact k.le

lemma growthRoom (p : 0 < R) (q : |x| < R) : ∃ e > 0, (1/R+e)*|x| < 1 := by
  have h : 1/R*|x| < 1 := by rw [one_div,inv_mul_eq_div,div_lt_one p]; exact q
  obtain ⟨e,t,k⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ))).and
    (((show ContinuousAt (fun e : ℝ => (1/R+e)*|x|) 0 by fun_prop).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using h)))).exists
  exact ⟨e,t,k⟩

theorem p259_l20 (p : 0 < R) (h : coeffBound s (1/R)) : Inside s R := by
  intro x i
  obtain ⟨e,q,l⟩ := growthRoom p i
  refine theorem_3_3_17_1 ?_ ⟨_,ofSum (hasSum_geometric_of_lt_one (by positivity) l)⟩
  filter_upwards [h _ q] with n w
  rw [terms,term,abs_mul,abs_pow,mul_pow]; gcongr

theorem p259_l29 (p : 0 < R) (h : Inside s R) : ∀ x, |x| < R → Lim (terms (ds s) x) 0 := by
  intro x i
  obtain ⟨e,q,l⟩ := growthRoom p i
  let A := 1/R+e
  have k := p259_l09 p (s := s) (fun y j => (proposition_3_3_13 (h y j)).1) e q
  have r : 0 ≤ A*|x| := by unfold A; positivity
  have t : Lim (fun n => ((n:ℝ)+1)*A*(A*|x|)^n) 0 := by
    convert (((tendsto_pow_const_mul_const_pow_of_lt_one 1 r l).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one r l)).mul_const A) using 1
    · ext; ring
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [(tendsto_add_atTop_nat 1).eventually k] with n w
  rw [Real.norm_eq_abs,terms,term,ds,abs_mul,abs_mul,abs_pow,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1),mul_pow]
  calc
    _ ≤ ((n:ℝ)+1)*A^(n+1)*|x|^n := by gcongr
    _ = _ := by ring

theorem p259_l62 (l : Lim (terms (ds s) x) 0) : Lim (terms s x) 0 := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have t := (p133_l119.1.const_mul x).mul l
  rw [mul_zero] at t
  exact t.congr fun n => by unfold terms term ds harm; rw [pow_succ]; field_simp

theorem theorem_7_3_8 (s : SeqR) (p : 0 < R) :
    ((∀ x, |x| < R → Lim (terms s x) 0) ↔ Inside s R) ∧
    (coeffBound s (1/R) ↔ Inside s R) ∧
    ((∀ x, |x| < R → Lim (terms (ds s) x) 0) ↔ Inside s R) := by
  have A : (∀ x, |x| < R → Lim (terms s x) 0) ↔ Inside s R :=
    ⟨fun h => p259_l20 p (p259_l09 p h),fun h x i => (proposition_3_3_13 (h x i)).1⟩
  exact ⟨A,⟨p259_l20 p,fun h => p259_l09 p (A.mpr h)⟩,
    ⟨fun h => A.mp (fun x i => p259_l62 (h x i)),p259_l29 p⟩⟩

theorem corollary_7_3_9 (h : ∀ n, |terms s a n| ≤ B) : Inside s |a| := by
  intro x i
  obtain ⟨_,t⟩ := (disk h (abs_nonneg _) i).1
  exact ⟨_,point t x (abs_le.mp le_rfl)⟩

theorem corollary_7_3_10 (p : 0 < a)
    (h : ∀ n, pref (fun k => |s k| * a^k) (n+1) ≤ B) : Inside s a := by
  rw [← abs_of_pos p]; apply corollary_7_3_9 (B := B); intro n
  rw [terms,term,abs_mul,abs_pow,abs_of_pos p]
  exact le_trans (Finset.single_le_sum (f := fun k => |s k| * a^k) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))) (h n)

theorem remark_7_3_11 (s : SeqR) :
    ((∀ R > 0, Inside s R) ↔ ∀ x, Conv (terms s x)) ∧
    ((∀ x, Conv (terms s x) → x = 0) ↔ ¬∃ R > 0, Inside s R) := by
  refine ⟨⟨fun h x => h _ (by positivity : 0 < |x|+1) _ (lt_add_one _),fun h _ _ x _ => h x⟩,
    ⟨fun h ⟨R,p,l⟩ => (half_pos p).ne' (h _ (l _ (by rw [abs_of_pos (half_pos p)]; linarith))),
     fun h x l => Classical.byContradiction fun z => h ⟨|x|,abs_pos.mpr z,fun _ i => (diskAt l i).1⟩⟩⟩

abbrev PointSeries := @definition_7_3_1_1
abbrev UniformSeries := @definition_7_3_1_2
abbrev InclusiveAccuracy := @p256_l29
abbrev ColumnBlocks := @proposition_7_3_2_1
abbrev UniformBlocks := @proposition_7_3_2_2
abbrev ColumnComparison := @theorem_7_3_3_1
abbrev UniformComparison := @theorem_7_3_3_2
abbrev PowerPolynomial := @definition_7_3_4
abbrev PowerValue := @definition_7_3_5
abbrev PowerRepresentation := @definition_7_3_12
abbrev RadiusIsNotInput := @example_7_3_6_counterexample
abbrev ScalarGeometric := @example_7_3_6_corrected
abbrev DiskMajorant := @p258_l44
abbrev DiskConvergence := @theorem_7_3_7_1
abbrev ExteriorDivergence := @theorem_7_3_7_2
abbrev CoefficientCutoff := @p259_l09
abbrev CoefficientsToSeries := @p259_l20
abbrev DerivativeNull := @p259_l29
abbrev DerivativeToTerms := @p259_l62
abbrev MainConvergence := @theorem_7_3_8
abbrev BoundedTermsDisk := @corollary_7_3_9
abbrev BoundedAbsoluteDisk := @corollary_7_3_10
abbrev EntireAndIsolated := @remark_7_3_11

end
end Bridger.RealAnalysisConstructive.Chapter07
