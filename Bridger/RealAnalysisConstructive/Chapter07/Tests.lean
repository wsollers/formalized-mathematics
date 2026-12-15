import Bridger.RealAnalysisConstructive.Chapter07.Uniform

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Chapter03 Chapter04 Real
variable {u v : FS} {S : Set ℝ} {f g : ℝ → ℝ} {M : SeqR} {a b B x r : ℝ}

def sums (u : FS) (n : ℕ) (x : ℝ) := pref (fun i => u i x) n
def US (u : FS) (S : Set ℝ) := ∃ f, U (sums u) f S
def mags (u : FS) (n : ℕ) (x : ℝ) := |u n x|

lemma shifted (u : FS) (f : ℝ → ℝ) (S : Set ℝ) (k : ℕ) :
    U (fun n => u (n+k)) f S ↔ U u f S := by
  constructor
  · intro h e p
    obtain ⟨N,t⟩ := h e p
    refine ⟨N+k,fun n j => ?_⟩
    simpa only [Nat.sub_add_cancel (show k ≤ n by omega)] using t (n-k) (by omega)
  · intro h e p
    obtain ⟨N,t⟩ := h e p
    exact ⟨N,fun n i => t _ (by omega)⟩

lemma major (w : Summable M) (k : ∀ n x, x ∈ S → |u n x| ≤ M n) :
    U (sums u) (fun x => ∑' n, u n x) S :=
  uniform_iff.mpr (tendstoUniformlyOn_tsum_nat w fun n x j => by
    rw [Real.norm_eq_abs]; exact k n x j)

theorem theorem_7_1_19_hint (k : ∀ n x, x ∈ S → |u n x| ≤ M n)
    {m n : ℕ} (l : m ≤ n) (i : x ∈ S) :
    |sums u n x-sums u m x| ≤ pref M n-pref M m := by
  unfold sums pref
  rw [← Finset.sum_Ico_eq_sub _ l,← Finset.sum_Ico_eq_sub _ l]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => k j x i)

theorem theorem_7_1_19 (p : ∀ n, 0 ≤ M n) (h : Conv M)
    (k : ∀ n x, x ∈ S → |u n x| ≤ M n) : US u S ∧ US (mags u) S := by
  obtain ⟨z,l⟩ := h
  have aux (v : FS) (q : ∀ n x, x ∈ S → |v n x| ≤ M n) : US v S := by
    apply proposition_7_1_10
    intro e t
    obtain ⟨N,r⟩ := Metric.cauchySeq_iff.mp l.cauchySeq e t
    refine ⟨N,fun n j m i x s => ?_⟩
    have A := r n j.le m i.le
    rw [Real.dist_eq,abs_lt] at A
    rcases le_total m n with o|o
    · exact (theorem_7_1_19_hint q o s).trans A.2.le
    rw [abs_sub_comm]; exact (theorem_7_1_19_hint q o s).trans (by linarith)
  exact ⟨aux _ k,aux _ fun n x i => by simpa [mags] using k n x i⟩

abbrev exercise_7_1_8 := @theorem_7_1_19

lemma trigMajor (g : ℝ → ℝ) (l : ∀ x, |g x| ≤ 1) (p : 1 < a) :
    let t : FS := fun i x => g ((i+1:ℝ)*x)/(i+1:ℝ)^a
    US t univ ∧ US (mags t) univ := by
  have w := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr p)
  push_cast at w
  apply theorem_7_1_19 (fun n => by positivity) ((positiveSum (fun n => by positivity)).mpr w)
  intro n x _
  rw [abs_div,abs_of_pos (by positivity : 0 < (n+1:ℝ)^a)]
  gcongr; exact l _

theorem example_7_1_20 :
    let t : FS := fun i x => cos ((i+1:ℝ)*x)/(i+1:ℝ)^2
    US t univ ∧ US (mags t) univ := by
  simpa [Real.rpow_two] using trigMajor cos abs_cos_le_one (by norm_num : (1:ℝ)<2)

theorem exercise_7_1_7 (p : 2 ≤ a) :
    let t : FS := fun i x => sin ((i+1:ℝ)*x)/(i+1:ℝ)^a
    US t univ ∧ US (mags t) univ := trigMajor sin abs_sin_le_one (by linarith)

theorem exercise_7_1_11_counterexample :
    ∃ a : SeqR, Absolute a ∧ ¬∃ z, Lim (fun n => ∑ _k ∈ Finset.range (n+1),
      a n*sin (n*(2*π/3))) z := by
  classical
  let g := fun j : ℕ => 2^j
  let a : SeqR := (Set.range g).indicator (fun n => 1/(n:ℝ))
  have A (j) : a (g j) = 1/(g j:ℝ) := indicator_of_mem (mem_range_self j) _
  have G : StrictMono g := pow_right_strictMono₀ (by decide : (1:ℕ)<2)
  refine ⟨a,absolute_iff.mpr ((G.injective.summable_iff
    (show ∀ n ∉ Set.range g, a n = 0 from fun _ h => indicator_of_notMem h _)).mp ?_),?_⟩
  · simpa [Function.comp_def,A,g,one_div,inv_pow] using
      (hasSum_geometric_of_abs_lt_one (by norm_num : |(2:ℝ)⁻¹| < 1)).summable
  let x := 2*π/3
  have H (j) : cos (g j*x) = -1/2 ∧ sin (g j*x) = (-1)^j*sin x := by
    induction j with
    | zero =>
      simp [g]; unfold x
      rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]; ring
    | succ j ih =>
      rw [show g (j+1) = 2*g j by unfold g; rw [pow_succ,mul_comm],Nat.cast_mul,Nat.cast_ofNat,
        mul_assoc,cos_two_mul,sin_two_mul,ih.1,ih.2,pow_succ]; constructor <;> ring
  rintro ⟨z,t⟩
  have l := t.comp G.tendsto_atTop
  have E (j) : (∑ _k ∈ Finset.range (g j+1), a (g j)*sin (g j*x)) =
      (1+1/(g j:ℝ))*((-1)^j*sin x) := by
    have p : 0 < g j := by unfold g; positivity
    simp [A,(H j).2]; field_simp <;> ring
  have P : 0 < sin x := sin_pos_of_pos_of_lt_pi (by unfold x; positivity) (by unfold x; linarith [pi_pos])
  have u := tendsto_atTop_mono (fun i : ℕ => show i ≤ 2*i by omega) tendsto_id
  have v := tendsto_atTop_mono (fun i : ℕ => show i ≤ 2*i+1 by omega) tendsto_id
  have L : sin x ≤ z := by
    apply ge_of_tendsto (l.comp u)
    apply Eventually.of_forall; intro j
    change sin x ≤ ∑ _k ∈ Finset.range (g (2*j)+1), a (g (2*j))*sin (g (2*j)*x)
    rw [E,pow_mul]; norm_num; nlinarith [mul_nonneg (show 0 ≤ (g (2*j):ℝ)⁻¹ by positivity) P.le]
  have K : z ≤ 0 := by
    apply le_of_tendsto (l.comp v)
    apply Eventually.of_forall; intro j
    change (∑ _k ∈ Finset.range (g (2*j+1)+1), a (g (2*j+1))*sin (g (2*j+1)*x)) ≤ 0
    rw [E,pow_succ,pow_mul]; norm_num; positivity
  linarith

theorem exercise_7_1_11_corrected (h : Absolute M) : US (fun n x => M n*sin (n*x)) univ := by
  apply (theorem_7_1_19 (fun n => abs_nonneg (M n)) h ?_).1
  intro n x _; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem theorem_7_1_21_hint {a b : SeqR} (h : boundedPrefixes b B) (p : ∀ i, 0 ≤ a i)
    (k : Antitone a) {m n : ℕ} (l : m ≤ n) :
    |pref (fun i => a i*b i) (n+1)-pref (fun i => a i*b i) (m+1)| ≤ 2*B*a m := by
  have t : |pref (diffs a b) n-pref (diffs a b) m| ≤ B*(a m-a n) := by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have s : |diffs a b n| ≤ B*(a n-a (n+1)) := by
        rw [diffs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (k (Nat.le_succ n)))]
        exact mul_le_mul_of_nonneg_right (h _) (sub_nonneg.mpr (k (Nat.le_succ n)))
      rw [step,add_sub_right_comm]
      linarith [abs_add_le (pref (diffs a b) n-pref (diffs a b) m) (diffs a b n)]
  have r (i : ℕ) : |a i*pref b (i+1)| ≤ a i*B := by
    rw [abs_mul,abs_of_nonneg (p _)]; exact mul_le_mul_of_nonneg_left (h _) (p _)
  rw [exercise_3_3_12_a,exercise_3_3_12_a,abs_le]
  constructor <;> linarith [abs_le.mp t,abs_le.mp (r n),abs_le.mp (r m)]

theorem theorem_7_1_21 (k : ∀ x ∈ S, boundedPrefixes (fun i => u i x) B)
    (h : U v (fun _ => 0) S) (d : ∀ n x, x ∈ S → v (n+1) x ≤ v n x) :
    US (fun i x => v i x*u i x) S := by
  let t : FS := fun i x => v i x*u i x
  suffices CauchyU (fun n => sums t (n+1)) S by
    obtain ⟨f,l⟩ := proposition_7_1_10 this
    exact ⟨f,(shifted _ _ _ 1).mp l⟩
  intro e p
  obtain ⟨N,w⟩ := h (e/(2*(|B|+1))) (by positivity)
  refine ⟨N,fun n j m l x i => ?_⟩
  have q : Antitone (fun n => v n x) := antitone_nat_of_succ_le fun n => d n x i
  have r (n : ℕ) : 0 ≤ v n x := le_of_tendsto (point h x i)
    ((eventually_ge_atTop n).mono fun _ z => q z)
  have A (n m : ℕ) (z : m ≤ n) (y : N < m) :
      |sums t (n+1) x-sums t (m+1) x| ≤ e := by
    apply (theorem_7_1_21_hint (k x i) r q z).trans
    have s := w m y.le x i
    rw [sub_zero,abs_of_nonneg (r _),le_div_iff₀ (by positivity)] at s
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (r m),r m]
  rcases le_total m n with o|o
  · exact A n m o l
  rw [abs_sub_comm]; exact A m n o j

abbrev exercise_7_1_9 := @theorem_7_1_21

lemma unitBound (i : x ∈ Icc a b) : |x| ≤ max |a| |b| := by
  rw [abs_le]; constructor <;> linarith [i.1,i.2,le_abs_self b,neg_le_abs a,
    le_max_left |a| |b|,le_max_right |a| |b|]

lemma diskGeo (p : 0 ≤ r) (q : r < 1) (k : ∀ x ∈ S, |x| ≤ r) : U geo pole S := by
  have t := major (u := fun n x => x^n) (summable_geometric_of_lt_one p q)
    (S := S) (fun n x i => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (k x i) _)
  intro e z
  obtain ⟨N,w⟩ := t e z
  refine ⟨N,fun n j x i => ?_⟩
  simpa [sums,pref,geo,pole,(hasSum_geometric_of_abs_lt_one ((k x i).trans_lt q)).tsum_eq,
    one_div] using w (n+1) (by omega) x i

theorem example_7_1_7 (p : -1 < a) (q : b < 1) : U geo pole (Icc a b) := by
  by_cases o : a ≤ b
  · exact diskGeo (le_max_of_le_left (abs_nonneg a))
      (max_lt (abs_lt.mpr ⟨p,o.trans_lt q⟩) (abs_lt.mpr ⟨p.trans_le o,q⟩)) (fun _ => unitBound)
  exact fun _ _ => ⟨0,fun _ _ _ i => (o (i.1.trans i.2)).elim⟩

abbrev exercise_7_1_1 := @example_7_1_7
abbrev exercise_7_1_15_a := @example_7_1_7

lemma noPole (h : ∀ n, ∃ B, ∀ x ∈ Ioo (0:ℝ) 1, u n x ≤ B)
    (s : Ioo (0:ℝ) 1 ⊆ S) : ¬ U u pole S := by
  intro t
  obtain ⟨N,k⟩ := t 1 one_pos
  obtain ⟨B,l⟩ := h N
  let x := 1-1/(|B|+2)
  have i : x ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [abs_nonneg B])),
      sub_lt_self _ (by positivity)⟩
  have r : pole x = |B|+2 := by simp [pole,x]
  have a := k N le_rfl x (s i)
  rw [r] at a
  linarith [l x i,le_abs_self B,abs_le.mp a]

lemma geoBound (n : ℕ) (i : x ∈ Ioo (0:ℝ) 1) : geo n x ≤ n+1 := by
  simpa [geo] using Finset.sum_le_sum (s := Finset.range (n+1))
    (fun j _ => pow_le_one₀ i.1.le i.2.le (n := j))

theorem p241_l23 : ¬U geo pole (Ioo (-1) 1) :=
  noPole (fun n => ⟨_,fun _ => geoBound n⟩) (Ioo_subset_Ioo_left (by norm_num))

abbrev MajorantTailHint := @theorem_7_1_19_hint
abbrev WeierstrassTest := @theorem_7_1_19
abbrev MajorantExercise := @exercise_7_1_8
abbrev SquareCosineTest := @example_7_1_20
abbrev SinePowerTest := @exercise_7_1_7
abbrev RepeatedFrequencyFailure := @exercise_7_1_11_counterexample
abbrev AbsoluteCoefficients := @exercise_7_1_11_corrected
abbrev DirichletTailHint := @theorem_7_1_21_hint
abbrev UniformDirichlet := @theorem_7_1_21
abbrev DirichletExercise := @exercise_7_1_9
abbrev InteriorGeometric := @example_7_1_7
abbrev GeometricExercise := @exercise_7_1_1
abbrev GeometricReview := @exercise_7_1_15_a
abbrev WholeGeometricFailure := @p241_l23

end
end Bridger.RealAnalysisConstructive.Chapter07
