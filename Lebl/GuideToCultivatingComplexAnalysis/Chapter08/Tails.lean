import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Uniform

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Chapter02 Chapter03
open scoped Topology
variable {X : Type*} {K : Set X} {f g : ℕ → X → ℂ}

def smallTails (f : ℕ → X → ℂ) (K : Set X) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n : ℕ, N ≤ m → m ≤ n → ∀ z ∈ K,
    (∑ j ∈ Finset.Ico m n, ‖f j z‖) < ε

lemma tailsIff : UniformAbsolute f K ↔ smallTails f K := by
  constructor
  · intro h ε e
    obtain ⟨N,k⟩ := Metric.uniformCauchySeqOn_iff.mp h.2.uniformCauchySeqOn ε e
    refine ⟨N,fun m n a b x hx => ?_⟩
    rw [Finset.sum_Ico_eq_sub _ b]
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using k n (a.trans b) m a x hx)
  intro h
  have c : UniformCauchySeqOn (sums f) atTop K := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    obtain ⟨N,k⟩ := h ε he
    have t (m n) (a : N ≤ m) (b : m ≤ n) x (hx : x ∈ K) : dist (sums f n x) (sums f m x) < ε := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (sumsMono f x b))]
      simpa [Finset.sum_Ico_eq_sub _ b,sums] using k m n a b x hx
    refine ⟨N,fun m a n b x hx => ?_⟩
    rcases le_total m n with l|l
    · rw [dist_comm]; exact t m n a l x hx
    exact t n m b l x hx
  have s (x) (hx : x ∈ K) : Summable (fun j => ‖f j x‖) := by
    obtain ⟨N,t⟩ := h 1 one_pos
    apply summable_of_sum_range_le (c := sums f N x + 1) (fun _ => norm_nonneg _)
    intro n
    change sums f n x ≤ _
    rcases le_total n N with l|l
    · exact (sumsMono f x l).trans (le_add_of_nonneg_right zero_le_one)
    have q := t N n le_rfl l x hx
    rw [Finset.sum_Ico_eq_sub _ l] at q
    unfold sums; linarith
  exact ⟨s,c.tendstoUniformlyOn_of_tendsto fun x hx => (s x hx).hasSum.tendsto_sum_nat⟩

lemma tailCompare (h : UniformAbsolute g K) {B : ℝ} (p : 0 < B)
    (b : ∀ᶠ i in atTop, ∀ x ∈ K, ‖f i x‖ ≤ B * ‖g i x‖) : UniformAbsolute f K := by
  apply tailsIff.mpr
  intro ε e
  obtain ⟨N,t⟩ := tailsIff.mp h (ε/B) (by positivity)
  obtain ⟨M,d⟩ := eventually_atTop.mp b
  refine ⟨max N M,fun m n a l z hz => ?_⟩
  have q := (lt_div_iff₀' p).mp (t m n ((le_max_left _ _).trans a) l z hz)
  rw [Finset.mul_sum] at q
  exact lt_of_le_of_lt (Finset.sum_le_sum fun i hi =>
    d i (((le_max_right _ _).trans a).trans (Finset.mem_Ico.mp hi).1) _ hz) q

lemma tailMajorant {b : ℕ → ℝ} (s : Summable b)
    (d : ∀ᶠ i in atTop, ∀ x ∈ K, ‖f i x‖ ≤ b i) : UniformAbsolute f K := by
  have j := exercise_2_3_8 (fun i (_ : X) => (b i : ℂ)) K s.abs (by simp)
  apply tailCompare j one_pos
  filter_upwards [d] with i hi
  intro z hz
  simpa using (hi z hz).trans (le_abs_self (b i))

variable {U : Set ℂ} {F : ℕ → ℂ → ℂ}

lemma normSeriesOn (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) {S} (s : S ⊆ U) (k : IsCompact S) :
    UniformAbsolute (delta F) S :=
  (p199_l13 k fun i => ((p027_l15 o).mp (d i)).continuousOn.mono s).mp (h S s k)

lemma normalMajorant (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : ∀ S ⊆ U, IsCompact S → ∃ b : ℕ → ℝ, Summable b ∧
      ∀ᶠ i in atTop, ∀ x ∈ S, ‖F i x - 1‖ ≤ b i) : normalProduct F U := by
  intro S s k
  obtain ⟨b,w,v⟩ := h S s k
  exact (p199_l13 k fun i => ((p027_l15 o).mp (d i)).continuousOn.mono s).mpr
    (tailMajorant w v)

def mask (F : ℕ → ℂ → ℂ) (s : Finset ℕ) (i : ℕ) (z : ℂ) :=
  if i ∈ s then 1 else F i z

lemma maskHolo (d : ∀ i, Holomorphic (F i) U) (s : Finset ℕ) (i : ℕ) :
    Holomorphic (mask F s i) U := by
  intro z hz
  by_cases j : i ∈ s
  · have e : mask F s i = fun _ => 1 := funext fun _ => if_pos j
    rw [e]; exact differentiableAt_const _
  have e : mask F s i = F i := funext fun _ => if_neg j
  rw [e]; exact d i z hz

lemma maskNormal (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) (s : Finset ℕ) : normalProduct (mask F s) U := by
  intro K t k
  apply (p199_l13 k fun i => ((p027_l15 o).mp (maskHolo d s i)).continuousOn.mono t).mpr
  apply tailCompare (normSeriesOn o d h t k) one_pos
  exact Eventually.of_forall fun i z _ => by by_cases b : i ∈ s <;> simp [mask,delta,b]

lemma maskSplit (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) (s : Finset ℕ) {z} (hz : z ∈ U) :
    prodValue F z = (∏ i ∈ s, F i z) * prodValue (mask F s) z := by
  have a : HasProd (fun i => if i ∈ s then F i z else 1) (∏ i ∈ s, F i z) := by
    simpa using (hasProd_prod_of_ne_finset_one (s := s)
      (f := fun i => if i ∈ s then F i z else 1) (fun i hi => if_neg hi))
  exact (show HasProd (fun i => F i z) _ from
    (a.mul (prodExists (maskNormal o d h s) hz).hasProd).congr_fun
      (fun i => by by_cases b : i ∈ s <;> simp [mask,b])).tprod_eq

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
