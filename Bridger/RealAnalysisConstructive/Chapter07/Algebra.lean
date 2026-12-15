import Bridger.RealAnalysisConstructive.Chapter07.Tests
import Mathlib.Analysis.Polynomial.Basic

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Chapter03 Chapter04
variable {u v : FS} {f g : ℝ → ℝ} {S : Set ℝ} {a b M : ℝ}

lemma envelope {w : SeqR} (t : Lim w 0)
    (h : ∀ᶠ n in atTop, ∀ x ∈ S, |u n x-f x| ≤ w n) : U u f S := by
  intro e p
  exact eventually_atTop.mp ((h.and (t.eventually (gt_mem_nhds p))).mono
    fun n k x i => (k.1 x i).trans k.2.le)

theorem exercise_7_1_4 (u : FS) (f : ℝ → ℝ) (S : Set ℝ) :
    U u f S ↔ ∃ w : SeqR, (∀ n, 0 < w n) ∧ Lim w 0 ∧
      ∀ᶠ n in atTop, ∀ x ∈ S, |u n x-f x| ≤ w n := by
  constructor
  · intro h
    obtain ⟨N,k⟩ := rate_iff.mp h
    let A (n : ℕ) := insert 0 ((Finset.range (n+1)).filter fun i => N (harm i) ≤ n)
    have P (n : ℕ) : (A n).Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
    let m (n : ℕ) := (A n).max' (P n)
    have q (i : ℕ) : 0 < harm i := by unfold harm; positivity
    refine ⟨fun n => harm (m n),fun n => q _,p133_l119.1.comp (tendsto_atTop.2 ?_),?_⟩
    · intro i
      filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N (harm i))] with n j l
      exact Finset.le_max' _ i (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),l⟩))
    filter_upwards [eventually_ge_atTop (N (harm 0))] with n j
    apply k _ (q _)
    have r : m n ∈ A n := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp r with z|z
    · rwa [z]
    exact (Finset.mem_filter.mp z).2
  · rintro ⟨w,_,t,h⟩; exact envelope t h

def spikes (n : ℕ) (x : ℝ) := if x = n then harm n else 0

theorem exercise_7_1_4_pair_counterexample : CauchyU spikes univ ∧
    ¬∃ (s : SeqR) (z : ℝ), Lim s z ∧ ∀ᶠ n in atTop, ∀ m ≥ n, ∀ x ∈ (univ : Set ℝ),
      |spikes n x-spikes m x| ≤ |s n-s m| := by
  have h : U spikes (fun _ => 0) univ := envelope p133_l119.1 (Eventually.of_forall
    fun n x _ => by
      by_cases r : x = (n:ℝ) <;> simp [spikes,r,abs_of_pos (posHarm n),(posHarm n).le])
  refine ⟨proposition_7_1_9 h,?_⟩
  rintro ⟨s,z,l,w⟩
  obtain ⟨N,t⟩ := eventually_atTop.mp ((w.and (l.eventually
    (Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<1/8)))).and (eventually_ge_atTop 4))
  have P := (t N le_rfl).2
  have p : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let y (i : Fin N) := (s (N+i.val)-z+1/8)*(2*N)
  have r (i : Fin N) : 0 ≤ y i ∧ y i < N/2 := by
    have A : dist (s (N+i.val)) z < 1/8 := (t _ (Nat.le_add_right N i.val)).1.2
    rw [Real.dist_eq,abs_lt] at A; unfold y; constructor <;> nlinarith
  let F (i : Fin N) : Fin (N-1) := ⟨⌊y i⌋₊,Nat.floor_lt (r i).1 |>.mpr (by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [(r i).2,show (4:ℝ) ≤ N by exact_mod_cast P])⟩
  have inj : Function.Injective F := by
    suffices ∀ i j, i < j → F i ≠ F j by
      intro i j e; rcases lt_trichotomy i j with l|l|l
      · exact (this i j l e).elim
      · exact l
      exact (this j i l e.symm).elim
    intro i j d e
    have E : ⌊y i⌋₊ = ⌊y j⌋₊ := congrArg Fin.val e
    have A := Nat.floor_le (r i).1
    have B := Nat.lt_floor_add_one (y i)
    rw [E] at A B
    have D : |y i-y j| < 1 := by
      rw [abs_lt]; constructor <;> linarith [Nat.floor_le (r j).1,Nat.lt_floor_add_one (y j)]
    unfold y at D
    rw [← sub_mul,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)*N)] at D
    have E' : N+i.val ≠ N+j.val := by omega
    have Ereal : (↑(N+i.val) : ℝ) ≠ ↑(N+j.val) := by exact_mod_cast E'
    have H := (t (N+i.val) (by omega)).1.1 (N+j.val) (by omega) (N+i.val : ℕ) trivial
    simp only [spikes,if_pos rfl,if_true,if_neg Ereal,sub_zero,
      abs_of_pos (show 0 < harm (N+i.val) by unfold harm; positivity)] at H
    have C : 1/(2*N:ℝ) ≤ harm (N+i.val) := by
      unfold harm; push_cast; apply one_div_le_one_div_of_le (by positivity)
      linarith [show (i.val:ℝ)+1 ≤ N by exact_mod_cast i.isLt]
    exact (not_lt_of_ge (C.trans H)) ((lt_div_iff₀ (by positivity)).mpr D)
  have := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin] at this; omega

theorem exercise_7_1_4_pair_corrected : CauchyU u S ↔ ∃ w : SeqR, Lim w 0 ∧
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ S, |u n x-u m x| ≤ w n+w m := by
  constructor
  · intro h
    obtain ⟨f,k⟩ := proposition_7_1_10 h
    obtain ⟨w,_,l,t⟩ := (exercise_7_1_4 _ _ _).mp k
    obtain ⟨N,r⟩ := eventually_atTop.mp t
    exact ⟨w,l,N,fun n j m d x i => by
      linarith [abs_sub_le (u n x) (f x) (u m x),
        r n j x i,r m d x i,abs_sub_comm (f x) (u m x)]⟩
  rintro ⟨w,l,N,t⟩ e p
  obtain ⟨K,r⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds (half_pos p)))
  exact ⟨max K N,fun n j m d x i => by
    linarith [t n (by omega) m (by omega) x i,r n (by omega),r m (by omega)]⟩

theorem p246_l43 {s : SeqR} (h : Lim s a) (k : ∀ᶠ n in atTop, ∀ m ≥ n,
    ∀ x ∈ S, |u n x-u m x| ≤ |s n-s m|) : CauchyU u S := by
  intro e p
  obtain ⟨N,t⟩ := Metric.cauchySeq_iff.mp h.cauchySeq e p
  obtain ⟨L,w⟩ := eventually_atTop.mp k
  refine ⟨max N L,fun n j m d x i => ?_⟩
  have r := t n (by omega) m (by omega)
  rw [Real.dist_eq] at r
  apply le_trans _ r.le
  rcases le_total n m with o|o
  · exact w n (by omega) m o x i
  rw [abs_sub_comm,abs_sub_comm (s n)]; exact w m (by omega) n o x i

theorem exercise_7_1_16 (P : ℕ → Polynomial ℝ) (h : U (fun n => (P n).eval) f univ) :
    ∃ Q : Polynomial ℝ, Q.eval = f := by
  obtain ⟨N,t⟩ := proposition_7_1_9 h 1 one_pos
  let Q := P (N+1)
  refine ⟨Q+Polynomial.C (f 0-Q.eval 0),funext fun x => ?_⟩
  have k : ∀ᶠ n in atTop, (P n).eval x = Q.eval x+((P n).eval 0-Q.eval 0) := by
    filter_upwards [eventually_gt_atTop N] with n j
    have l : (P n-Q).degree ≤ 0 := by
      by_contra! r
      obtain ⟨y,w⟩ := ((Polynomial.abs_tendsto_atTop (P n-Q) r).eventually
        (eventually_gt_atTop 1)).exists
      rw [Polynomial.eval_sub] at w
      exact (t n j _ (Nat.lt_succ_self _) y trivial).not_gt w
    have E := Polynomial.eq_C_of_degree_le_zero l
    have A := congrArg (Polynomial.eval x) E
    have B := congrArg (Polynomial.eval 0) E
    simp at A B; linarith
  simp only [Polynomial.eval_add,Polynomial.eval_C]
  exact tendsto_nhds_unique (((point h 0 trivial).sub_const (Q.eval 0)).const_add
    (Q.eval x) |>.congr' (k.mono fun _ h => h.symm)) (point h x trivial)

lemma combineU {w : FS} {F : ℝ → ℝ} (h : U u f S) (k : U v g S)
    (A : ℝ) (p : 0 < A) (t : ∀ n x, x ∈ S →
    |w n x-F x| ≤ A*(|u n x-f x|+|v n x-g x|)) : U w F S := by
  intro e q
  obtain ⟨N,r⟩ := h (e/A/2) (by positivity)
  obtain ⟨K,l⟩ := k (e/A/2) (by positivity)
  refine ⟨max N K,fun n j x i => (t n x i).trans ?_⟩
  rw [mul_comm,← le_div_iff₀ p]
  linarith [r n (by omega) x i,l n (by omega) x i]

theorem exercise_7_1_17 (h : U u f S) (k : U v g S) (a b : ℝ) :
    U (fun n x => a*u n x+b*v n x) (fun x => a*f x+b*g x) S := by
  apply combineU h k (|a|+|b|+1) (by positivity)
  intro n x i
  rw [show a*u n x+b*v n x-(a*f x+b*g x) = a*(u n x-f x)+b*(v n x-g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (abs_nonneg _))

theorem exercise_7_1_18 (h : U u f S) (k : U v g S) :
    PW (fun n x => u n x*v n x) (fun x => f x*g x) S :=
  fun x i => (point h x i).mul (point k x i)

theorem exercise_7_1_18_example :
    U (fun n _ => harm n) (fun _ => 0) univ ∧ U (fun _ x => x) id univ ∧
    ¬U (fun n x => harm n*x) (fun _ => 0) univ := by
  refine ⟨envelope p133_l119.1 (Eventually.of_forall fun n _ _ => by
    rw [sub_zero,abs_of_pos (by unfold harm; positivity)]),
    fun e p => ⟨0,fun _ _ _ _ => by simpa using p.le⟩,fun h => ?_⟩
  obtain ⟨N,t⟩ := h 1 one_pos
  have k := t N le_rfl (2*(N+1:ℝ)) trivial
  dsimp only at k
  rw [show harm N*(2*(N+1:ℝ)) = 2 by unfold harm; field_simp] at k
  norm_num at k

theorem exercise_7_1_19 (h : U u f S) (k : U v g S)
    (r : ∀ n x, x ∈ S → |u n x| ≤ M ∧ |v n x| ≤ M) :
    U (fun n x => u n x*v n x) (fun x => f x*g x) S := by
  apply combineU h k (|M|+1) (by positivity)
  intro n x i
  have w : |g x| ≤ M := le_of_tendsto (point k x i).abs (Eventually.of_forall fun n => (r n x i).2)
  rw [show u n x*v n x-f x*g x = g x*(u n x-f x)+u n x*(v n x-g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [(r n x i).1,le_abs_self M]) (abs_nonneg _))

theorem exercise_7_1_20 (h : U u f S) (k : U v g S) (p : 0 < a)
    (r : ∀ n x, x ∈ S → |u n x| ≤ M ∧ a ≤ |v n x|) :
    U (fun n x => u n x/v n x) (fun x => f x/g x) S := by
  simp only [div_eq_mul_inv]
  have l : U (fun n x => (v n x)⁻¹) (fun x => (g x)⁻¹) S := by
    intro e t
    obtain ⟨N,w⟩ := k (e*(a*a)) (by positivity)
    refine ⟨N,fun n j x i => ?_⟩
    have A := (r n x i).2
    have B : a ≤ |g x| := ge_of_tendsto (point k x i).abs (Eventually.of_forall fun n => (r n x i).2)
    have D := abs_pos.mp (p.trans_le A); have E := abs_pos.mp (p.trans_le B)
    rw [show (v n x)⁻¹-(g x)⁻¹ = (g x-v n x)/(v n x*g x) by field_simp <;> ring,
      abs_div,abs_mul,abs_sub_comm,div_le_iff₀ (mul_pos (p.trans_le A) (p.trans_le B))]
    exact (w n j x i).trans (by gcongr)
  exact exercise_7_1_19 h l (M := max M a⁻¹) fun n x i =>
    ⟨le_max_of_le_left (r n x i).1,le_max_of_le_right (by
      simpa only [abs_inv,one_div] using one_div_le_one_div_of_le p (r n x i).2)⟩

abbrev NullEnvelope := @exercise_7_1_4
abbrev SpikePacking := @exercise_7_1_4_pair_counterexample
abbrev CauchyErrors := @exercise_7_1_4_pair_corrected
abbrev ScalarSuffices := @p246_l43
abbrev PolynomialLimit := @exercise_7_1_16
abbrev LinearUniform := @exercise_7_1_17
abbrev ProductPointwise := @exercise_7_1_18
abbrev UnboundedUniformProductFailure := @exercise_7_1_18_example
abbrev BoundedProducts := @exercise_7_1_19
abbrev SeparatedQuotients := @exercise_7_1_20

end
end Bridger.RealAnalysisConstructive.Chapter07
