import Wilansky.TopologyForAnalysis.Chapter11.Chains
import Wilansky.TopologyForAnalysis.Chapter11.Gauges
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity
variable {X : Type*}

section
variable [PseudoMetricSpace X] {r : ℝ} {A B : Set X} {x y : X}

private def steps (r : ℝ) (n : ℕ) (A : Set X) := (Expansion (DistanceStrip r))^[n] A

private theorem advance {n : ℕ} (hit : x ∈ steps r n A) (near : dist x y < r) :
    y ∈ steps r (n+1) A := by
  unfold steps
  rw [Function.iterate_succ_apply']
  exact expanded.mpr ⟨x,hit,near⟩

private theorem farther (positive : 0 < r) : Monotone (fun n => steps r n A) :=
  monotone_nat_of_le_succ fun _ z hit => advance hit (by simpa using positive)

private theorem larger (n : ℕ) (inside : A ⊆ B) : steps r n A ⊆ steps r n B := by
  induction n with
  | zero => exact inside
  | succ n previous =>
    intro z hit
    unfold steps at hit
    rw [Function.iterate_succ_apply'] at hit
    obtain ⟨w,access,near⟩ := expanded.mp hit
    exact advance (previous access) near

private theorem returnPath {n m : ℕ} {z : X}
    (first : x ∈ steps r n A) (last : x ∈ steps r m {z}) : z ∈ steps r (n+m) A := by
  induction m generalizing x n with
  | zero =>
    have same : x = z := last
    exact same ▸ first
  | succ m previous =>
    unfold steps at last
    rw [Function.iterate_succ_apply'] at last
    obtain ⟨w,access,near⟩ := expanded.mp last
    rw [show n + (m+1) = n+1+m by omega]
    exact previous (advance first ((dist_comm _ _).trans_lt near)) access

private theorem centerIn (positive : 0 < r) (a : X) (n : ℕ) : a ∈ steps r n {a} :=
  farther positive (Nat.zero_le n) (show a ∈ steps r 0 {a} from rfl)

private def ramp (r : ℝ) (S : Set X) (x : X) := max 0 (r - Metric.infDist x S)
private def height (r : ℝ) (a x : X) : ℕ → ℝ
  | 0 => 0
  | n+1 => height r a x n + ramp r (steps r n {a}) x

private theorem rampBound (x y : X) (S : Set X) :
    ramp r S x ≤ ramp r S y + dist x y := by
  have bound := Metric.infDist_le_infDist_add_dist (s := S) (x := y) (y := x)
  rw [dist_comm y x] at bound
  unfold ramp
  exact max_le (add_nonneg (le_max_left _ _) dist_nonneg)
    (by linarith [le_max_right (0:ℝ) (r - Metric.infDist y S)])

private theorem outsideRamp (positive : 0 < r) {a : X} {n : ℕ}
    (outside : x ∉ steps r (n+1) {a}) : ramp r (steps r n {a}) x = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  apply (Metric.le_infDist ⟨a,centerIn positive a n⟩).mpr
  intro z hit
  exact le_of_not_gt fun near => outside (advance hit ((dist_comm _ _).trans_lt near))

private theorem zeroOutside (positive : 0 < r) {a : X} {n : ℕ}
    (outside : x ∉ steps r n {a}) : height r a x n = 0 := by
  induction n with
  | zero => rfl
  | succ n previous =>
    rw [height,outsideRamp positive outside,add_zero]
    exact previous fun hit => outside (farther positive (Nat.le_succ _) hit)

private theorem heightNonnegative (r : ℝ) (a x : X) (n : ℕ) : 0 ≤ height r a x n := by
  induction n with
  | zero => exact le_rfl
  | succ n previous => exact add_nonneg previous (le_max_left _ _)

private theorem peak (positive : 0 < r) (a : X) (n : ℕ) : height r a a n = n * r := by
  induction n with
  | zero => simp [height]
  | succ n previous =>
    rw [height,previous,ramp,Metric.infDist_zero_of_mem (centerIn positive a n),sub_zero,
      max_eq_right positive.le,Nat.cast_succ,add_mul,one_mul]

private theorem outerLayer (near : dist x y < r) {a : X} {n : ℕ}
    (outside : y ∉ steps r n {a}) : height r a x n ≤ dist x y := by
  cases n with
  | zero => exact dist_nonneg
  | succ n =>
    have positive := dist_nonneg.trans_lt near
    have miss : x ∉ steps r n {a} := fun hit => outside (advance hit near)
    rw [height,zeroOutside positive miss,zero_add]
    simpa only [outsideRamp positive outside,zero_add] using
      (rampBound (r := r) x y (steps r n {a}))

private theorem slope (a : X) (near : dist x y < r) (n : ℕ) :
    height r a x n ≤ height r a y n + 2 * dist x y := by
  induction n with
  | zero => simp only [height,zero_add]; positivity
  | succ n previous =>
    rw [height,height]
    by_cases hy : y ∈ steps r n {a}
    · by_cases hx : x ∈ steps r n {a}
      · unfold ramp
        rw [Metric.infDist_zero_of_mem hx,Metric.infDist_zero_of_mem hy]
        linarith
      have zero := zeroOutside (dist_nonneg.trans_lt near) hx
      linarith [heightNonnegative r a y n,rampBound (r := r) x y (steps r n {a}),
        dist_nonneg (x := x) (y := y)]
    linarith [outerLayer near hy,heightNonnegative r a y n,rampBound (r := r) x y (steps r n {a})]

private theorem escapeTest (positive : 0 < r) {S : Set X}
    (escape : ∀ F : Set X, F.Finite → ∀ n : ℕ, ∃ x ∈ S, x ∉ steps r (n+1) F) :
    ∃ f : X → ℝ, UniformContinuous f ∧ ¬ Bornology.IsBounded (f '' S) := by
  classical
  let later := fun p q : ℕ × X => p.1 < q.1 ∧
    Disjoint (steps r p.1 {p.2}) (steps r q.1 {q.2})
  have chooseNext (points : Finset (ℕ × X)) (_ : ∀ p ∈ points, p.2 ∈ S) :
      ∃ q : ℕ × X, q.2 ∈ S ∧ ∀ p ∈ points, later p q := by
    let n := points.sup Prod.fst + 1
    let F := Prod.snd '' (points : Set (ℕ × X))
    obtain ⟨z,hit,miss⟩ := escape F (points.finite_toSet.image _) (n+n)
    refine ⟨(n,z),hit,fun p member => ?_⟩
    have smaller : p.1 < n := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) member)
    refine ⟨smaller,disjoint_left.mpr fun x first last => miss ?_⟩
    have subset : {p.2} ⊆ F := singleton_subset_iff.mpr ⟨p,member,rfl⟩
    exact farther positive (show p.1 + n ≤ n+n+1 by omega) (returnPath (larger _ subset first) last)
  obtain ⟨points,inside,ordered⟩ := exists_seq_of_forall_finset_exists
    (fun p : ℕ × X => p.2 ∈ S) later chooseNext
  let size := fun i => (points i).1
  let center := fun i => (points i).2
  let region := fun i => steps r (size i) {center i}
  let hill := fun (i : ℕ) x => height r (center i) x (size i)
  have maximum (x : X) : ∃ i, ∀ j, hill j x ≤ hill i x := by
    by_cases covered : ∃ i, x ∈ region i
    · obtain ⟨i,hit⟩ := covered
      refine ⟨i,fun j => ?_⟩
      rcases lt_trichotomy i j with before | equal | after
      · have outside : x ∉ region j := disjoint_left.mp (ordered i j before).2 hit
        exact (zeroOutside positive outside).trans_le (heightNonnegative _ _ _ _)
      · rw [equal]
      · have outside : x ∉ region j := disjoint_left.mp (ordered j i after).2.symm hit
        exact (zeroOutside positive outside).trans_le (heightNonnegative _ _ _ _)
    · exact ⟨0,fun j => (zeroOutside positive (show x ∉ region j from fun h =>
        covered ⟨j,h⟩)).trans_le (heightNonnegative _ _ _ _)⟩
  choose index maximal using maximum
  let f := fun x => hill (index x) x
  have estimate (x y : X) (near : dist x y < r) : f x ≤ f y + 2 * dist x y :=
    (slope (center (index x)) near (size (index x))).trans
      (add_le_add_left (maximal y (index x)) _)
  refine ⟨f,Metric.uniformContinuous_iff.mpr ?_,fun bounded => ?_⟩
  · intro ε pos
    refine ⟨min r (ε/2),by positivity,fun {x y} close => ?_⟩
    obtain ⟨near,short⟩ := lt_min_iff.mp close
    have reverse := estimate y x ((dist_comm y x).trans_lt near)
    rw [dist_comm y x] at reverse
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [estimate x y near]
  obtain ⟨M,bound⟩ := bounded.bddAbove
  obtain ⟨i,big⟩ := exists_nat_gt (M / r)
  have increasing : StrictMono size := fun _ _ less => (ordered _ _ less).1
  have large : M < (size i : ℝ)*r := (div_lt_iff₀ positive).mp
    (big.trans_le (Nat.cast_le.mpr (increasing.id_le i)))
  exact large.not_ge ((peak positive (center i) (size i)).symm.trans_le
    ((maximal (center i) i).trans (bound ⟨_,inside i,rfl⟩)))
end

theorem problem_11_3_207_reverse [u : UniformSpace X] {S : Set X}
    (bounded : ∀ f : X → ℝ, UniformContinuous f → Bornology.IsBounded (f '' S)) :
    ChainBounded S := by
  intro U member
  obtain ⟨d,coarse,large⟩ := lemma_11_5_2 member
  obtain ⟨r,positive,inside⟩ := (@Metric.uniformity_basis_dist X d).mem_iff.mp large
  let V := @DistanceStrip X d r
  have grow (n : ℕ) (F : Set X) : (Expansion V)^[n] F ⊆ (Expansion U)^[n] F := by
    induction n with
    | zero => exact Subset.rfl
    | succ n previous =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      intro x hit
      obtain ⟨y,access,close⟩ := expanded.mp hit
      exact expanded.mpr ⟨y,previous access,inside close⟩
  by_contra failure
  have escape (F : Set X) (finite : F.Finite) (n : ℕ) : ∃ x ∈ S, x ∉ (Expansion V)^[n+1] F :=
    not_subset.mp fun covered => failure ⟨F,finite,n,covered.trans (grow _ _)⟩
  obtain ⟨f,uniform,unbounded⟩ := @escapeTest X d r positive S escape
  exact unbounded (bounded f (uniformContinuous_iff_le_comap.mpr
    (coarse.trans (uniformContinuous_iff_le_comap.mp uniform))))
abbrev UniformRealTestsDetectChainBoundedness := @problem_11_3_207_reverse -- 239:31-32 Metric.le_infDist exists_seq_of_forall_finset_exists
end Wilansky.TopologyForAnalysis.Chapter11
