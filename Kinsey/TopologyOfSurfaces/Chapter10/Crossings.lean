import Kinsey.TopologyOfSurfaces.Chapter10.Rooms

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter04 Set
open scoped Classical
noncomputable section

abbrev XY := ℝ × ℝ

def p214_l10 {J : Type} (C : Cells J XY) (K : Set J) :=
  CellComplex C K ∧ HasDimension C K 1 ∧
  ∀ j ∈ ExactSkeleton C K 1, ∃ x y : XY, x ≠ y ∧ C.core j = openSegment ℝ x y
abbrev StraightEdgeComplex := @p214_l10

def test (m : ℝ) (x : XY) := x.2 - m*x.1

theorem figure_10_9 (v d : Set XY) (hv : v.Finite) (hd : d.Finite)
    (p : XY) (hp : p ∉ v) (hn : (0:XY) ∉ d) :
    ∃ m, (∀ x ∈ v, test m x ≠ test m p) ∧ (∀ y ∈ d, test m y ≠ 0) := by
  let D := d ∪ (fun x => x-p) '' v
  have fin : D.Finite := hd.union (hv.image _)
  obtain ⟨m,hm⟩ := (fin.image (fun x => x.2/x.1)).exists_notMem
  have good (x : XY) (hx : x ∈ D) : test m x ≠ 0 := by
    have h : x ≠ 0 := by
      rintro rfl
      rcases hx with h|⟨y,hy,e⟩
      · exact hn h
      · exact hp (sub_eq_zero.mp e ▸ hy)
    intro he
    have nz : x.1 ≠ 0 := by
      intro e
      apply h
      exact Prod.ext e (by simpa [test,e] using he)
    exact hm ⟨x,hx,(div_eq_iff nz).mpr (sub_eq_zero.mp he)⟩
  refine ⟨m,fun x hx e => good (x-p) (.inr ⟨x,hx,rfl⟩) ?_,fun y hy => good _ (.inl hy)⟩
  simp only [test,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linarith
abbrev GenericLineAvoidsVerticesAndParallelEdges := figure_10_9

theorem p214_l22 {J : Type} [Finite J] (a b : J → XY) (m h : ℝ)
    (transverse : ∀ i, test m (b i - a i) ≠ 0) :
    ({x | test m x = h} ∩ ⋃ i, segment ℝ (a i) (b i)).Finite := by
  let t (i : J) := (h - test m (a i)) / test m (b i - a i)
  let hit (i : J) := (1-t i) • a i + t i • b i
  apply (finite_range hit).subset
  rintro x ⟨hx,hy⟩
  obtain ⟨i,s,u,_,_,hs,rfl⟩ := mem_iUnion.mp hy
  change test m (s • a i + u • b i) = h at hx
  have es : s = 1-u := by linarith
  have e : u = t i := by
    apply (eq_div_iff (transverse i)).mpr
    rw [es] at hx
    simp [test] at hx ⊢
    <;> linarith
  exact ⟨i,by rw [es,e]; rfl⟩
abbrev FiniteLineIntersections := @p214_l22

def crosses (P : Finset ℝ) (s : ℝ) := (P.filter (s < ·)).card

def p215_l02 (P : Finset ℝ) := {s | s ∉ P ∧ Even (crosses P s)}
abbrev EvenRayExterior := p215_l02
def p215_l05 (P : Finset ℝ) := {s | s ∉ P ∧ Odd (crosses P s)}
abbrev OddRayInterior := p215_l05

theorem p215_l08 (P : Finset ℝ) :
    p215_l02 P ∪ p215_l05 P = (P : Set ℝ)ᶜ ∧ Disjoint (p215_l02 P) (p215_l05 P) ∧
    (∀ s, (∀ t ∈ P, t < s) → s ∈ p215_l02 P) := by
  refine ⟨?_,disjoint_left.mpr (fun x h k => (Nat.not_even_iff_odd.mpr k.2) h.2),?_⟩
  · ext s
    simp [p215_l02,p215_l05,← Nat.not_even_iff_odd]
    <;> tauto
  · intro s hs
    refine ⟨fun h => lt_irrefl _ (hs _ h),?_⟩
    have h : P.filter (s < ·) = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun t ht => (hs t ht).not_gt)
    simp [crosses,h]
abbrev RayParityPartition := p215_l08

theorem p215_l10 (P : Finset ℝ) (s : ℝ) (hs : s ∉ P) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      ∀ t ∈ U, t ∉ P ∧ crosses P t = crosses P s := by
  let U (r : ℝ) := if s < r then Iio r else Ioi r
  refine ⟨⋂ r ∈ (P : Set ℝ), U r,isOpen_biInter_finset (fun r _ => ?_),?_,?_⟩
  · unfold U; split
    · exact isOpen_Iio
    · exact isOpen_Ioi
  · refine mem_iInter₂.mpr fun r hr => ?_
    have ne : s ≠ r := fun e => hs (e.symm ▸ hr)
    rcases ne.lt_or_gt with h|h <;> simp [U,h,h.not_gt]
  · intro t ht
    have step (r) (hr : r ∈ P) : (s < r ∧ t < r) ∨ (r ≤ s ∧ r < t) := by
      have h : t ∈ U r := mem_iInter₂.mp ht r hr
      by_cases e : s < r
      · exact .inl ⟨e,by simpa [U,e] using h⟩
      · exact .inr ⟨le_of_not_gt e,by simpa [U,e] using h⟩
    refine ⟨fun h => by rcases step t h with h|h <;> exact lt_irrefl _ h.2,?_⟩
    unfold crosses
    congr 1
    exact Finset.filter_congr fun r hr => by rcases step r hr with h|h <;> grind
abbrev LocalConstancyAlongTransverseLine := p215_l10

theorem p215_l22 (P : Finset ℝ) {s t : ℝ} (hs : s ∈ p215_l02 P)
    (ht : t ∈ p215_l02 P) (le : s ≤ t) : Even (P.filter (fun x => s < x ∧ x < t)).card := by
  let L := P.filter (fun x => s < x ∧ x < t)
  let R := P.filter (t < ·)
  have part : P.filter (s < ·) = L ∪ R := by
    ext x
    have h := ht.1
    simp only [L,R,Finset.mem_filter,Finset.mem_union]
    grind
  have dis : Disjoint L R := Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_filter.mp hx).2.2.not_gt (Finset.mem_filter.mp hy).2
  obtain ⟨a,ha⟩ := hs.2
  obtain ⟨b,hb⟩ := ht.2
  change R.card = _ at hb
  rw [crosses,part,Finset.card_union_of_disjoint dis] at ha
  change Even L.card
  exact ⟨a-b,by omega⟩
abbrev EvenNumberBetweenExteriorPoints := @p215_l22

abbrev Edge := ℂ × ℂ

def raiseThird (e : Edge) : List Edge :=
  let z := (e.2-e.1)/3
  let tip := e.1+z+((1+Real.sqrt 3*Complex.I)/2)*z
  [(e.1,e.1+z),(e.1+z,tip),(tip,e.2-z),(e.2-z,e.2)]

def p216_l09 : ℕ → List Edge
  | 0 => []
  | 1 =>
    let a : ℂ := (1-Real.sqrt 3*Complex.I)/2
    [(0,1),(1,a),(a,0)]
  | n+2 => (p216_l09 (n+1)).flatMap raiseThird
abbrev KochStagesStartingAtTriangle := p216_l09

theorem figure_10_12 (n : ℕ) : (p216_l09 (n+1)).length = 3*4^n := by
  have h (es : List Edge) : (es.flatMap raiseThird).length = es.length*4 := by
    induction es with
    | nil => simp
    | cons e es ih => simp [ih,raiseThird]; omega
  induction n with
  | zero => simp [p216_l09]
  | succ n ih => rw [p216_l09,h,ih,pow_succ,mul_assoc]
abbrev SnowflakeStageEdgeCount := figure_10_12

end
end Kinsey.TopologyOfSurfaces.Chapter10
