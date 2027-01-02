import Kinsey.TopologyOfSurfaces.Chapter05.SphereShells

/-! Graphs drawn with straight edges in the plane, and the first two examples of Figure 4.4: a
graph in the shape of a deer, and an open book. That edges do not cross is checked by a line
between each two of them. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter02 Set Function Topology Metric

section Drawing
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- A linear function on the plane with integer coefficients. -/
def lineValue (c : ℤ × ℤ × ℤ) (q : ℤ × ℤ) : ℤ := c.1 * q.1 + c.2.1 * q.2 + c.2.2

/-- The points of `s` lie on the nonnegative side of a line, and only common points lie on it. -/
def OnSide (P : V → ℤ × ℤ) (s t : Finset V) (c : ℤ × ℤ × ℤ) : Prop :=
  ∀ v ∈ s, 0 ≤ lineValue c (P v) ∧ (v ∉ t → 0 < lineValue c (P v))

instance (P : V → ℤ × ℤ) (s t : Finset V) (c) : Decidable (OnSide P s t c) := by
  unfold OnSide; infer_instance

/-- The two ends of an edge. -/
def pair (e : V × V) : Finset V := {e.1,e.2}

/-- The ends of an edge are different points, and `c i j` is a line with the edge `i` on one side
and the edge `j` on the other. Only common vertices lie on it. -/
def NoCrossing (P : V → ℤ × ℤ) (e : Fin m → V × V) (c : Fin m → Fin m → ℤ × ℤ × ℤ) : Prop :=
  (∀ i, P (e i).1 ≠ P (e i).2) ∧ ∀ i j, i ≠ j →
    OnSide P (pair (e i)) (pair (e j)) (c i j) ∧
    OnSide P (pair (e j)) (pair (e i)) (-c i j)

instance (P : V → ℤ × ℤ) (e : Fin m → V × V) (c) : Decidable (NoCrossing P e c) := by
  unfold NoCrossing; infer_instance

lemma value_neg (c : ℤ × ℤ × ℤ) (q : ℤ × ℤ) : lineValue (-c) q = -lineValue c q := by
  simp only [lineValue,Prod.fst_neg,Prod.snd_neg]; ring

noncomputable section

def planePoint (P : V → ℤ × ℤ) (v : V) : ℝ × ℝ := ((P v).1,(P v).2)

/-- The edges of a graph with their ends. -/
def graphSets (e : Fin m → V × V) : Set (Finset V) :=
  {s | s.Nonempty ∧ ∃ i, s ⊆ pair (e i)}

omit [Fintype V] in
lemma graph_family (e : Fin m → V × V) : Family (graphSets e) :=
  ⟨fun _ h => h.1,fun _ h _ sub hn => ⟨hn,h.2.imp fun _ k => sub.trans k⟩⟩

omit [DecidableEq V] in
private lemma value_sum (P : V → ℤ × ℤ) (c : ℤ × ℤ × ℤ) {x : V → ℝ} (hx : ∑ v, x v = 1) :
    ∑ v, x v * (lineValue c (P v) : ℝ) =
      c.1 * (place (planePoint P) x).1 + c.2.1 * (place (planePoint P) x).2 + c.2.2 := by
  have a : (place (planePoint P) x).1 = ∑ v, x v * ((P v).1 : ℝ) := by
    simp [place,Prod.fst_sum,planePoint]
  have b : (place (planePoint P) x).2 = ∑ v, x v * ((P v).2 : ℝ) := by
    simp [place,Prod.snd_sum,planePoint]
  rw [a,b,Finset.mul_sum,Finset.mul_sum,← mul_one (c.2.2 : ℝ),← hx,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [lineValue]; push_cast; ring

private lemma two_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] {x : V → ℝ} {a b : V} (ab : a ≠ b)
    (off : ∀ v, v ∉ pair (a,b) → x v = 0) (f : V → M) :
    ∑ v, x v • f v = x a • f a + x b • f b :=
  Fintype.sum_eq_add a b ab fun v hv => by
    rw [off v (by simp [pair,hv.1,hv.2]),zero_smul]

/-- A graph drawn without crossings is a complex, and its space is the union of its edges. -/
theorem drawn_graph (P : V → ℤ × ℤ) (e : Fin m → V × V) (c : Fin m → Fin m → ℤ × ℤ × ℤ)
    (h : NoCrossing P e c) :
    CellComplex (drawnCells (planePoint P)) (graphSets e) ∧
    Realization (drawnCells (planePoint P)) (graphSets e) =
      ⋃ i, segment ℝ (planePoint P (e i).1) (planePoint P (e i).2) := by
  have ends (i) : (e i).1 ≠ (e i).2 := fun k => h.1 i (congrArg P k)
  have same {i} {x y : V → ℝ} (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V)
      (ox : ∀ v, v ∉ pair (e i) → x v = 0)
      (oy : ∀ v, v ∉ pair (e i) → y v = 0)
      (k : place (planePoint P) x = place (planePoint P) y) : x = y := by
    have sx := two_sum (ends i) ox fun _ => (1 : ℝ)
    have sy := two_sum (ends i) oy fun _ => (1 : ℝ)
    simp only [smul_eq_mul,mul_one] at sx sy
    rw [hx.2] at sx
    rw [hy.2] at sy
    unfold place at k
    rw [two_sum (ends i) ox,two_sum (ends i) oy] at k
    have k1 := congrArg Prod.fst k
    have k2 := congrArg Prod.snd k
    simp only [planePoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at k1 k2
    have a : x (e i).1 = y (e i).1 := by
      by_contra n
      have n : x (e i).1 - y (e i).1 ≠ 0 := sub_ne_zero.mpr n
      refine h.1 i (Prod.ext ?_ ?_)
      · have : (x (e i).1 - y (e i).1) * (((P (e i).1).1 : ℝ) - (P (e i).2).1) = 0 := by
          linear_combination k1 - ((P (e i).2).1 : ℝ) * (sy - sx)
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left n)
      · have : (x (e i).1 - y (e i).1) * (((P (e i).1).2 : ℝ) - (P (e i).2).2) = 0 := by
          linear_combination k2 - ((P (e i).2).2 : ℝ) * (sy - sx)
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left n)
    funext v
    by_cases hv : v ∈ pair (e i)
    · rcases Finset.mem_insert.mp hv with r | r
      · rw [r,a]
      · rw [Finset.mem_singleton.mp r]; linarith
    · rw [ox v hv,oy v hv]
  have inj : InjOn (place (planePoint P)) (Realization (flatCells V) (graphSets e)) := by
    rw [flat_fills (graph_family e)]
    rintro x ⟨hx,s,⟨-,i,hi⟩,ox⟩ y ⟨hy,t,⟨-,j,hj⟩,oy⟩ k
    replace ox (v) (hv : v ∉ pair (e i)) : x v = 0 := ox v fun a => hv (hi a)
    replace oy (v) (hv : v ∉ pair (e j)) : y v = 0 := oy v fun a => hv (hj a)
    by_cases ij : i = j
    · subst ij; exact same hx hy ox oy k
    have c1 := (h.2 i j ij).1
    have c2 := (h.2 i j ij).2
    simp only [OnSide,value_neg,Left.nonneg_neg_iff,Left.neg_pos_iff] at c2
    generalize c i j = d at c1 c2
    have px (v) : 0 ≤ x v * (lineValue d (P v) : ℝ) := by
      by_cases hv : v ∈ pair (e i)
      · exact mul_nonneg (hx.1 v) (by exact_mod_cast (c1 v hv).1)
      · rw [ox v hv,zero_mul]
    have py (v) : y v * (lineValue d (P v) : ℝ) ≤ 0 := by
      by_cases hv : v ∈ pair (e j)
      · exact mul_nonpos_of_nonneg_of_nonpos (hy.1 v) (by exact_mod_cast (c2 v hv).1)
      · rw [oy v hv,zero_mul]
    have eq := (value_sum P d hx.2).trans ((congrArg (fun q : ℝ × ℝ => (d.1 : ℝ) * q.1 + d.2.1 * q.2 + d.2.2) k).trans
      (value_sum P d hy.2).symm)
    have zy : ∑ v, y v * (lineValue d (P v) : ℝ) = 0 :=
      le_antisymm (Finset.sum_nonpos fun v _ => py v) (eq ▸ Finset.sum_nonneg fun v _ => px v)
    have oy' (v) (hv : v ∉ pair (e i)) : y v = 0 := by
      by_cases hj : v ∈ pair (e j)
      · have z := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => py v).mp zy v (Finset.mem_univ v)
        refine (mul_eq_zero.mp z).resolve_right fun z => ?_
        exact ((c2 v hj).2 hv).ne (by exact_mod_cast z)
      · exact oy v hj
    exact same hx hy ox oy' k
  have d := drawn_complex (planePoint P) (graph_family e) inj
  refine ⟨d.1,d.2.trans ?_⟩
  rw [flat_fills (graph_family e)]
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x,⟨hx,s,⟨-,i,hi⟩,ox⟩,rfl⟩
    replace ox (v) (hv : v ∉ pair (e i)) : x v = 0 := ox v fun a => hv (hi a)
    have sx := two_sum (ends i) ox fun _ => (1 : ℝ)
    simp only [smul_eq_mul,mul_one] at sx
    exact ⟨i,x (e i).1,x (e i).2,hx.1 _,hx.1 _,sx.symm.trans hx.2,(two_sum (ends i) ox _).symm⟩
  · rintro ⟨i,a,b,ha,hb,ab,rfl⟩
    let x : V → ℝ := fun v => if v = (e i).1 then a else if v = (e i).2 then b else 0
    have off (v) (hv : v ∉ pair (e i)) : x v = 0 := by
      simp only [pair,Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      simp [x,hv.1,hv.2]
    have xa : x (e i).1 = a := if_pos rfl
    have xb : x (e i).2 = b := (if_neg (ends i).symm).trans (if_pos rfl)
    have sx := two_sum (ends i) off fun _ => (1 : ℝ)
    simp only [smul_eq_mul,mul_one,xa,xb] at sx
    refine ⟨x,⟨⟨fun v => ?_,sx.trans ab⟩,_,⟨⟨_,Finset.mem_insert_self _ _⟩,i,Finset.Subset.refl _⟩,off⟩,?_⟩
    · change 0 ≤ ite _ _ _
      split_ifs <;> first | assumption | exact le_rfl
    · exact (two_sum (ends i) off _).trans (by rw [xa,xb])

lemma graph_count (P : V → ℤ × ℤ) (e : Fin m → V × V) (k : ℕ) :
    cellCount (drawnCells (planePoint P)) (graphSets e) k = (Finset.univ.filter
      fun s : Finset V => (s.Nonempty ∧ ∃ i, s ⊆ pair (e i)) ∧ s.card - 1 = k).card := by
  refine cell_count _ fun s => ?_
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _,h⟩,fun h => h.2⟩

end
end Drawing

/-- Head, muzzle, two antlers, shoulder, rump, tail and four feet. -/
def deerPoint : Fin 11 → ℤ × ℤ :=
  ![(-18,33),(-55,33),(-37,49),(-18,49),(0,0),(55,0),(75,18),(-19,-31),(0,-35),(36,-34),(55,-35)]

def deerEdge : Fin 10 → Fin 11 × Fin 11 :=
  ![(0,1),(0,2),(0,3),(0,4),(4,7),(4,8),(4,5),(5,9),(5,10),(5,6)]

private def deerLine : Fin 10 → Fin 10 → ℤ × ℤ × ℤ :=
  ![
    ![(0,0,0),(-4,-68,2172),(-42,-32,300),(-36,-8,-384),(28,48,-22),(-4,0,-36),(-36,-8,-192),
      (-74,74,148),(0,4,-66),(-36,40,6)],
    ![(4,68,-2172),(0,0,0),(-70,-38,-6),(-34,2,-678),(26,28,-205),(32,32,-192),(-72,-32,-120),
      (-38,32,175),(-32,32,64),(-36,40,6)],
    ![(42,32,-300),(70,38,6),(0,0,0),(32,32,-480),(38,30,-153),(32,32,-240),(-36,-12,-30),
      (-36,38,39),(-32,32,64),(-36,40,6)],
    ![(36,8,384),(34,-2,678),(-32,-32,480),(0,0,0),(-28,26,0),(-4,36,0),(-44,36,0),(-2,74,55),
      (-4,36,110),(-44,146,336)],
    ![(-28,-48,22),(-26,-28,205),(-38,-30,153),(-26,-28,0),(0,0,0),(-38,8,0),(-48,-38,0),
      (-6,0,108),(-32,-48,40),(-2,-102,55)],
    ![(4,0,36),(-32,-32,192),(-32,-32,240),(4,-36,0),(38,-8,0),(0,0,0),(-40,-70,0),(-2,-2,2),
      (-40,-40,400),(-4,-76,110)],
    ![(36,8,192),(72,32,120),(36,12,30),(44,-36,0),(48,38,0),(40,70,0),(0,0,0),(-4,30,220),
      (-40,70,2200),(-4,-76,220)],
    ![(74,-74,-148),(38,-32,-175),(36,-38,-39),(2,-74,-55),(6,0,-108),(2,2,-2),(4,-30,-220),
      (0,0,0),(-38,2,2090),(2,-32,-110)],
    ![(0,-4,66),(32,-32,-64),(32,-32,-64),(4,-36,-110),(32,48,-40),(40,40,-400),(40,-70,-2200),
      (38,-2,-2090),(0,0,0),(0,-70,0)],
    ![(36,-40,-6),(36,-40,-6),(36,-40,-6),(44,-146,-336),(2,102,-55),(4,76,-110),(4,76,-220),
      (-2,32,110),(0,70,0),(0,0,0)]]

private lemma deer_drawn : NoCrossing deerPoint deerEdge deerLine := by decide +kernel

/-- The spine and the outer edges of two pages to the left and three to the right, from above. -/
def pagePoint : Fin 6 → ℤ × ℤ :=
  ![(0,0),(-84,0),(-67,15),(81,0),(65,15),(49,30)]

def pageEdge : Fin 5 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5)]

private def pageLine : Fin 5 → Fin 5 → ℤ × ℤ × ℤ :=
  ![
    ![(0,0,0),(-4,-64,0),(-6,0,0),(-38,30,0),(-70,60,0)],
    ![(4,64,0),(0,0,0),(-30,28,0),(-60,-4,0),(-90,-36,0)],
    ![(6,0,0),(28,30,0),(0,0,0),(2,-62,0),(4,-124,0)],
    ![(30,38,0),(60,4,0),(-2,62,0),(0,0,0),(28,-68,0)],
    ![(60,70,0),(90,36,0),(-4,124,0),(-28,68,0),(0,0,0)]]

private lemma pages_drawn : NoCrossing pagePoint pageEdge pageLine := by decide +kernel

noncomputable section

/-- Figure 4.4, left: a graph with eleven vertices and ten edges in the plane. -/
theorem figure_4_4_deer :
    CellComplex (drawnCells (planePoint deerPoint)) (graphSets deerEdge) ∧
    Realization (drawnCells (planePoint deerPoint)) (graphSets deerEdge) =
      ⋃ i, segment ℝ (planePoint deerPoint (deerEdge i).1) (planePoint deerPoint (deerEdge i).2) ∧
    HasDimension (drawnCells (planePoint deerPoint)) (graphSets deerEdge) 1 ∧
    cellCount (drawnCells (planePoint deerPoint)) (graphSets deerEdge) 0 = 11 ∧
    cellCount (drawnCells (planePoint deerPoint)) (graphSets deerEdge) 1 = 10 := by
  have h := drawn_graph _ _ _ deer_drawn
  refine ⟨h.1,h.2,⟨⟨{0,1},⟨⟨0,by simp⟩,0,by decide⟩,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨s,⟨-,i,hi⟩,rfl⟩
    have : s.card ≤ 2 := (Finset.card_le_card hi).trans Finset.card_le_two
    change s.card - 1 ≤ 1
    omega
  · rw [graph_count]; decide +kernel
  · rw [graph_count]; decide +kernel

/-- The cells of the open book: each page is an edge seen from above times an interval. -/
def bookCells : Cells (Finset (Fin 6) × Option Bool) ((ℝ × ℝ) × ℝ) :=
  (drawnCells (planePoint pagePoint)).times intervalCells

private def height : Option Bool → ℕ
  | none => 1
  | some _ => 0

private lemma book_count (k : ℕ) : cellCount bookCells (graphSets pageEdge ×ˢ univ) k = (Finset.univ.filter
    fun p : Finset (Fin 6) × Option Bool => (p.1.Nonempty ∧ ∃ i, p.1 ⊆ pair (pageEdge i)) ∧
      p.1.card - 1 + height p.2 = k).card := by
  refine cell_count _ fun p => ?_
  have e : intervalCells.dim p.2 = height p.2 := by rcases p.2 with _ | _ <;> rfl
  have d : bookCells.dim p = p.1.card - 1 + height p.2 := congrArg (p.1.card - 1 + ·) e
  rw [Finset.mem_filter,d,mem_prod]
  simp only [Finset.mem_univ,mem_univ,true_and,and_true]
  exact Iff.rfl

/-- Figure 4.4, middle: five rectangular pages with a common edge, the spine. There are twelve
vertices, sixteen edges and five faces. -/
theorem figure_4_4_book :
    CellComplex bookCells (graphSets pageEdge ×ˢ univ) ∧
    Realization bookCells (graphSets pageEdge ×ˢ univ) =
      (⋃ i, segment ℝ (planePoint pagePoint 0) (planePoint pagePoint (pageEdge i).2)) ×ˢ Icc (-1) 1 ∧
    HasDimension bookCells (graphSets pageEdge ×ˢ univ) 2 ∧
    cellCount bookCells (graphSets pageEdge ×ˢ univ) 0 = 12 ∧
    cellCount bookCells (graphSets pageEdge ×ˢ univ) 1 = 16 ∧
    cellCount bookCells (graphSets pageEdge ×ˢ univ) 2 = 5 := by
  have h := drawn_graph _ _ _ pages_drawn
  have t := times_complex h.1 figure_4_1_segment.1
  have zero (i) : (pageEdge i).1 = 0 := by fin_cases i <;> rfl
  refine ⟨t.1,?_,⟨⟨({0,1},none),⟨⟨⟨0,by simp⟩,0,by decide⟩,mem_univ _⟩,rfl⟩,?_⟩,?_,?_,?_⟩
  · refine t.2.trans ?_
    rw [h.2,figure_4_1_segment.2]
    simp only [zero]
  · rintro _ ⟨⟨s,b⟩,⟨⟨-,i,hi⟩,-⟩,rfl⟩
    have a : s.card ≤ 2 := (Finset.card_le_card hi).trans Finset.card_le_two
    have c : intervalCells.dim b ≤ 1 := by rcases b with _ | _ <;> simp [intervalCells]
    change s.card - 1 + intervalCells.dim b ≤ 2
    omega
  all_goals rw [book_count]; decide +kernel

end
end Kinsey.TopologyOfSurfaces.Chapter05
