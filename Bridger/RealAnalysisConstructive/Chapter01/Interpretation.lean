import Bridger.RealAnalysisConstructive.Chapter01.Alternating

/-! External interpretation. Presentations, operations, and precision proofs are independent
of this map. The rewrites below transfer identities without identifying presentations. -/
namespace Bridger.RealAnalysisConstructive.Chapter01
noncomputable section
variable {A B : Number} {I J : Q}

def lowers (A : Number) : Set ℝ := (fun I : Q => (I.fst : ℝ)) '' A.boxes
def val (A : Number) := sSup (lowers A)
def brackets (I : Q) (x : ℝ) := (I.fst : ℝ) ≤ x ∧ x ≤ (I.snd : ℝ)
lemma inside (h : I ∈ A.boxes) : brackets I (val A) := by
  have u : (I.snd : ℝ) ∈ upperBounds (lowers A) := by
    rintro _ ⟨J,j,rfl⟩; change (J.fst : ℝ) ≤ I.snd; exact_mod_cast cross (A.valid.2 J j I h)
  exact ⟨le_csSup ⟨_,u⟩ ⟨I,h,rfl⟩,csSup_le ⟨_,I,h,rfl⟩ u⟩
lemma small (A : Number) {e : ℝ} (h : 0 < e) :
    ∃ I ∈ A.boxes, (I.snd : ℝ) - I.fst < e := by
  obtain ⟨q,p,t⟩ := exists_rat_btwn h
  obtain ⟨I,i,k⟩ := A.valid.1 q (by exact_mod_cast p)
  exact ⟨I,i,lt_trans (by unfold width at k; exact_mod_cast k) t⟩
lemma represented {x : ℝ} (h : ∀ I ∈ A.boxes, brackets I x) : val A = x := by
  apply sub_eq_zero.mp
  by_contra k
  obtain ⟨I,i,w⟩ := small A (abs_pos.mpr k)
  obtain ⟨a,b⟩ := inside i; obtain ⟨c,d⟩ := h I i
  exact w.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem realLt : A < B ↔ val A < val B := by
  constructor
  · rintro ⟨I,i,J,j,h⟩
    have a : (I.snd : ℝ) < J.fst := by unfold sep at h; exact_mod_cast h
    exact (inside i).2.trans_lt (a.trans_le (inside j).1)
  · intro h
    obtain ⟨I,i,p⟩ := small A (half_pos (sub_pos.mpr h))
    obtain ⟨J,j,q⟩ := small B (half_pos (sub_pos.mpr h))
    have u : (I.snd : ℝ) < J.fst := by linarith [(inside i).1,(inside j).2]
    exact ⟨I,i,J,j,by unfold sep; exact_mod_cast u⟩
theorem realLe : A ≤ B ↔ val A ≤ val B := not_congr (realLt (A := B) (B := A)) |>.trans not_lt
theorem realEq : A ≈ B ↔ val A = val B :=
  (show A ≈ B ↔ A ≤ B ∧ B ≤ A from corollary_1_2_27).trans ((and_congr realLe realLe).trans le_antisymm_iff.symm)
@[simp] theorem valEmbed (r : ℚ) : val (embed r) = r := by
  apply represented
  change ∀ I ∈ ratFam r, brackets I r
  simp [ratFam,pt,brackets,NonemptyInterval.pure]
@[simp] theorem valZero : val 0 = 0 := by change val (embed 0) = 0; rw [valEmbed]; norm_num
@[simp] theorem valOne : val 1 = 1 := by change val (embed 1) = 1; rw [valEmbed]; norm_num
lemma realApart : apart A ↔ val A ≠ 0 := by simp only [apart,realLt,valZero,ne_iff_lt_or_gt]
@[simp] lemma valAdd : val (A+B) = val A + val B := by
  apply represented; rintro _ ⟨I,i,J,j,rfl⟩
  simp only [brackets,plus,box,Rat.cast_add]
  exact ⟨add_le_add (inside i).1 (inside j).1,add_le_add (inside i).2 (inside j).2⟩
@[simp] lemma valNeg : val (-A) = -val A := by
  apply represented; rintro _ ⟨I,i,rfl⟩
  simp only [brackets,opp,box,Rat.cast_neg]
  exact ⟨neg_le_neg (inside i).2,neg_le_neg (inside i).1⟩
@[simp] lemma valSub : val (A-B) = val A - val B := by
  change val (A + -B) = _; rw [valAdd,valNeg,sub_eq_add_neg]
lemma castExtrema (u v : ℚ) : ((max u v : ℚ) : ℝ) = max (u:ℝ) v ∧
    ((min u v : ℚ) : ℝ) = min (u:ℝ) v := by
  rcases le_total u v with h|h
  · have t : (u:ℝ) ≤ v := by exact_mod_cast h
    rw [max_eq_right h,max_eq_right t,min_eq_left h,min_eq_left t]; exact ⟨rfl,rfl⟩
  · have t : (v:ℝ) ≤ u := by exact_mod_cast h
    rw [max_eq_left h,max_eq_left t,min_eq_right h,min_eq_right t]; exact ⟨rfl,rfl⟩
@[simp] lemma valMax : val (maxR A B) = max (val A) (val B) := by
  apply represented; rintro _ ⟨I,i,J,j,rfl⟩
  simp only [brackets,upper,box,(castExtrema _ _).1]
  exact ⟨max_le_max (inside i).1 (inside j).1,max_le_max (inside i).2 (inside j).2⟩
@[simp] lemma valMin : val (minR A B) = min (val A) (val B) := by
  apply represented; rintro _ ⟨I,i,J,j,rfl⟩
  simp only [brackets,lower,box,(castExtrema _ _).2]
  exact ⟨min_le_min (inside i).1 (inside j).1,min_le_min (inside i).2 (inside j).2⟩
@[simp] lemma valAbs : val (absR A) = |val A| := by
  apply represented; rintro _ ⟨I,i,rfl⟩
  obtain ⟨a,b⟩ := inside i
  rw [example_1_1_37]
  simp only [brackets,upper,opp,zeroI,pt,NonemptyInterval.pure,box,(castExtrema _ _).1,Rat.cast_neg,Rat.cast_zero]
  rw [abs_eq_max_neg]; grind

lemma mulBox {x y : ℝ} (p : brackets I x) (q : brackets J y) : brackets (times I J) (x*y) := by
  let K := times I J
  have mix {a b u v : ℝ} (ha : a ≤ u) (hb : u ≤ b)
      (k : brackets K (a*v)) (l : brackets K (b*v)) : brackets K (u*v) := by
    rcases le_total 0 v with t|t
    · exact ⟨k.1.trans (mul_le_mul_of_nonneg_right ha t),(mul_le_mul_of_nonneg_right hb t).trans l.2⟩
    · exact ⟨l.1.trans (mul_le_mul_of_nonpos_right hb t),(mul_le_mul_of_nonpos_right ha t).trans k.2⟩
  have row (a : ℚ) (ha : a ∈ I) : brackets K (a*y) := by
    have c (b : ℚ) (hb : b ∈ J) : brackets K ((b:ℝ)*a) := by
      rw [mul_comm]; unfold brackets
      exact_mod_cast (show K.fst ≤ a*b ∧ a*b ≤ K.snd from prodMem ha hb)
    rw [mul_comm]; exact mix q.1 q.2 (c _ (left J)) (c _ (right J))
  exact mix p.1 p.2 (row _ (left I)) (row _ (right I))
@[simp] lemma valMul : val (A*B) = val A * val B := by
  apply represented; rintro _ ⟨I,i,J,j,rfl⟩; exact mulBox (inside i) (inside j)
@[simp] lemma valInv (h : apart A) : val (invR A h) = (val A)⁻¹ := by
  apply represented; rintro _ ⟨I,i,u,rfl⟩
  obtain ⟨a,b⟩ := inside i
  simp only [brackets,recip,box,Rat.cast_div,Rat.cast_one,← one_div]
  rcases u with p|p
  · have t : (0:ℝ) < I.fst := by exact_mod_cast p
    exact ⟨one_div_le_one_div_of_le (t.trans_le a) b,one_div_le_one_div_of_le t a⟩
  · have t : (I.snd:ℝ) < 0 := by exact_mod_cast p
    exact ⟨one_div_le_one_div_of_neg_of_le t b,one_div_le_one_div_of_neg_of_le (b.trans_lt t) a⟩
@[simp] lemma valDiv (h : apart B) : val (divR A B h) = val A / val B := by simp [divR,div_eq_mul_inv]

lemma embeddedLe {r s : ℚ} : embed r ≤ embed s ↔ r ≤ s := singleWeak
lemma embeddedLt {r s : ℚ} : embed r < embed s ↔ r < s := singleStrong
lemma memberBounds (h : I ∈ A.boxes) : embed I.fst ≤ A ∧ A ≤ embed I.snd := corollary_1_3_13 A.valid.2 h
lemma fromLeft (h : I ∈ A.boxes) {r : ℚ} (p : r < I.fst) : embed r < A := ⟨pt r,rfl,I,h,p⟩
lemma fromRight (h : I ∈ A.boxes) {r : ℚ} (p : I.snd < r) : A < embed r := ⟨I,h,pt r,rfl,p⟩

theorem p058_l47 {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r) :
    let X : Number := ⟨_,exercise_1_4_3 hn hr⟩
    0 < X ∧ val X ^ n = r := by
  let X : Number := ⟨_,exercise_1_4_3 hn hr⟩
  obtain ⟨I,i,_⟩ := X.valid.1 1 one_pos
  have a : 0 < I.fst := i.1
  refine ⟨fromLeft (A := X) i a,?_⟩
  have p : 0 < val X := by simpa using realLt.mp (show 0 < X from fromLeft i a)
  have t : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
  apply sub_eq_zero.mp; by_contra k
  obtain ⟨d,hd,u⟩ := Metric.continuousAt_iff.mp (t.continuousAt (x := val X)) _ (abs_pos.mpr k)
  obtain ⟨J,j,v⟩ := small X hd
  have b := inside j
  have l := u (x := (J.fst:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [b.1,b.2])
  have s := u (x := (J.snd:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [b.1,b.2])
  have z : (J.fst:ℝ)^n ≤ r ∧ (r:ℝ) ≤ (J.snd:ℝ)^n := by
    exact_mod_cast (show J.fst^n ≤ r ∧ r ≤ J.snd^n from j.2)
  rw [Real.dist_eq,abs_lt] at l s
  rcases le_total (val X ^ n) (r:ℝ) with w|w
  · rw [abs_of_nonpos (sub_nonpos.mpr w)] at s; linarith [z.2,s.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr w)] at l; linarith [z.1,l.1]

open Filter
open scoped Topology

lemma panelValue {d : ℕ} (p : 0 < d) {x : ℝ}
    (t : Tendsto (fun n => (partialAlt (reciprocalTerm d) n : ℝ)) atTop (𝓝 x)) :
    val ⟨_,panelFine p⟩ = x := by
  apply represented
  change ∀ I ∈ Set.range (panel d), brackets I x
  rintro _ ⟨n,rfl⟩
  have a : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  have b : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp; omega) tendsto_id
  constructor
  · apply ge_of_tendsto (t.comp a)
    filter_upwards [eventually_ge_atTop n] with m h
    change ((panel d n).fst:ℝ) ≤ (panel d m).fst
    exact_mod_cast ((panelAnti d).1 h).1
  · apply le_of_tendsto (t.comp b)
    filter_upwards [eventually_ge_atTop n] with m h
    change ((panel d m).snd:ℝ) ≤ (panel d n).snd
    exact_mod_cast ((panelAnti d).1 h).2

theorem p059_l63 : val logTwoR = Real.log 2 := panelValue (by decide : 0 < 1) p059_l11
theorem p060_l21 : val quarterR = Real.pi/4 := by
  apply panelValue (by decide : 0 < 2)
  simpa [partialAlt,reciprocalTerm,div_eq_mul_inv] using p060_l03
theorem p060_l49 : Real.log 2 < Real.pi/4 ∧ Real.pi^2 < 10 := by
  have h := realLt.mp exercise_1_4_2_g
  rw [valMul,p060_l21,valEmbed] at h
  norm_num at h
  exact ⟨by rw [← p059_l63,← p060_l21]; exact realLt.mp exercise_1_4_2_f,by linarith⟩

end
abbrev StrictInterpretation := @realLt
abbrev WeakInterpretation := @realLe
abbrev EqualityInterpretation := @realEq
abbrev InversePower := @p058_l47

abbrev RepresentedLog := @p059_l63
abbrev RepresentedQuarter := @p060_l21
abbrev SeriesComparisons := @p060_l49

end Bridger.RealAnalysisConstructive.Chapter01
