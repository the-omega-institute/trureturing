/- GID: D5/S3/Combinatorics/Probability/CategoricalSeriesConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalSeriesConductor
   mirror-E: none(waiver:series-rank-padding-conductor)
   anchors: []
   utility: none
   digest: Exact series rank extension preserving full determinant cap and positive box holes. -/
import D5.S3.Combinatorics.Probability.CategoricalSharpConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalSeriesConductor
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalSharpConductor
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

/-- Adjoin one copied original coordinate and the new equation
new minus selected original equals the new first target coordinate. -/
def seriesExtend (D : Matrix (Fin r) I ℤ) (c : I) : Matrix (Fin (r+1)) (Option I) ℤ :=
  Matrix.of (Fin.cases (fun j=>if j=none then 1 else if j=some c then -1 else 0)
    (fun i j=>j.elim 0 (D i)))

theorem series_extend_first (D : Matrix (Fin r) I ℤ) (c : I) (z : Option I→ℤ) :
    (seriesExtend D c *ᵥ z) 0=z none-z (some c) := by
  simp [seriesExtend,mulVec,dotProduct,Fintype.sum_option,Finset.sum_ite_eq',sub_eq_add_neg]

theorem series_extend_old (D : Matrix (Fin r) I ℤ) (c : I) (z : Option I→ℤ) (i : Fin r) :
    (seriesExtend D c *ᵥ z) i.succ=(D *ᵥ (z∘some)) i := by
  simp [seriesExtend,mulVec,dotProduct,Fintype.sum_option]

theorem series_extend_surjective (D : Matrix (Fin r) I ℤ) (c : I)
    (h : Function.Surjective D.mulVec) : Function.Surjective (seriesExtend D c).mulVec := by
  intro y
  obtain ⟨z,hz⟩ := h (fun i=>y i.succ)
  refine ⟨Option.elim' (y 0+z c) z,?_⟩
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [series_extend_first]; simp
  · rw [series_extend_old]
    change (D *ᵥ z) j=y j.succ
    exact congrFun hz j

/-- Every full minor of the series extension is zero or has the same
absolute determinant as an original full minor. -/
theorem series_extend_full_minor_cap (D : Matrix (Fin r) I ℤ) (c : I) (Δ : ℕ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (f : Fin (r+1)→Option I) :
    (Matrix.of (fun i j=>seriesExtend D c i (f j)) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ).det.natAbs≤Δ := by
  classical
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := Matrix.of (fun i j=>seriesExtend D c i (f j))
  change A.det.natAbs≤Δ
  by_cases hf : Function.Injective f
  · by_cases hn : ∃ j,f j=none
    · obtain ⟨j0,hj0⟩ := hn
      have hrest (j : Fin (r+1)) (hj : j≠j0) : (A.submatrix Fin.succ j.succAbove).det=0 := by
        obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
        apply Matrix.det_eq_zero_of_column_eq_zero u
        intro i
        simp [A,seriesExtend,hu,hj0]
      have hA : A.det=(-1:ℤ)^(j0:ℕ)*(A.submatrix Fin.succ j0.succAbove).det := by
        rw [Matrix.det_succ_row_zero,Finset.sum_eq_single j0]
        · simp [A,seriesExtend,hj0]
        · intro j _ hj; simp [hrest j hj]
        · simp
      let g : Fin r→I := fun u=>(f (j0.succAbove u)).getD c
      have hG : A.submatrix Fin.succ j0.succAbove=Matrix.of (fun i j=>D i (g j)) := by
        ext i u
        have H : f (j0.succAbove u)≠none := by
          intro hh; exact Fin.succAbove_ne _ _ (hf (hh.trans hj0.symm))
        cases he : f (j0.succAbove u) with
        | none => exact (H he).elim
        | some v => simp [A,seriesExtend,g,he]
      rw [hA,hG,Int.natAbs_mul,Int.natAbs_pow]
      simpa using hD g
    · by_cases hc : ∃ j,f j=some c
      · obtain ⟨j0,hj0⟩ := hc
        have hA : A.det=(-1:ℤ)^(j0:ℕ)*(-1)*(A.submatrix Fin.succ j0.succAbove).det := by
          rw [Matrix.det_succ_row_zero,Finset.sum_eq_single j0]
          · simp [A,seriesExtend,hj0]
          · intro j _ hj
            have h0 : f j≠none := fun h=>hn ⟨j,h⟩
            have h1 : f j≠some c := fun h=>hj (hf (h.trans hj0.symm))
            simp [A,seriesExtend,h0,h1]
          · simp
        let g : Fin r→I := fun u=>(f (j0.succAbove u)).getD c
        have hG : A.submatrix Fin.succ j0.succAbove=Matrix.of (fun i j=>D i (g j)) := by
          ext i u
          cases he : f (j0.succAbove u) with
          | none => exact (hn ⟨_,he⟩).elim
          | some v => simp [A,seriesExtend,g,he]
        rw [hA,hG,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
        simpa using hD g
      · have h0 : A.det=0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro j
          have h1 : f j≠none := fun h=>hn ⟨j,h⟩
          have h2 : f j≠some c := fun h=>hc ⟨j,h⟩
          simp [A,seriesExtend,h1,h2]
        rw [h0]; exact Nat.zero_le _
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨i,j,hij,hne⟩ := hf
    have H : A.det=0 := Matrix.det_zero_of_column_eq hne (fun t=>by simp [A,hij])
    rw [H]; exact Nat.zero_le _

/-- Every original full minor is preserved by explicitly selecting the new
column first, hence the largest absolute full determinant is unchanged. -/
theorem series_extend_full_minor_attainment (D : Matrix (Fin r) I ℤ) (c : I) (f : Fin r→I) :
    (Matrix.of (fun i j=>seriesExtend D c i (Fin.cases none (some∘f) j)) :
      Matrix (Fin (r+1)) (Fin (r+1)) ℤ).det =
      (Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det := by
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℤ := Matrix.of (fun i j=>seriesExtend D c i (Fin.cases none (some∘f) j))
  change A.det=_
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · have H : A.submatrix Fin.succ (0 : Fin (r+1)).succAbove=
      Matrix.of (fun i j=>D i (f j)) := by
      ext i j
      simp [A,seriesExtend]
    rw [H]
    simp [A,seriesExtend]
  · intro j _ hj
    obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    have H : (A.submatrix Fin.succ j.succAbove).det=0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero u
      intro i
      simp [A,seriesExtend,hu]
    simp [H]
  · simp

def seriesTarget {R : Type*} [Zero R] (y : Fin r→R) : Fin (r+1)→R := Fin.cases 0 y

theorem series_extend_scaled_box_iff (D : Matrix (Fin r) I ℤ) (c : I) (y : Fin r→ℤ)
    (cap : I→ℤ) (m : ℤ) :
    (∃ z : Option I→ℤ,(∀ j,0≤z j ∧ z j≤m*(j.elim (cap c) cap)) ∧
      seriesExtend D c *ᵥ z=seriesTarget (m • y)) ↔
    ∃ z : I→ℤ,(∀ j,0≤z j ∧ z j≤m*cap j) ∧ D *ᵥ z=m • y := by
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z∘some,fun i=>hz (some i),?_⟩
    funext i
    rw [← series_extend_old D c z]
    exact congrFun h i.succ
  · rintro ⟨z,hz,h⟩
    let w : Option I→ℤ := Option.elim' (z c) z
    refine ⟨w,?_,?_⟩
    · intro j; cases j <;> simp [w,hz]
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [series_extend_first]; simp [w,seriesTarget]
      · rw [series_extend_old]
        change (D *ᵥ z) j=(m • y) j
        exact congrFun h j

theorem series_extend_strict_real (D : Matrix (Fin r) I ℤ) (c : I) (y : Fin r→ℤ)
    (cap : I→ℤ) (x : I→ℝ) (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) :
    ∃ w : Option I→ℝ,
      (seriesExtend D c).map (Int.castRingHom ℝ) *ᵥ w=(fun i=>((seriesTarget y) i:ℝ)) ∧
      ∀ j,0<w j ∧ w j<(j.elim (cap c) cap:ℤ) := by
  let w : Option I→ℝ := Option.elim' (x c) x
  refine ⟨w,?_,?_⟩
  · funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [seriesExtend,mulVec,dotProduct,Fintype.sum_option,Finset.sum_ite_eq',seriesTarget,w]
    · simpa [seriesExtend,mulVec,dotProduct,Fintype.sum_option,seriesTarget,w] using congrFun hx j
  · intro j; cases j <;> simpa [w] using hpos _


/-- Iterated series subdivision preserves the initial nullity and gives
arbitrary larger rank. -/
def SeriesColumns (k : ℕ) : ℕ→Type
  | 0=>Columns k
  | p+1=>Option (SeriesColumns k p)

instance seriesColumnsFintype (k : ℕ) : (p : ℕ)→Fintype (SeriesColumns k p)
  | 0=>inferInstanceAs (Fintype (Columns k))
  | p+1=>letI := seriesColumnsFintype k p; inferInstanceAs (Fintype (Option (SeriesColumns k p)))

instance seriesColumnsDecEq (k : ℕ) : (p : ℕ)→DecidableEq (SeriesColumns k p)
  | 0=>inferInstanceAs (DecidableEq (Columns k))
  | p+1=>letI := seriesColumnsDecEq k p; inferInstanceAs (DecidableEq (Option (SeriesColumns k p)))

def seriesChosen (k : ℕ) : (p : ℕ)→SeriesColumns k p
  | 0=>none
  | _+1=>none

def rankSeries (a k : ℕ) : (p : ℕ)→Matrix (Fin (p+1)) (SeriesColumns k p) ℤ
  | 0=>sharpRow a k
  | p+1=>seriesExtend (rankSeries a k p) (seriesChosen k p)

def rankSeriesTarget : (p : ℕ)→Fin (p+1)→ℤ
  | 0=>fun _=>1
  | p+1=>seriesTarget (rankSeriesTarget p)

theorem rankSeries_card (k p : ℕ) :
    Fintype.card (SeriesColumns k p)=(p+1)+(k+1) := by
  induction p with
  | zero => change Fintype.card (Columns k)=_; simp [Nat.add_comm]
  | succ p ih =>
    change Fintype.card (Option (SeriesColumns k p))=_
    rw [Fintype.card_option,ih]
    omega

theorem rankSeries_surjective (a k p : ℕ) :
    Function.Surjective (rankSeries a k p).mulVec := by
  induction p with
  | zero=>exact sharpRow_surjective a k
  | succ p ih=>exact series_extend_surjective _ _ ih

theorem rankSeries_full_minor_cap (a k p : ℕ) (f : Fin (p+1)→SeriesColumns k p) :
    (Matrix.of (fun i j=>rankSeries a k p i (f j)) : Matrix (Fin (p+1)) (Fin (p+1)) ℤ).det.natAbs≤a+1 := by
  induction p with
  | zero=>exact sharpRow_full_minor_cap a k f
  | succ p ih=>exact series_extend_full_minor_cap _ _ _ ih f

theorem rankSeries_exact_minor (a k p : ℕ) :
    ∃ f : Fin (p+1)→SeriesColumns k p,
    (Matrix.of (fun i j=>rankSeries a k p i (f j)) : Matrix (Fin (p+1)) (Fin (p+1)) ℤ).det.natAbs=a+1 := by
  induction p with
  | zero=>exact ⟨fun _=>none,sharpRow_exact_minor a k⟩
  | succ p ih=>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Fin.cases none (some∘f),?_⟩
    change (Matrix.of (fun i j=>seriesExtend (rankSeries a k p) (seriesChosen k p) i
      (Fin.cases none (some∘f) j)) : Matrix (Fin (p+2)) (Fin (p+2)) ℤ).det.natAbs=_
    rw [series_extend_full_minor_attainment,hf]

theorem rankSeries_strict_real (a k p : ℕ) (ha : 2≤a) :
    ∃ x : SeriesColumns k p→ℝ,
      (rankSeries a k p).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>((rankSeriesTarget p) i:ℝ)) ∧
      ∀ j,0<x j ∧ x j<1 := by
  induction p with
  | zero=>
    obtain ⟨x,hx,hp⟩ := sharpRow_strict_real a k ha
    refine ⟨x,?_,hp⟩
    funext i
    change ((sharpRow a k).map (Int.castRingHom ℝ) *ᵥ x) i=((1:ℤ):ℝ)
    rw [Int.cast_one]
    exact congrFun hx i
  | succ p ih=>
    obtain ⟨x,hx,hpos⟩ := ih
    obtain ⟨w,hw,hp⟩ := series_extend_strict_real (rankSeries a k p) (seriesChosen k p)
      (rankSeriesTarget p) (fun _=>1) x hx (by simpa using hpos)
    refine ⟨w,hw,?_⟩
    intro j
    cases j with
    | none=>simpa using hp none
    | some i=>simpa using hp (some i)

/-- Every scale has the same feasibility status before and after arbitrary
rank padding by literal series constraints. -/
theorem rankSeries_box_iff (a k p : ℕ) (m : ℤ) :
    (∃ z : SeriesColumns k p→ℤ,(∀ j,0≤z j ∧ z j≤m) ∧ rankSeries a k p *ᵥ z=m • rankSeriesTarget p) ↔
    ∃ z : Columns k→ℤ,(∀ j,0≤z j ∧ z j≤m) ∧ sharpRow a k *ᵥ z=(fun _=>m) := by
  induction p with
  | zero=>
    change (∃ z : Columns k→ℤ,(∀ j,0≤z j ∧ z j≤m) ∧ sharpRow a k *ᵥ z=m • (fun _=>1)) ↔ _
    have H : m • (fun _ : Fin 1=> (1:ℤ))=(fun _=>m) := by funext i; simp
    rw [H]
  | succ p ih=>
    have H : m • rankSeriesTarget (p+1)=seriesTarget (m • rankSeriesTarget p) := by
      funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [rankSeriesTarget,seriesTarget]
    rw [H]
    have hc : ∀ j : Option (SeriesColumns k p),j.elim (1:ℤ) (fun _=>1)=1 := by intro j; cases j <;> rfl
    change (∃ z : Option (SeriesColumns k p)→ℤ,(∀ j,0≤z j ∧ z j≤m) ∧
      seriesExtend (rankSeries a k p) (seriesChosen k p) *ᵥ z=seriesTarget (m • rankSeriesTarget p)) ↔ _
    rw [← ih]
    simpa only [hc,mul_one] using series_extend_scaled_box_iff (rankSeries a k p)
      (seriesChosen k p) (rankSeriesTarget p) (fun _=>1) m

theorem rankSeries_conductor (a k p : ℕ) (ha : 2≤a) (m : ℤ) (hm : (a:ℤ)*((a:ℤ)-1)≤m) :
    ∃ z : SeriesColumns k p→ℤ,(∀ j,0≤z j ∧ z j≤m) ∧ rankSeries a k p *ᵥ z=m • rankSeriesTarget p :=
  (rankSeries_box_iff a k p m).mpr (sharpRow_conductor a k ha m hm)

theorem rankSeries_last_gap (a k p : ℕ) (ha : 2≤a) :
    ¬ ∃ z : SeriesColumns k p→ℤ,(∀ j,0≤z j ∧ z j≤(a:ℤ)*((a:ℤ)-1)-1) ∧
      rankSeries a k p *ᵥ z=((a:ℤ)*((a:ℤ)-1)-1) • rankSeriesTarget p := by
  intro h
  obtain ⟨z,hz,he⟩ := (rankSeries_box_iff a k p _).mp h
  exact sharpRow_integer_last_gap a k ha ⟨z,fun j=>(hz j).1,he⟩


/-- Two columns are linked when they share an actual nonzero row. -/
def columnLinked {J : Type*} {n : ℕ} (D : Matrix (Fin n) J ℤ) (i j : J) : Prop :=
    ∃ h,D h i≠0 ∧ D h j≠0

theorem series_link_old (D : Matrix (Fin r) I ℤ) (c i j : I) (h : columnLinked D i j) :
    columnLinked (seriesExtend D c) (some i) (some j) := by
  obtain ⟨l,h₁,h₂⟩ := h
  exact ⟨l.succ,by simpa [seriesExtend] using h₁,by simpa [seriesExtend] using h₂⟩

theorem series_link_new (D : Matrix (Fin r) I ℤ) (c : I) :
    columnLinked (seriesExtend D c) none (some c) ∧
    columnLinked (seriesExtend D c) (some c) none := by
  constructor <;> exact ⟨0,by simp [seriesExtend],by simp [seriesExtend]⟩

/-- No disconnected rank padding: every matrix in the arbitrary-rank,
arbitrary-nullity sharp family has a connected column-incidence graph. -/
theorem rankSeries_connected (a k p : ℕ) (ha : 1≤a) (i j : SeriesColumns k p) :
    Relation.ReflTransGen (columnLinked (rankSeries a k p)) i j := by
  induction p with
  | zero =>
    apply Relation.ReflTransGen.single
    refine ⟨0,?_,?_⟩ <;> cases i <;> cases j <;> simp [rankSeries,sharpRow] <;> omega
  | succ p ih=>
    let D := rankSeries a k p
    let c := seriesChosen k p
    have hOld (u v : SeriesColumns k p) :
        Relation.ReflTransGen (columnLinked (seriesExtend D c)) (some u) (some v) :=
      Relation.ReflTransGen.lift some (fun i j h=>series_link_old D c i j h) u v (ih u v)
    have h₁ := Relation.ReflTransGen.single (series_link_new D c).1
    have h₂ := Relation.ReflTransGen.single (series_link_new D c).2
    cases i with
    | none =>
      cases j with
      | none=>exact Relation.ReflTransGen.refl
      | some v=>exact h₁.trans (hOld c v)
    | some u =>
      cases j with
      | none=>exact (hOld u c).trans h₂
      | some v=>exact hOld u v

#print axioms rankSeries_connected
#print axioms rankSeries_card
#print axioms rankSeries_surjective
#print axioms rankSeries_full_minor_cap
#print axioms rankSeries_exact_minor
#print axioms rankSeries_strict_real
#print axioms rankSeries_box_iff
#print axioms rankSeries_conductor
#print axioms rankSeries_last_gap
#print axioms series_extend_first
#print axioms series_extend_old
#print axioms series_extend_surjective
#print axioms series_extend_full_minor_cap
#print axioms series_extend_full_minor_attainment
#print axioms series_extend_scaled_box_iff
#print axioms series_extend_strict_real
end D5.S3.Combinatorics.Probability.CategoricalSeriesConductor
