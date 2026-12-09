/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeChainEmbedding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeChainEmbedding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In a common Euclidean frame the labelled rectangular chain turns through the same three coordinate faces twice. If adjacent interiors are disjoint, its first and seventh cells have overlapping interiors, at every choice of positive lengths. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricChain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeChainEmbedding
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATCoordinateClearing KleinOctantSATMetricNeutralBridge
open Finset

abbrev Directions := Spokes ℝ
def aligned (D : Directions) := ∀ i j, i≠j → D i j=0
def orthogonal (D : Directions) := ∀ i j, i≠j → pair (D i) (D j)=0
def proper (D : Directions) := ∀ i, D i≠0
def shares (k : Fin 3) (D F : Directions) := ∀ i, i≠k → D i=F i

/-- Strict barycentric membership with the common origin as the fourth vertex. -/
def inside (D : Directions) (p : Fin 3 → ℝ) :=
  ∃ c : Fin 3 → ℝ, (∀ i,0<c i) ∧ ∑ i,c i<1 ∧ ∀ k, p k=∑ i,c i*D i k

theorem rect_orthogonal (D : Directions) (a b c : ℝ) (h : squared D=rect a b c) : orthogonal D := by
  have mat := (KleinOctantSATTetrahedronGram.doubled_squared D).symm
  rw [h] at mat
  intro i j ne
  have x := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) mat
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | (
    simp [Matrix.mul_apply,KleinOctantSATTetrahedronGram.doubled,rect,Fin.sum_univ_three] at x
    simp [pair,Fin.sum_univ_three]
    linarith)

private theorem diagonal_ne {D : Directions} (a : aligned D) (h : proper D) (i : Fin 3) : D i i≠0 := by
  intro z
  apply h i
  funext j
  by_cases eq : i=j
  · subst j; exact z
  · exact a i j eq

theorem align_next {k : Fin 3} {D F : Directions} (h : shares k D F) (a : aligned D)
    (d : proper D) (o : orthogonal F) : aligned F := by
  intro i j neq
  by_cases eq : i=k
  · subst i
    have o' := o k j neq
    rw [←h j neq.symm] at o'
    have row : pair (F k) (D j)=F k j*D j j := by
      unfold pair
      exact Finset.sum_eq_single j (fun b _ ne => by rw [a j b ne.symm,mul_zero]) (by simp)
    rw [row] at o'
    exact (mul_eq_zero.mp o').resolve_right (diagonal_ne a d j)
  · rw [←h i eq]
    exact a i j neq

noncomputable def sign (D : Directions) (i : Fin 3) := decide (0<D i i)

private theorem coordinate {D : Directions} (a : aligned D) (c : Fin 3 → ℝ) (k : Fin 3) :
    ∑ i,c i*D i k=c k*D k k :=
  Finset.sum_eq_single k (fun i _ ne => by rw [a i k ne,mul_zero]) (by simp)

theorem overlap {D F : Directions} (a : aligned D) (b : aligned F) (d : proper D) (f : proper F)
    (eq : sign D=sign F) : ∃ p, inside D p ∧ inside F p := by
  let r := fun i : Fin 3 => D i i/F i i
  have pos i : 0<r i := by
    have s := congrFun eq i
    change decide (0<D i i)=decide (0<F i i) at s
    have e := decide_eq_decide.mp s
    by_cases p : 0<D i i
    · exact div_pos p (e.mp p)
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt p) (diagonal_ne a d i))
        (lt_of_le_of_ne (le_of_not_gt (p ∘ e.mpr)) (diagonal_ne b f i))
  let T := 4+∑ i,r i
  have nn := Finset.sum_nonneg (s:=univ) fun i _ => (pos i).le
  have t : 0<T := by dsimp only [T]; linarith
  refine ⟨fun i => D i i/T,⟨fun _ => 1/T,fun _ => one_div_pos.mpr t,?_,?_⟩,
    ⟨fun i => r i/T,fun i => div_pos (pos i) t,?_,?_⟩⟩
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [mul_one_div,div_lt_one t]
    dsimp [T]; linarith
  · intro k; rw [coordinate a]; ring
  · rw [←Finset.sum_div,div_lt_one t]; dsimp [T]; linarith
  · intro k; rw [coordinate b]; dsimp [r]; field_simp [diagonal_ne b f k]

def missing (t : ℕ) : Fin 3 := ⟨(t+1)%3,Nat.mod_lt _ (by decide)⟩

/-- A frame adapted to the first rectangular cell makes its three spokes coordinate-aligned.
The face order is OAC, OAB, OBC, repeated. -/
theorem seven_overlap (D : ℕ → Directions) (firstCell : aligned (D 0))
    (p : ∀ t≤6, proper (D t)) (o : ∀ t≤6, orthogonal (D t))
    (glue : ∀ t<6, shares (missing t) (D t) (D (t+1)))
    (disjoint : ∀ t<6, ¬∃ x, inside (D t) x ∧ inside (D (t+1)) x) :
    ∃ x, inside (D 0) x ∧ inside (D 6) x := by
  have a (t : ℕ) (ht : t≤6) : aligned (D t) := by
    induction t with
    | zero => exact firstCell
    | succ t ih => exact align_next (glue t (by omega)) (ih (by omega)) (p t (by omega)) (o _ ht)
  have update (t : ℕ) (ht : t<6) (i : Fin 3) : sign (D (t+1)) i=
      if i=missing t then !(sign (D t) i) else sign (D t) i := by
    have same (j : Fin 3) (ne : j≠missing t) : sign (D (t+1)) j=sign (D t) j := by
      unfold sign
      rw [glue t ht j ne]
    by_cases eq : i=missing t
    · rw [ite_eq_left eq]
      have ne : sign (D (t+1)) i≠sign (D t) i := by
        intro equal
        apply disjoint t ht
        apply overlap (a t (by omega)) (a _ (by omega)) (p t (by omega)) (p _ (by omega))
        funext j
        by_cases ji : j=i
        · subst j; exact equal.symm
        · exact (same j (eq ▸ ji)).symm
      cases l : sign (D (t+1)) i <;> cases r : sign (D t) i <;> simp_all
    · rw [ite_eq_right eq,same i eq]
  apply overlap (a 0 (by decide)) (a 6 le_rfl) (p 0 (by decide)) (p 6 le_rfl)
  funext i
  rw [update 5 (by decide) i,update 4 (by decide) i,update 3 (by decide) i,update 2 (by decide) i,update 1 (by decide) i,update 0 (by decide) i]
  fin_cases i <;> simp [missing]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeChainEmbedding
