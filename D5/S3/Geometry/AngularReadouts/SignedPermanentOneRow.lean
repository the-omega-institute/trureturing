/- GID: D5/S3/Geometry/AngularReadouts/SignedPermanentOneRow
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedPermanentOneRow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any signed rational permanent has an angular realization with nonnegative rational magnitudes, one marked row, and a positive common factor. -/
import D5.S3.Geometry.AngularReadouts.PermanentRootAssembly

namespace D5.S3.Geometry.AngularReadouts.SignedPermanentOneRow
open PermanentSuffixChain PermanentRootAssembly SignedPermanentInterpolation Finset
set_option autoImplicit false

private def scalarPiece (q coeff : ℚ) (hq : 0 ≤ q) : Piece where
  graph := (scalar q).exchange
  coeff := coeff
  value := q
  nonnegative := (scalar q).exchange_nonnegative (fun _ _ => hq)
  positive := by
    have he : (scalar q).exchange.closed = (scalar q).exposed :=
      MarkedPermanentComparison.wrap_closed (scalar q).mat _ _
    rw [he,scalar_exposed]
    norm_num
  ratio := by
    have he : (scalar q).exchange.closed = (scalar q).exposed :=
      MarkedPermanentComparison.wrap_closed (scalar q).mat _ _
    have hp : (scalar q).exchange.exposed = (scalar q).closed :=
      MarkedPermanentComparison.wrap_exposed (scalar q).mat _ _
    rw [he,hp,scalar_exposed,scalar_closed,mul_one]

/-- Add X+1 on the diagonal, which vanishes at the source point and
makes every sampled diagonal strictly positive at every natural node. -/
noncomputable def shiftedEntry {n : ℕ} (A : Sq n) (i j : Fin n) : Polynomial ℚ :=
  entry (A i j) + if i = j then Polynomial.X+1 else 0

noncomputable def shifted {n : ℕ} (A : Sq n) (t : ℚ) : Sq n :=
  Matrix.of fun i j => (shiftedEntry A i j).eval t

theorem shifted_eval {n : ℕ} (A : Sq n) (t : ℚ) (i j : Fin n) :
    shifted A t i j = sample A t i j + if i = j then t+1 else 0 := by
  by_cases h : i = j <;> simp [shifted,shiftedEntry,sample,h]

theorem shifted_expansion {n : ℕ} (A : Sq n) :
    A.permanent = ∑ j : Fin (n+1), coefficient j * (shifted A (node j)).permanent := by
  let P := (Matrix.of (shiftedEntry A)).permanent
  have degree : P.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p _
    apply (Polynomial.natDegree_prod_le _ _).trans
    have one (j : Fin n) : (shiftedEntry A (p j) j).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le
      · unfold entry
        split_ifs
        · exact (Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X
        · simp
      · split_ifs
        · apply Polynomial.natDegree_add_le_of_degree_le <;> simp
        · simp
    simpa using Finset.sum_le_sum (s := univ) (fun j _ => one j)
  have val (t : ℚ) : P.eval t = (shifted A t).permanent := by
    simp [P,shifted,Matrix.permanent,Polynomial.eval_finsetSum,Polynomial.eval_prod]
  have src : shifted A (-1) = A := by
    ext i j
    simp [shifted_eval,source]
  simpa only [val,src] using at_neg_one P degree

noncomputable def samplePiece {n : ℕ} (A : Sq n) (j : Fin (n+1)) (coeff : ℚ) : Piece :=
  match n with
  | 0 => scalarPiece 1 coeff (by norm_num)
  | k+1 => pivotPiece (shifted A (node j)) coeff
      (fun i l => by
        rw [shifted_eval]
        apply add_nonneg (sample_nonneg A _ (Nat.cast_nonneg _) i l)
        split_ifs <;> first | exact le_rfl | exact add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (fun i => by
        simp only [shifted_eval,ite_true,eq_self]
        exact add_pos_of_nonneg_of_pos (sample_nonneg A _ (Nat.cast_nonneg _) i i)
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))

theorem sample_spec {n : ℕ} (A : Sq n) (j : Fin (n+1)) (c : ℚ) :
    (samplePiece A j c).value = (shifted A (node j)).permanent ∧
    (samplePiece A j c).coeff = c ∧ 2*Fintype.card (samplePiece A j c).graph.V ≤ n*(n+1)+4 := by
  cases n with
  | zero =>
    exact ⟨(Matrix.permanent_isEmpty (A := shifted A (node j))).symm,rfl,by change 4 ≤ 4; decide⟩
  | succ n =>
    refine ⟨rfl,rfl,?_⟩
    change 2 * Fintype.card (Option (suffix n (shifted A (node j))).V) ≤ _
    rw [Fintype.card_option,Nat.mul_add,suffix_dimension]
    change (n+1)*(n+2) + 2*1 ≤ (n+1)*(n+2) + 4
    omega

noncomputable def markedRow (ts : List Piece) := (Fintype.equivFin _ : (root ts).V ≃ _) (root ts).row

noncomputable def magnitude (ts : List Piece) : Sq (Fintype.card (root ts).V) :=
  Matrix.of fun i j => |data ts i j|

noncomputable def negativeColumns (ts : List Piece) : Finset (Fin (Fintype.card (root ts).V)) :=
  univ.filter fun j => data ts (markedRow ts) j < 0

theorem recover (ts : List Piece) :
    SignedRowPartition.matrix (magnitude ts) (markedRow ts) (negativeColumns ts) 1 = data ts := by
  let e := Fintype.equivFin (root ts).V
  ext i j
  by_cases hi : i = markedRow ts
  · subst i
    by_cases h : data ts (markedRow ts) j < 0 <;>
      simp [SignedRowPartition.matrix,magnitude,negativeColumns,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
  · have hn : 0 ≤ data ts i j := root_sign ts (e.symm i) (e.symm j)
        (fun h => hi (by simpa [e,markedRow] using congrArg e h))
    simp [SignedRowPartition.matrix,magnitude,hi,abs_of_nonneg hn]

/-- Bound for a list of output components with at most b vertices on a side
after doubling their cardinalities. -/
private theorem twice_total (ts : List Piece) (b : ℕ) (h : ∀ t ∈ ts, 2*Fintype.card t.graph.V ≤ b) :
    2*Fintype.card (root ts).V ≤ 2 + ts.length*b := by
  rw [root_dimension,Nat.mul_add]
  apply Nat.add_le_add_left
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul]
    have ht := h t (List.mem_cons_self ..)
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- The sample list actually assembled at the root for one weighted input. -/
noncomputable def pieces {n : ℕ} (A : Sq n) (weight : ℚ) : List Piece :=
  (univ : Finset (Fin (n+1))).toList.map fun j => samplePiece A j (weight * coefficient j)

theorem pieces_spec {n : ℕ} (A : Sq n) (weight : ℚ) :
    total (pieces A weight) = weight*A.permanent ∧
      2*((pieces A weight).map fun t => Fintype.card t.graph.V).sum ≤ (n+1)*(n*(n+1)+4) := by
  classical
  let t (j : Fin (n+1)) := samplePiece A j (weight * coefficient j)
  have h (j : Fin (n+1)) := sample_spec A j (weight * coefficient j)
  let ts := (univ : Finset (Fin (n+1))).toList.map t
  have sum : total ts = weight*A.permanent := by
    rw [shifted_expansion A,Finset.mul_sum]
    simp only [total,ts,List.map_map,Function.comp_apply,Finset.sum_map_toList,t,fun j => (h j).2.1,fun j => (h j).1,mul_assoc]
  have cap := twice_total ts (n*(n+1)+4) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (h j).2.2)
  rw [root_dimension,Nat.mul_add] at cap
  refine ⟨sum,?_⟩
  simpa [pieces,ts,t] using cap

def Realization (target : ℚ) (bound : ℕ) : Prop :=
  ∃ (m : ℕ) (B : Sq m) (r : Fin m) (S : Finset (Fin m)) (K : ℚ),
    2*m ≤ 2+bound ∧ (∀ i j, 0 ≤ B i j) ∧ 0 < K ∧
    GridPortPartition.partition (fun c : GridIncidence.Cell m =>
      SignedRowPartition.matrix B r S 1 c.1 c.2) = K*target

private theorem realize_list (ts : List Piece) (target : ℚ) (bound : ℕ)
    (hs : total ts = target) (hb : 2*(ts.map fun t => Fintype.card t.graph.V).sum ≤ bound) :
    Realization target bound := by
  refine ⟨_,magnitude ts,markedRow ts,negativeColumns ts,(root ts).exposed,?_,
    fun i j => abs_nonneg _,root_positive ts,?_⟩
  · rw [root_dimension,Nat.mul_add]
    exact Nat.add_le_add_left hb 2
  · rw [recover,angular_total,hs]

/-- The signed input may have order zero, be singular, or include arbitrary
rational weights. The output magnitudes are nonnegative. -/
theorem signed_to_angular {n : ℕ} (A : Sq n) :
    Realization A.permanent ((n+1)*(n*(n+1)+4)) := by
  obtain ⟨h,cap⟩ := pieces_spec A 1
  exact realize_list (pieces A 1) _ _ (by simpa using h) cap

/-- Compare independently scaled signed permanents, allowing different input
orders. The same positive factor multiplies the whole difference. -/
theorem comparison_to_angular {n k : ℕ} (A : Sq n) (B : Sq k) (u v : ℚ) :
    Realization (u*A.permanent-v*B.permanent)
      ((n+1)*(n*(n+1)+4) + (k+1)*(k*(k+1)+4)) := by
  obtain ⟨hx,cx⟩ := pieces_spec A u
  obtain ⟨hy,cy⟩ := pieces_spec B (-v)
  apply realize_list (pieces A u ++ pieces B (-v))
  · simpa [total,sub_eq_add_neg] using congrArg₂ (· + ·) hx hy
  · simpa [Nat.mul_add] using Nat.add_le_add cx cy

end D5.S3.Geometry.AngularReadouts.SignedPermanentOneRow
