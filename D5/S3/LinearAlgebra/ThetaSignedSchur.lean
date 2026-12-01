/- GID: D5/S3/LinearAlgebra/ThetaSignedSchur
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/ThetaSignedSchur
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the signed path distribution and establish the scalar and normalized matrix reductions. -/

import D5.S3.LinearAlgebra.FourPathGeometry
import D5.S3.QuadraticForms.OrderedContactPsdCompletion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Sign distribution and scalar matrix reduction

UNCOMPILED source draft. The sign-sensitive reductions and normalization
use the copositive and graph-reduction draft dependencies.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u w

section MatrixSigns

variable {V : Type u} [Fintype V]

/-- Real diagonal congruence, used both for masking vertices and for positive
normalization. -/
def diagonalScale [DecidableEq V] (d : V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (Matrix.diagonal d)ᴴ * A * Matrix.diagonal d

@[simp] theorem diagonalScale_apply [DecidableEq V] (d : V → ℝ)
    (A : Matrix V V ℝ) (i j : V) : diagonalScale d A i j = d i * A i j * d j := by
  rw [diagonalScale, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem diagonal_nonneg [DecidableEq V] {d : V → ℝ} (hd : ∀ i, 0 ≤ d i)
    (i j : V) : 0 ≤ Matrix.diagonal d i j := by
  by_cases h : i = j
  · subst j
    simpa using hd i
  · simp [Matrix.diagonal_apply, h]

private theorem cop_diagonalScale [DecidableEq V] {A : Matrix V V ℝ} (hA : COP A)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) : COP (diagonalScale d A) :=
  hA.cop_congr_nonneg (Matrix.diagonal d) (diagonal_nonneg hd)

private theorem spn_diagonalScale [DecidableEq V] {A : Matrix V V ℝ} (hA : SPN A)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) : SPN (diagonalScale d A) :=
  hA.spn_congr_nonneg (Matrix.diagonal d) (diagonal_nonneg hd)

/-- The graph of strictly negative off-diagonal entries. -/
def negativeSupport (A : Matrix V V ℝ) (hA : A.IsHermitian) : SimpleGraph V where
  Adj i j := i ≠ j ∧ A i j < 0
  symm.symm i j h := ⟨h.1.symm, by rw [hA.isSymm.apply i j]; exact h.2⟩
  loopless.irrefl i h := h.1 rfl

private theorem negativeSupport_le {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hSupp : SupportedOn G A) : negativeSupport A hA ≤ G := by
  intro i j h
  change i ≠ j ∧ A i j < 0 at h
  by_contra hn
  exact h.2.ne (hSupp i j h.1 hn)

private theorem walk_stays {G : SimpleGraph V} {p : V → Prop}
    (hstep : ∀ i j, G.Adj i j → p i → p j) {a b : V}
    (w : G.Walk a b) : p a → p b := by
  induction w with
  | nil => exact id
  | @cons i j k h w ih => exact fun hi => ih (hstep i j h hi)

private theorem walk_crosses {G : SimpleGraph V} {p : V → Prop} {a b : V}
    (w : G.Walk a b) (ha : p a) (hb : ¬ p b) :
    ∃ i j, G.Adj i j ∧ p i ∧ ¬ p j := by
  classical
  by_contra hn
  have hstep (i j : V) (hij : G.Adj i j) (hi : p i) : p j := by
    by_contra hj
    exact hn ⟨i, j, hij, hi, hj⟩
  exact hb (walk_stays hstep w ha)

namespace FourPaths

variable {G : SimpleGraph V} {s t : V} (P : FourPaths G s t)

/-- On the four-path support, a non-SPN copositive matrix must have a connected
negative graph. Each proper negative component masks at least one graph edge
and so is covered by the already proved deletion criterion. -/
theorem negative_connected_of_not_spn (P : FourPaths G s t) {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (hn : ¬ SPN A) : (negativeSupport A hA.isHermitian).Connected := by
  classical
  let N := negativeSupport A hA.isHermitian
  by_contra hN
  letI : Fintype N.ConnectedComponent := Fintype.ofFinite _
  let f : V → N.ConnectedComponent := N.connectedComponentMk
  have hcross (i j : V) (hij : f i ≠ f j) : 0 ≤ A i j := by
    apply le_of_not_gt
    intro hneg
    apply hij
    have hne : i ≠ j := fun h => hij (congrArg f h)
    exact SimpleGraph.ConnectedComponent.sound (show N.Adj i j from ⟨hne, hneg⟩).reachable
  apply hn
  apply spn_of_partition hA.isHermitian f hcross
  intro c
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have hf : f v = c := hv
  obtain ⟨w, hw⟩ : ∃ w : V, f w ≠ c := by
    by_contra! hall
    apply hN
    refine ⟨?_, ⟨v⟩⟩
    intro i j
    exact SimpleGraph.ConnectedComponent.exact ((hall i).trans (hall j).symm)
  obtain ⟨p⟩ := P.connected.preconnected v w
  obtain ⟨i, j, hij, hi, hj⟩ := walk_crosses p hf hw
  let d : V → ℝ := fun k => if f k = c then 1 else 0
  let B := diagonalScale d A
  have hd (k : V) : 0 ≤ d k := by dsimp [d]; split <;> norm_num
  have hB : COP B := cop_diagonalScale hA d hd
  have hBs : SupportedOn G B := by
    intro a b hab hnot
    simp [B, hSupp a b hab hnot]
  have hBij : B i j = 0 := by simp [B, d, hj]
  have hsp := P.spn_of_zero_edge hB hBs hij hBij
  let e : {k : V // f k = c} → V := Subtype.val
  have heq : B.submatrix e e = A.submatrix e e := by
    ext a b
    simp [B, d, e, a.property, b.property]
  exact heq ▸ hsp.submatrix e

/-- A non-SPN supported COP matrix has exactly three positive undirected
edges. The complement of the negative edge set in the support is precisely
these positive edges, since a zero edge would force SPN. -/
theorem positive_edge_count_of_not_spn (P : FourPaths G s t) {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (hn : ¬ SPN A) :
    ∃ E : Finset (Sym2 V), E.card = 3 ∧
      (∀ e ∈ E, e ∈ G.edgeSet) ∧
      ∀ i j : V, i ≠ j → (s(i,j) ∈ E ↔ 0 < A i j) := by
  classical
  let N := negativeSupport A hA.isHermitian
  let E := G.edgeFinset \ N.edgeFinset
  have hNG : N ≤ G := negativeSupport_le hA.isHermitian hSupp
  have hN : N.Connected := P.negative_connected_of_not_spn hA hSupp hn
  have hcardN : Fintype.card V ≤ N.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
      hN.card_vert_le_card_edgeSet_add_one
  have hcardG : G.edgeFinset.card = Fintype.card V + 2 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using P.card_edges
  have hcardE : E.card + N.edgeFinset.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hNG)
  have hpos (i j : V) (hij : i ≠ j) : s(i,j) ∈ E ↔ 0 < A i j := by
    change s(i,j) ∈ G.edgeFinset \ N.edgeFinset ↔ _
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    change G.Adj i j ∧ ¬ (i ≠ j ∧ A i j < 0) ↔ 0 < A i j
    constructor
    · rintro ⟨hadj, hnot⟩
      have hne : A i j ≠ 0 := fun hz => hn (P.spn_of_zero_edge hA hSupp hadj hz)
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hnot ⟨hij, h⟩)) hne.symm
    · intro h
      refine ⟨?_, fun hneg => (not_lt_of_ge h.le) hneg.2⟩
      by_contra hnot
      exact h.ne' (hSupp i j hij hnot)
  have hEgt : 2 < E.card := by
    by_contra hle
    exact hn (hA.spn_of_two_positive_pairs E (le_of_not_gt hle)
      (fun i j hij hp => (hpos i j hij).mpr hp))
  exact ⟨E, by omega, fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1, hpos⟩

/-- The negative graph cannot contain an escape from the interior segment
between two positive edges of a path. Consequently each of the four paths
has at most one positive edge. -/
theorem at_most_one_positive_on_path {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (hn : ¬ SPN A) (k : Fin 4)
    {a b : ℕ} (ha : a < (P.walk k).length) (hb : b < (P.walk k).length)
    (hpa : 0 < A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)))
    (hpb : 0 < A ((P.walk k).getVert b) ((P.walk k).getVert (b+1))) : a = b := by
  classical
  let p := P.walk k
  let N := negativeSupport A hA.isHermitian
  have hN : N.Connected := P.negative_connected_of_not_spn hA hSupp hn
  suffices hno : ∀ a b : ℕ, a < b → b < p.length →
      0 < A (p.getVert a) (p.getVert (a+1)) →
      0 < A (p.getVert b) (p.getVert (b+1)) → False by
    rcases lt_trichotomy a b with h | h | h
    · exact (hno a b h hb hpa hpb).elim
    · exact h
    · exact (hno b a h ha hpb hpa).elim
  intro a b hab hb hpa hpb
  let inside (v : V) : Prop := ∃ i : ℕ, a < i ∧ i ≤ b ∧ p.getVert i = v
  have hstart : inside (p.getVert (a+1)) := ⟨a+1, by omega, by omega, rfl⟩
  have hend : ¬ inside s := by
    rintro ⟨i, hai, hib, his⟩
    have hi := (P.walk_isPath k).getVert_eq_start_iff (show i ≤ p.length by omega)
    have hi0 := hi.mp his
    omega
  have hstep (v w : V) (hvw : N.Adj v w) (hv : inside v) : inside w := by
    obtain ⟨i, hai, hib, rfl⟩ := hv
    have hiv : p.getVert i ≠ s := by
      intro h
      have hi0 := ((P.walk_isPath k).getVert_eq_start_iff (show i ≤ p.length by omega)).mp h
      omega
    have hit : p.getVert i ≠ t := by
      intro h
      have hil := ((P.walk_isPath k).getVert_eq_end_iff (show i ≤ p.length by omega)).mp h
      omega
    have hGadj := (negativeSupport_le hA.isHermitian hSupp) hvw
    obtain ⟨l, hel⟩ := P.edge_cover _ (SimpleGraph.mem_edgeSet.mpr hGadj)
    have hm : p.getVert i ∈ (P.walk l).support := (P.walk l).fst_mem_support_of_mem_edges hel
    have hlk : l = k := by
      by_contra hne
      exact (P.internal_disjoint l k hne _ hm (p.getVert_mem_support i)).elim hiv hit
    subst l
    obtain ⟨j, hj, heq⟩ := p.mk_mem_edges_iff_exists.mp hel
    have hp := (P.walk_isPath k).getVert_injOn
    have hneg : A (p.getVert i) w < 0 := hvw.2
    rcases Sym2.eq_iff.mp heq with ⟨hji, hjw⟩ | ⟨hjw, hji⟩
    · have hidx : j = i := hp (show j ≤ p.length by omega) (show i ≤ p.length by omega) hji
      subst j
      by_cases hh : i < b
      · exact ⟨i+1, by omega, by omega, hjw⟩
      · have hi' : i = b := by omega
        subst i
        rw [← hjw] at hneg
        exact (not_lt_of_ge hpb.le hneg).elim
    · have hidx : j + 1 = i := hp (show j+1 ≤ p.length by omega) (show i ≤ p.length by omega) hji
      by_cases hh : a < j
      · exact ⟨j, hh, by omega, hjw⟩
      · have hj' : j = a := by omega
        subst j
        rw [← hidx, ← hjw] at hneg
        have hpos : 0 < A (p.getVert (a+1)) (p.getVert a) := by
          rw [hA.isHermitian.isSymm.apply (p.getVert a) (p.getVert (a+1))]
          exact hpa
        exact (not_lt_of_ge hpos.le hneg).elim
  obtain ⟨w⟩ := hN.preconnected (p.getVert (a+1)) s
  exact hend (walk_stays hstep w hstart)

end FourPaths

end MatrixSigns

section SignedPaths

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {s t : V}

namespace FourPaths

variable (P : FourPaths G s t)

/-- Exactly one path is all negative and each of the other three has a unique
positive position. All remaining path edges are strictly negative. -/
theorem signed_path_distribution_of_not_spn {A : Matrix V V ℝ} (hA : COP A)
    (hSupp : SupportedOn G A) (hn : ¬ SPN A) :
    ∃ k : Fin 4,
      (∀ a < (P.walk k).length,
        A ((P.walk k).getVert a) ((P.walk k).getVert (a+1)) < 0) ∧
      ∀ l : Fin 4, l ≠ k → ∃ a < (P.walk l).length,
        0 < A ((P.walk l).getVert a) ((P.walk l).getVert (a+1)) ∧
        ∀ b < (P.walk l).length, b ≠ a →
          A ((P.walk l).getVert b) ((P.walk l).getVert (b+1)) < 0 := by
  classical
  obtain ⟨E, hE, hEG, hpos⟩ := P.positive_edge_count_of_not_spn hA hSupp hn
  let S (i : Fin 4) := P.pathEdges i ∩ E
  have hposition (l : Fin 4) {e : Sym2 V} (he : e ∈ S l) :
      ∃ a < (P.walk l).length,
        s((P.walk l).getVert a, (P.walk l).getVert (a+1)) = e ∧
        0 < A ((P.walk l).getVert a) ((P.walk l).getVert (a+1)) := by
    obtain ⟨x,y⟩ := e
    obtain ⟨a, ha, hpair⟩ := (P.walk l).mk_mem_edges_iff_exists.mp
      (List.mem_toFinset.mp (Finset.mem_inter.mp he).1)
    refine ⟨a, ha, hpair, ?_⟩
    apply (hpos _ _ ((P.walk l).adj_getVert_succ ha).ne).mp
    rw [hpair]
    exact (Finset.mem_inter.mp he).2
  have hcap (l : Fin 4) : (S l).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨a, ha, hea, hpa⟩ := hposition l he
    obtain ⟨b, hb, hfb, hpb⟩ := hposition l hf
    have hab := P.at_most_one_positive_on_path hA hSupp hn l ha hb hpa hpb
    exact hea.symm.trans (hab ▸ hfb)
  have hds : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro e he hf
    exact (Finset.disjoint_left.mp (P.edge_disjoint_finset hi hj hij))
      (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
  have hcover : Finset.univ.biUnion S = E := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨l, _, hl⟩
      exact (Finset.mem_inter.mp hl).2
    · intro he
      obtain ⟨l, hl⟩ := P.edge_cover e (hEG e he)
      exact ⟨l, Finset.mem_univ _, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hl, he⟩⟩
  have hsum : (∑ l : Fin 4, (S l).card) = 3 := by
    rw [← Finset.card_biUnion hds, hcover, hE]
  have h4 : (S 0).card + (S 1).card + (S 2).card + (S 3).card = 3 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, (S k).card = 0 := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    omega
  have hone (l : Fin 4) (hl : l ≠ k) : (S l).card = 1 := by
    have h0 := hcap 0
    have h1 := hcap 1
    have h2 := hcap 2
    have h3 := hcap 3
    fin_cases k <;> fin_cases l <;> simp_all <;> omega
  have hnegative (l : Fin 4) (a : ℕ) (ha : a < (P.walk l).length)
      (hnot : ¬ 0 < A ((P.walk l).getVert a) ((P.walk l).getVert (a+1))) :
      A ((P.walk l).getVert a) ((P.walk l).getVert (a+1)) < 0 := by
    have hne := (P.walk l).adj_getVert_succ ha
    have hzero : A ((P.walk l).getVert a) ((P.walk l).getVert (a+1)) ≠ 0 :=
      fun hz => hn (P.spn_of_zero_edge hA hSupp hne hz)
    exact lt_of_le_of_ne (le_of_not_gt hnot) hzero
  refine ⟨k, ?_, ?_⟩
  · intro a ha
    apply hnegative k a ha
    intro hp
    let e := s((P.walk k).getVert a, (P.walk k).getVert (a+1))
    have hmem : e ∈ S k := by
      apply Finset.mem_inter.mpr
      refine ⟨List.mem_toFinset.mpr ((P.walk k).mk_mem_edges_iff_exists.mpr ⟨a, ha, rfl⟩), ?_⟩
      exact (hpos _ _ ((P.walk k).adj_getVert_succ ha).ne).mpr hp
    have hc := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · intro l hl
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (S l).card by rw [hone l hl]; decide)
    obtain ⟨a, ha, _, hp⟩ := hposition l he
    refine ⟨a, ha, hp, fun b hb hba => hnegative l b hb ?_⟩
    intro hpb
    exact hba (P.at_most_one_positive_on_path hA hSupp hn l hb ha hpb hp)

end FourPaths

end SignedPaths

section LocalMatrixReduction

variable {V : Type u} [Fintype V]

/-- Schur elimination of a vertex via the actual complement index type. -/
def eliminateVertex (A : Matrix V V ℝ) (r : V) : Matrix {i // i ≠ r} {i // i ≠ r} ℝ :=
  scalarSchur (A.submatrix Subtype.val Subtype.val) (fun i => A i.val r) (A r r)

/-- A strictly negative incident entry in a COP matrix forces a positive pivot. -/
theorem positive_diag_of_negative_entry {A : Matrix V V ℝ} (hA : COP A)
    {i j : V} (hneg : A i j < 0) : 0 < A i i := by
  have hnonneg := hA.diag_nonneg i
  by_contra hp
  have hz : A i i = 0 := le_antisymm (le_of_not_gt hp) hnonneg
  exact (not_lt_of_ge (hA.row_nonneg_of_diag_eq_zero hz j)) hneg

/-- When all incident entries are nonpositive and the pivot is positive,
Schur elimination preserves COP and transports SPN back to the original matrix. -/
theorem eliminateVertex_cop_and_spn_restore {A : Matrix V V ℝ} (hA : COP A) (r : V)
    (hr : 0 < A r r) (hrow : ∀ i, i ≠ r → A i r ≤ 0) :
    COP (eliminateVertex A r) ∧ (SPN (eliminateVertex A r) → SPN A) := by
  classical
  let ρ := {i : V // i ≠ r}
  let e := Equiv.optionSubtypeNe r
  let Q : Matrix ρ ρ ℝ := A.submatrix Subtype.val Subtype.val
  let b : ρ → ℝ := fun i => A i.val r
  have he : A.submatrix e e = borderMatrix Q b (A r r) := by
    ext i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact hA.isHermitian.isSymm.apply j.val r
    | some i => cases j <;> rfl
  have hc : COP (borderMatrix Q b (A r r)) := by
    rw [← he]
    exact hA.submatrix e.toEmbedding
  refine ⟨hc.scalarSchur_cop hr (fun i => hrow i.val i.property), ?_⟩
  intro hS
  have hsp : SPN (borderMatrix Q b (A r r)) := spn_borderMatrix_of_scalarSchur hr hS
  rw [← he] at hsp
  have hs := hsp.submatrix e.symm
  have hreindex : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact hreindex ▸ hs

/-- Eliminating a degree-two vertex on two negative edges. The original
neighbors must be distinct, both different from the pivot, and have zero
mutual entry. The new mutual entry is strictly negative, and every other
residual off-diagonal entry stays exactly the same. -/
theorem eliminate_negative_degree_two {A : Matrix V V ℝ} (hA : COP A)
    {r l q : V} (hlr : l ≠ r) (hqr : q ≠ r) (hlq : l ≠ q)
    (hl : A l r < 0) (hq : A q r < 0) (hzero : A l q = 0)
    (hrow : ∀ i, i ≠ r → i ≠ l → i ≠ q → A i r = 0) :
    let S := eliminateVertex A r
    COP S ∧ (SPN S → SPN A) ∧
      S ⟨l, hlr⟩ ⟨q, hqr⟩ < 0 ∧
      (∀ i j : {i // i ≠ r}, i ≠ j →
        ¬ ((i.val = l ∧ j.val = q) ∨ (i.val = q ∧ j.val = l)) → S i j = A i.val j.val) := by
  have hr : 0 < A r r := positive_diag_of_negative_entry hA
    (by rw [hA.isHermitian.isSymm.apply r l]; exact hl)
  have hn (i : V) (hi : i ≠ r) : A i r ≤ 0 := by
    by_cases hil : i = l
    · simpa [hil] using hl.le
    by_cases hiq : i = q
    · simpa [hiq] using hq.le
    rw [hrow i hi hil hiq]
  obtain ⟨hcop, hspn⟩ := eliminateVertex_cop_and_spn_restore hA r hr hn
  refine ⟨hcop, hspn, ?_, ?_⟩
  · change A l q - A l r * A q r / A r r < 0
    rw [hzero, zero_sub]
    exact neg_neg_of_pos (div_pos (mul_pos_of_neg_of_neg hl hq) hr)
  · intro i j hij hab
    change A i.val j.val - A i.val r * A j.val r / A r r = A i.val j.val
    by_cases hi : i.val = l ∨ i.val = q
    · have hj : j.val ≠ l ∧ j.val ≠ q := by
        constructor
        · intro h
          rcases hi with hi | hi
          · exact hij (Subtype.ext (hi.trans h.symm))
          · exact hab (Or.inr ⟨hi,h⟩)
        · intro h
          rcases hi with hi | hi
          · exact hab (Or.inl ⟨hi,h⟩)
          · exact hij (Subtype.ext (hi.trans h.symm))
      rw [hrow j.val j.property hj.1 hj.2, mul_zero, zero_div, sub_zero]
    · push_neg at hi
      rw [hrow i.val i.property hi.1 hi.2, zero_mul, zero_div, sub_zero]

/-- Splitting a positive edge incident to the distinguished coordinate,
with the incident weight moved to the new coordinate, yields a non-SPN
counterexample whenever the original matrix is a COP non-SPN matrix.
The new edge at the old coordinate is negative and the moved edge is positive.
The remaining incident entries and residual off-diagonal entries agree exactly. -/
theorem exists_positive_edge_padding {ι : Type u} [Fintype ι]
    {A : Matrix (Option ι) (Option ι) ℝ} (hA : COP A) (hn : ¬ SPN A) (r : ι)
    (ha : 0 < A (some r) none) :
    ∃ B : Matrix (Option (Option ι)) (Option (Option ι)) ℝ,
      COP B ∧ ¬ SPN B ∧
      B none (some none) < 0 ∧ B (some none) (some (some r)) = A (some r) none ∧
      B none (some (some r)) = 0 ∧
      (∀ i, i ≠ r → B none (some (some i)) = A (some i) none ∧
        B (some none) (some (some i)) = 0) ∧
      (∀ i j, i ≠ j → B (some (some i)) (some (some j)) = A (some i) (some j)) := by
  classical
  let c : ι → ℝ := fun i => if i = r then A (some i) none else 0
  let b : ι → ℝ := fun i => A (some i) none - c i
  have hbc (i : ι) : b i + c i = A (some i) none := by dsimp [b]; ring
  have hex : ∃ ε : ℝ, 0 < ε ∧ ¬ SPN
      (splitMatrix (regularize A ε) b c (1 + (∑ i, c i ^ 2) / ε)) := by
    by_contra h
    apply hn
    apply spn_of_split_regularize hA b c hbc
    intro ε hε
    by_contra hn'
    exact h ⟨ε,hε,hn'⟩
  obtain ⟨ε,hε,hnε⟩ := hex
  let t : ℝ := 1 + (∑ i, c i ^ 2) / ε
  have ht : (∑ i, c i ^ 2) / ε < t := by dsimp [t]; linarith
  have ht0 : 0 < t := (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hε.le).trans_lt ht
  let B := splitMatrix (regularize A ε) b c t
  refine ⟨B, cop_splitMatrix_regularize hA b c hbc hε ht, hnε, ?_, ?_, ?_, ?_, ?_⟩
  · change -t < 0
    exact neg_neg_of_pos ht0
  · change c r = A (some r) none
    simp [c]
  · change b r = 0
    simp [b,c]
  · intro i hi
    change b i = A (some i) none ∧ c i = 0
    simp [b,c,hi]
  · intro i j hij
    change regularize A ε (some i) (some j) = A (some i) (some j)
    exact regularize_apply_offdiag _ _ (fun h => hij (Option.some.inj h))

end LocalMatrixReduction

section H3Normalization

open D5.S3.QuadraticForms.OrderedContactPsdCompletion
open BranchVertex

/-- The exact signed H3 support, including zero at every off-diagonal nonedge. -/
structure H3Signs (A : Matrix BranchVertex BranchVertex ℝ) : Prop where
  hub : A u v < 0
  left : ∀ i : Fin 3, A u (x i) < 0
  right : ∀ i : Fin 3, A v (y i) < 0
  middle : ∀ i : Fin 3, 0 < A (x i) (y i)
  nonedges : ∀ i j : BranchVertex, i ≠ j →
    branchMatrix 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) i j = 0 → A i j = 0

private theorem H3Signs.diag_positive {A : Matrix BranchVertex BranchVertex ℝ}
    (hA : COP A) (h : H3Signs A) (i : BranchVertex) : 0 < A i i := by
  cases i with
  | u => exact positive_diag_of_negative_entry hA h.hub
  | v =>
    apply positive_diag_of_negative_entry hA (j := u)
    rw [hA.isHermitian.isSymm.apply u v]
    exact h.hub
  | x i =>
    apply positive_diag_of_negative_entry hA (j := u)
    rw [hA.isHermitian.isSymm.apply u (x i)]
    exact h.left i
  | y i =>
    apply positive_diag_of_negative_entry hA (j := v)
    rw [hA.isHermitian.isSymm.apply v (y i)]
    exact h.right i

/-- The normalized eight-vertex COP-to-SPN theorem suffices for every COP
matrix on the exact H3 sign pattern. All diagonal entries are forced strictly
positive by the incident negative edges, so inverse-square-root normalization
and the inverse congruence are valid. -/
theorem spn_of_h3_signs
    (hCore : ∀ (r : ℝ) (c d t : Fin 3 → ℝ),
      0 < r → (∀ i, 0 < c i) → (∀ i, 0 < d i) → (∀ i, 0 < t i) →
      COP (branchMatrix r c d t) → SPN (branchMatrix r c d t))
    {A : Matrix BranchVertex BranchVertex ℝ} (hA : COP A) (h : H3Signs A) : SPN A := by
  classical
  let a : BranchVertex → ℝ := fun i => Real.sqrt (A i i)
  let d : BranchVertex → ℝ := fun i => (a i)⁻¹
  have ha (i : BranchVertex) : 0 < a i := Real.sqrt_pos.mpr (h.diag_positive hA i)
  have hd (i : BranchVertex) : 0 < d i := inv_pos.mpr (ha i)
  have ha_sq (i : BranchVertex) : a i * a i = A i i :=
    Real.mul_self_sqrt (hA.diag_nonneg i)
  let B := diagonalScale d A
  have hB : COP B := cop_diagonalScale hA d (fun i => (hd i).le)
  have hdiag (i : BranchVertex) : B i i = 1 := by
    change diagonalScale d A i i = 1
    rw [diagonalScale_apply, ← ha_sq]
    dsimp [d]
    field_simp [(ha i).ne'] <;> ring
  have hsign (i j : BranchVertex) (hij : A i j < 0) : B i j < 0 := by
    change diagonalScale d A i j < 0
    rw [diagonalScale_apply]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hd i) hij) (hd j)
  have hpos (i j : BranchVertex) (hij : 0 < A i j) : 0 < B i j := by
    change 0 < diagonalScale d A i j
    rw [diagonalScale_apply]
    exact mul_pos (mul_pos (hd i) hij) (hd j)
  have hz (i j : BranchVertex) (hij : i ≠ j)
      (hz' : branchMatrix 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) i j = 0) : B i j = 0 := by
    change diagonalScale d A i j = 0
    rw [diagonalScale_apply, h.nonedges i j hij hz', mul_zero, zero_mul]
  let r := -B u v
  let c : Fin 3 → ℝ := fun i => -B u (x i)
  let e : Fin 3 → ℝ := fun i => -B v (y i)
  let t : Fin 3 → ℝ := fun i => B (x i) (y i)
  have hr : 0 < r := neg_pos.mpr (hsign _ _ h.hub)
  have hc (i : Fin 3) : 0 < c i := neg_pos.mpr (hsign _ _ (h.left i))
  have he (i : Fin 3) : 0 < e i := neg_pos.mpr (hsign _ _ (h.right i))
  have ht (i : Fin 3) : 0 < t i := hpos _ _ (h.middle i)
  have hzeroUX (i : Fin 3) : B u (y i) = 0 := hz _ _ (by simp) (by rfl)
  have hzeroVX (i : Fin 3) : B v (x i) = 0 := hz _ _ (by simp) (by rfl)
  have hxx (i j : Fin 3) (hij : i ≠ j) : B (x i) (x j) = 0 :=
    hz _ _ (by simpa using hij) (by simp [branchMatrix, hij])
  have hyy (i j : Fin 3) (hij : i ≠ j) : B (y i) (y j) = 0 :=
    hz _ _ (by simpa using hij) (by simp [branchMatrix, hij])
  have hxy (i j : Fin 3) (hij : i ≠ j) : B (x i) (y j) = 0 :=
    hz _ _ (by simp) (by simp [branchMatrix, hij])
  have hEq : B = branchMatrix r c e t := by
    ext i j
    cases i with
    | u =>
      cases j with
      | u => exact hdiag u
      | v => simp [branchMatrix, r]
      | x j => simp [branchMatrix, c]
      | y j => exact hzeroUX j
    | v =>
      cases j with
      | u => simpa [branchMatrix, r] using hB.isHermitian.isSymm.apply u v
      | v => exact hdiag v
      | x j => exact hzeroVX j
      | y j => simp [branchMatrix, e]
    | x i =>
      cases j with
      | u => simpa [branchMatrix, c] using hB.isHermitian.isSymm.apply u (x i)
      | v => rw [hB.isHermitian.isSymm.apply v (x i)]; exact hzeroVX i
      | x j =>
        by_cases hij : i = j
        · subst j; simpa [branchMatrix] using hdiag (x i)
        · simpa [branchMatrix, hij] using hxx i j hij
      | y j =>
        by_cases hij : i = j
        · subst j; simp [branchMatrix, t]
        · simpa [branchMatrix, hij] using hxy i j hij
    | y i =>
      cases j with
      | u => rw [hB.isHermitian.isSymm.apply u (y i)]; exact hzeroUX i
      | v => simpa [branchMatrix, e] using hB.isHermitian.isSymm.apply v (y i)
      | x j =>
        rw [hB.isHermitian.isSymm.apply (x j) (y i)]
        by_cases hij : j = i
        · subst j; simp [branchMatrix, t]
        · simpa [branchMatrix, hij] using hxy j i hij
      | y j =>
        by_cases hij : i = j
        · subst j; simpa [branchMatrix] using hdiag (y i)
        · simpa [branchMatrix, hij] using hyy i j hij
  have hBc : COP (branchMatrix r c e t) := hEq ▸ hB
  have hBs : SPN B := hEq.symm ▸ hCore r c e t hr hc he ht hBc
  have hrestore : diagonalScale a B = A := by
    ext i j
    change diagonalScale a (diagonalScale d A) i j = A i j
    rw [diagonalScale_apply, diagonalScale_apply]
    dsimp [d]
    field_simp [(ha i).ne', (ha j).ne'] <;> ring
  exact hrestore ▸ spn_diagonalScale hBs a (fun i => (ha i).le)

end H3Normalization

end

end D5.S3.LinearAlgebra.Copositive
