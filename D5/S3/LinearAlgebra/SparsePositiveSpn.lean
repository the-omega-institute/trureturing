/- GID: D5/S3/LinearAlgebra/SparsePositiveSpn
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/SparsePositiveSpn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: SPN decompositions from sparse positive entries and graphs of cycle rank at most two. -/

module

public import D5.S3.LinearAlgebra.Copositive
public import D5.S3.LinearAlgebra.CopositiveContact
public import D5.S3.LinearAlgebra.SpnReductions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Copositive matrices with few positive-edge endpoints

The elimination uses the nonpositive-row Schur complement and includes the
zero-pivot case. See Shaked-Monderer, *SPN graphs: when copositive = SPN*,
arXiv:1604.02172v3, Lemmas 3.3, 3.4 and 3.7 and Theorems 5.1 and 9.2.
-/

@[expose] public section


open Matrix
open scoped BigOperators

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u v

section ZeroExtension

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

/-- Extend a matrix along an embedding by zero on the omitted rows and columns. -/
private def paddingMap (e : κ ↪ ι) [DecidableEq ι] : Matrix κ ι ℝ :=
  fun i j => if e i = j then 1 else 0

private def paddedMatrix (e : κ ↪ ι) [DecidableEq ι] (B : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  (paddingMap e)ᴴ * B * paddingMap e

private theorem paddedMatrix_spn [DecidableEq ι] (e : κ ↪ ι)
    {B : Matrix κ κ ℝ} (hB : SPN B) : SPN (paddedMatrix e B) := by
  apply hB.spn_congr_nonneg
  intro i j
  unfold paddingMap
  split <;> norm_num

private theorem paddedMatrix_apply [DecidableEq ι] (e : κ ↪ ι) (B : Matrix κ κ ℝ)
    (i j : κ) : paddedMatrix e B (e i) (e j) = B i j := by
  classical
  let L := paddingMap e
  have hleft (k l : κ) : (Lᴴ * B) (e k) l = B k l := by
    rw [Matrix.mul_apply]
    simp [L, paddingMap, Matrix.conjTranspose_apply, e.injective.eq_iff, ite_mul]
  change (Lᴴ * B * L) (e i) (e j) = B i j
  rw [Matrix.mul_apply]
  calc
    (∑ k, (Lᴴ * B) (e i) k * L k (e j)) = ∑ k, B i k * L k (e j) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hleft]
    _ = B i j := by simp [L, paddingMap, e.injective.eq_iff, mul_ite]

private theorem paddedMatrix_zero_left [DecidableEq ι] (e : κ ↪ ι)
    (B : Matrix κ κ ℝ) {i : ι} (hi : i ∉ Set.range e) (j : ι) :
    paddedMatrix e B i j = 0 := by
  have hL (k : κ) : paddingMap e k i = 0 := by
    apply if_neg
    intro h
    exact hi ⟨k, h⟩
  simp [paddedMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, hL]

private theorem paddedMatrix_zero_right [DecidableEq ι] (e : κ ↪ ι)
    (B : Matrix κ κ ℝ) (i : ι) {j : ι} (hj : j ∉ Set.range e) :
    paddedMatrix e B i j = 0 := by
  have hL (k : κ) : paddingMap e k j = 0 := by
    apply if_neg
    intro h
    exact hj ⟨k, h⟩
  simp [paddedMatrix, Matrix.mul_apply, hL]

/-- A symmetric matrix with a zero row and column is SPN whenever the
principal matrix off that row is SPN. -/
theorem spn_of_zero_row {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (r : ι)
    (hr : ∀ j, A r j = 0)
    (hQ : SPN (A.submatrix (Subtype.val : {i // i ≠ r} → ι) Subtype.val)) : SPN A := by
  classical
  let e : {i : ι // i ≠ r} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let Q := A.submatrix e e
  have hpad : SPN (paddedMatrix e Q) := paddedMatrix_spn e hQ
  have hrange : r ∉ Set.range e := by
    rintro ⟨x, hx⟩
    exact x.property hx
  have heq : paddedMatrix e Q = A := by
    ext i j
    by_cases hi : i = r
    · subst i
      exact (paddedMatrix_zero_left e Q hrange j).trans (hr j).symm
    · by_cases hj : j = r
      · subst j
        rw [paddedMatrix_zero_right e Q i hrange, ← hA.isSymm.apply i r, hr]
      · let i' : {i : ι // i ≠ r} := ⟨i, hi⟩
        let j' : {i : ι // i ≠ r} := ⟨j, hj⟩
        exact paddedMatrix_apply e Q i' j'
  exact heq ▸ hpad

private theorem spn_finset_sum (s : Finset κ) (B : κ → Matrix ι ι ℝ)
    (hB : ∀ c, SPN (B c)) : SPN (∑ c ∈ s, B c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using spn_of_posSemidef (Matrix.PosSemidef.zero :
      (0 : Matrix ι ι ℝ).PosSemidef)
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hB c).add ih

/-- Combine SPN principal blocks over the fibers of a finite partition when
all entries between distinct fibers are nonnegative. -/
theorem spn_of_partition {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ι → κ)
    (hcross : ∀ i j, f i ≠ f j → 0 ≤ A i j)
    (hblocks : ∀ c : κ, SPN (A.submatrix
      (Subtype.val : {i // f i = c} → ι) Subtype.val)) : SPN A := by
  classical
  let emb (c : κ) : {i : ι // f i = c} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let B (c : κ) : Matrix ι ι ℝ := paddedMatrix (emb c) (A.submatrix (emb c) (emb c))
  have hB (c : κ) : SPN (B c) := paddedMatrix_spn (emb c) (hblocks c)
  have hentry (c : κ) (i j : ι) : B c i j = if f i = c ∧ f j = c then A i j else 0 := by
    by_cases hi : f i = c
    · by_cases hj : f j = c
      · rw [if_pos ⟨hi, hj⟩]
        exact paddedMatrix_apply (emb c) (A.submatrix (emb c) (emb c)) ⟨i, hi⟩ ⟨j, hj⟩
      · rw [if_neg (fun h => hj h.2)]
        apply paddedMatrix_zero_right
        rintro ⟨v, hv⟩
        apply hj
        change v.val = j at hv
        rw [← hv]
        exact v.property
    · rw [if_neg (fun h => hi h.1)]
      apply paddedMatrix_zero_left
      rintro ⟨v, hv⟩
      apply hi
      change v.val = i at hv
      rw [← hv]
      exact v.property
  have hsum : SPN (∑ c : κ, B c) := spn_finset_sum Finset.univ B hB
  refine hsum.of_le hA (fun i j => ?_)
  rw [Matrix.sum_apply]
  calc
    (∑ c : κ, B c i j) = B (f i) i j := by
      apply Finset.sum_eq_single (f i)
      · intro c _ hc
        rw [hentry, if_neg (fun h => hc h.1.symm)]
      · simp
    _ ≤ A i j := by
      rw [hentry]
      by_cases h : f i = f j
      · simp [h]
      · have h' : f j ≠ f i := fun he => h he.symm
        simpa [h'] using hcross i j h

end ZeroExtension

section PositiveEndpoints

private theorem spn_of_positive_endpoints_induction (n : ℕ) :
    ∀ (ι : Type u) [Fintype ι] (A : Matrix ι ι ℝ) (R : Finset ι),
      Fintype.card ι = n → COP A → R.card ≤ 4 →
      (∀ i j, i ≠ j → 0 < A i j → i ∈ R ∧ j ∈ R) → SPN A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ A R hn hA hR hendpoints
    classical
    by_cases hall : ∀ i : ι, i ∈ R
    · have hr : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hr, Finset.card_univ] at hR
      exact hA.spn_of_card_le_four hR
    obtain ⟨r, hr⟩ := not_forall.mp hall
    let ρ := {i : ι // i ≠ r}
    let e : ρ ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    let Q : Matrix ρ ρ ℝ := A.submatrix e e
    let b : ρ → ℝ := fun i => A (e i) r
    let α : ℝ := A r r
    let R' : Finset ρ := R.subtype (fun i => i ≠ r)
    have hcard : Fintype.card ρ < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (p := fun i : ι => i ≠ r) (x := r) (by simp)
    have hR' : R'.card ≤ 4 := by
      dsimp [R']
      rw [Finset.card_subtype]
      exact (Finset.card_filter_le _ _).trans hR
    have hb (i : ρ) : b i ≤ 0 := by
      apply le_of_not_gt
      intro hi
      exact hr (hendpoints (e i) r i.property hi).2
    have hQpos (i j : ρ) (hij : i ≠ j) (hp : 0 < Q i j) : i ∈ R' ∧ j ∈ R' := by
      have h := hendpoints (e i) (e j) (e.injective.ne hij) hp
      exact ⟨Finset.mem_subtype.mpr h.1, Finset.mem_subtype.mpr h.2⟩
    have hα : 0 ≤ α := hA.diag_nonneg r
    by_cases hpivot : 0 < α
    · let q := Equiv.optionSubtypeNe r
      have hborder : A.submatrix q q = borderMatrix Q b α := by
        ext i j
        cases i with
        | none =>
          cases j with
          | none => rfl
          | some j => exact hA.isHermitian.isSymm.apply (e j) r
        | some i => cases j <;> rfl
      have hC : COP (borderMatrix Q b α) := by
        rw [← hborder]
        exact hA.submatrix q.toEmbedding
      let S := scalarSchur Q b α
      have hS : COP S := hC.scalarSchur_cop hpivot hb
      have hSle (i j : ρ) : S i j ≤ Q i j := by
        change Q i j - b i * b j / α ≤ Q i j
        exact sub_le_self _ (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hb i) (hb j)) hα)
      have hSpos (i j : ρ) (hij : i ≠ j) (hpos : 0 < S i j) : i ∈ R' ∧ j ∈ R' :=
        hQpos i j hij (hpos.trans_le (hSle i j))
      have hsp : SPN S := ih (Fintype.card ρ) hcard ρ S R' rfl hS hR' hSpos
      have hborderSpn := spn_borderMatrix_of_scalarSchur hpivot hsp
      rw [← hborder] at hborderSpn
      have hspA := hborderSpn.submatrix q.symm
      have hEq : (A.submatrix q q).submatrix q.symm q.symm = A := by
        ext i j
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      exact hEq ▸ hspA
    · have hzero : α = 0 := le_antisymm (le_of_not_gt hpivot) hα
      have hz (j : ι) : A r j = 0 := by
        by_cases hj : j = r
        · simpa [hj] using hzero
        · let j' : ρ := ⟨j, hj⟩
          have hnonpos : A r j ≤ 0 := by
            rw [← hA.isHermitian.isSymm.apply r j]
            exact hb j'
          exact le_antisymm hnonpos (hA.row_nonneg_of_diag_eq_zero hzero j)
      have hQ : COP Q := hA.submatrix e
      have hsp : SPN Q := ih (Fintype.card ρ) hcard ρ Q R' rfl hQ hR' hQpos
      exact spn_of_zero_row hA.isHermitian r hz hsp

variable {ι : Type u} [Fintype ι]

/-- A copositive matrix is SPN if every strictly positive off-diagonal entry
has both endpoints in a set of at most four indices. -/
theorem COP.spn_of_positive_endpoints {A : Matrix ι ι ℝ} (hA : COP A)
    (R : Finset ι) (hR : R.card ≤ 4)
    (h : ∀ i j, i ≠ j → 0 < A i j → i ∈ R ∧ j ∈ R) : SPN A :=
  spn_of_positive_endpoints_induction (Fintype.card ι) ι A R rfl hA hR h

/-- The union of the endpoints of at most two unordered pairs has at most four
vertices, so an arbitrary cover of the positive edges by two such pairs suffices. -/
theorem COP.spn_of_two_positive_pairs {A : Matrix ι ι ℝ} (hA : COP A)
    (E : Finset (Sym2 ι)) (hE : E.card ≤ 2)
    (h : ∀ i j, i ≠ j → 0 < A i j → s(i, j) ∈ E) : SPN A := by
  classical
  let R : Finset ι := E.biUnion Sym2.toFinset
  have hR : R.card ≤ 4 := by
    have hb := Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (fun e _ => by
      rw [Sym2.card_toFinset]
      split <;> omega)
    dsimp [R]
    omega
  refine hA.spn_of_positive_endpoints R hR (fun i j hij hp => ?_)
  have he := h i j hij hp
  exact ⟨Finset.mem_biUnion.mpr ⟨s(i, j), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left i j)⟩,
    Finset.mem_biUnion.mpr ⟨s(i, j), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right i j)⟩⟩

end PositiveEndpoints

section SparseGraph

variable {ι : Type u} [Fintype ι]

/-- Graph of strictly negative off-diagonal entries of a symmetric matrix. -/
private def negativeGraph (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ A i j < 0
  symm.symm i j h := ⟨h.1.symm, by
    rw [hA.isSymm.apply i j]
    exact h.2⟩
  loopless.irrefl i h := h.1 rfl

private theorem negativeGraph_le {A : Matrix ι ι ℝ} {G : SimpleGraph ι}
    (hA : A.IsHermitian) (hSupp : SupportedOn G A) : negativeGraph A hA ≤ G := by
  intro i j h
  change i ≠ j ∧ A i j < 0 at h
  by_contra hn
  exact h.2.ne (hSupp i j h.1 hn)

/-- If the endpoints of an edge already lie in one component of an acyclic
subgraph F of a tree T, then that edge must belong to F whenever it belongs to T. -/
private theorem tree_edge_of_forest_reachable {F T : SimpleGraph ι} (hFT : F ≤ T)
    (hTree : T.IsTree) {i j : ι} (hi : i ≠ j) (hreach : F.Reachable i j)
    (hT : T.Adj i j) : F.Adj i j := by
  have hle : F ⊔ SimpleGraph.edge i j ≤ T :=
    sup_le hFT ((SimpleGraph.edge_le_iff (G := T)).mpr (Or.inr hT))
  have hac : (F ⊔ SimpleGraph.edge i j).IsAcyclic :=
    SimpleGraph.IsAcyclic.anti hle hTree.isAcyclic
  have hor : i = j ∨ F.Adj i j :=
    ((SimpleGraph.isAcyclic_sup_fromEdgeSet_iff (G := F)).mp hac).2 hreach
  exact hor.resolve_left hi

/-- A connected finite support graph with at most one more edge than vertices
has the SPN property. This is cycle rank at most two.

Extend a spanning forest of the negative graph to a spanning tree of the
support graph. A positive edge internal to a negative component cannot be in
that tree, since its endpoints are already joined by the forest. The tree's
edge complement has at most two edges. Each negative component therefore
satisfies the two-positive-pair criterion, and their principal decompositions
combine using entrywise nonnegative cross-component entries. -/
theorem SPNGraph.of_connected_edge_bound (G : SimpleGraph ι) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Fintype.card ι + 1) : SPNGraph G := by
  classical
  intro A hSupp hA
  let N := negativeGraph A hA.isHermitian
  have hNG : N ≤ G := negativeGraph_le hA.isHermitian hSupp
  obtain ⟨F, hFN, hFacyc, hFreach⟩ := N.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hTG, hTree⟩ := hG.exists_isTree_le_of_le_of_isAcyclic
    (hFN.trans hNG) hFacyc
  let E : Finset (Sym2 ι) := G.edgeFinset \ T.edgeFinset
  have hTE : T.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hTG
  have hE : E.card ≤ 2 := by
    have hTreeCard : T.edgeFinset.card + 1 = Fintype.card ι := hTree.card_edgeFinset
    have hSize : G.edgeFinset.card ≤ Fintype.card ι + 1 := by
      simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using hcard
    have hDiff : E.card + T.edgeFinset.card = G.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hTE
    omega
  let R : Finset ι := E.biUnion Sym2.toFinset
  have hR : R.card ≤ 4 := by
    have hb := Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (fun e _ => by
      rw [Sym2.card_toFinset]
      split <;> omega)
    dsimp [R]
    omega
  letI : Fintype N.ConnectedComponent := Fintype.ofFinite _
  let f : ι → N.ConnectedComponent := N.connectedComponentMk
  have hcross (i j : ι) (hij : f i ≠ f j) : 0 ≤ A i j := by
    apply le_of_not_gt
    intro hneg
    apply hij
    have hne : i ≠ j := fun h => hij (congrArg f h)
    exact SimpleGraph.ConnectedComponent.sound (show N.Reachable i j from
      (show N.Adj i j from ⟨hne, hneg⟩).reachable)
  apply spn_of_partition hA.isHermitian f hcross
  intro c
  let ρ := {i : ι // f i = c}
  let e : ρ ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let B : Matrix ρ ρ ℝ := A.submatrix e e
  let R' : Finset ρ := R.subtype (fun i => f i = c)
  have hR' : R'.card ≤ 4 := by
    dsimp [R']
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans hR
  have hB : COP B := hA.submatrix e
  apply hB.spn_of_positive_endpoints R' hR'
  intro i j hij hpos
  change 0 < A (e i) (e j) at hpos
  have hne : e i ≠ e j := e.injective.ne hij
  have hGadj : G.Adj (e i) (e j) := by
    by_contra hn
    exact hpos.ne' (hSupp (e i) (e j) hne hn)
  have hNreach : N.Reachable (e i) (e j) :=
    SimpleGraph.ConnectedComponent.exact (i.property.trans j.property.symm)
  have hF : F.Reachable (e i) (e j) := by
    rw [hFreach]
    exact hNreach
  have hnT : ¬ T.Adj (e i) (e j) := by
    intro hadj
    have hFadj := tree_edge_of_forest_reachable hFT hTree hne hF hadj
    have hNadj := hFN hFadj
    change e i ≠ e j ∧ A (e i) (e j) < 0 at hNadj
    exact (not_lt_of_ge hpos.le) hNadj.2
  have he : s(e i, e j) ∈ E := by
    apply Finset.mem_sdiff.mpr
    constructor
    · exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeSet.mpr hGadj)
    · intro ht
      exact hnT (SimpleGraph.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp ht))
  have hiR : e i ∈ R := Finset.mem_biUnion.mpr
    ⟨s(e i, e j), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  have hjR : e j ∈ R := Finset.mem_biUnion.mpr
    ⟨s(e i, e j), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩
  exact ⟨Finset.mem_subtype.mpr hiR, Finset.mem_subtype.mpr hjR⟩

/-- Every finite simple graph all of whose connected components have cycle
rank at most two is SPN. For each connected component C this hypothesis is
|E(C)| ≤ |V(C)| + 1, since its cycle rank is |E(C)| − |V(C)| + 1. -/
theorem SPNGraph.of_component_cycle_rank_le_two (G : SimpleGraph ι)
    (hcard : ∀ c : G.ConnectedComponent,
      Nat.card c.toSimpleGraph.edgeSet ≤ Nat.card c + 1) : SPNGraph G := by
  classical
  intro A hSupp hA
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let f : ι → G.ConnectedComponent := G.connectedComponentMk
  have hcross (i j : ι) (hij : f i ≠ f j) : 0 ≤ A i j := by
    have hne : i ≠ j := fun h => hij (congrArg f h)
    have hn : ¬ G.Adj i j := fun hadj => hij (SimpleGraph.ConnectedComponent.sound hadj.reachable)
    rw [hSupp i j hne hn] <;> exact le_rfl
  apply spn_of_partition hA.isHermitian f hcross
  intro c
  let e : c ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let B : Matrix c c ℝ := A.submatrix e e
  have hB : COP B := hA.submatrix e
  have hBs : SupportedOn c.toSimpleGraph B := by
    intro i j hij hn
    exact hSupp (e i) (e j) (e.injective.ne hij) hn
  have hc : Nat.card c.toSimpleGraph.edgeSet ≤ Fintype.card c + 1 := by
    simpa only [Nat.card_eq_fintype_card] using hcard c
  exact (SPNGraph.of_connected_edge_bound c.toSimpleGraph
    (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c) hc) B hBs hB

end SparseGraph

end

end D5.S3.LinearAlgebra.Copositive
