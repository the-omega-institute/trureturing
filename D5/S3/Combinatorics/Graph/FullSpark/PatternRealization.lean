/- GID: D5/S3/Combinatorics/Graph/FullSpark/PatternRealization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/FullSpark/PatternRealization
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: none
   digest: Full-spark realization of the exact off-diagonal pattern over an infinite field. -/

module

public import D5.S3.Combinatorics.Graph.FullSpark.BlockCriterion
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Selected rows with a closed-neighborhood surplus have all maximal minors nonzero
for a single assignment of the permitted entries. -/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace D5.FullSpark

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (K : Type*) [Field K]

/-- Exact graph support off the diagonal, with no restriction on diagonal entries. -/
def HasGraphPattern (A : Matrix V V K) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

/-- All column subsets of cardinality equal to the rank are independent. -/
def IsFullSpark (A : Matrix V V K) : Prop :=
  ∀ C : Finset V, C.card = A.rank → LinearIndependent K (fun j : C => A.col j)

private theorem closedRow_size (v : V) : (closedRow G v).card = G.degree v + 1 := by
  rw [closedRow, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

private theorem of_closedRow_pattern {A : Matrix V V K}
    (hA : ∀ i j, A i j ≠ 0 ↔ j ∈ closedRow G i) : HasGraphPattern G K A := by
  intro i j hij
  simpa [closedRow, G.mem_neighborFinset, hij.symm] using hA i j

private theorem card_closedRows_inter {k : ℕ} {I C : Finset V}
    (hcard : C.card + k = Fintype.card V) (hI : AdmissibleRows G k I)
    (S : Finset I) :
    S.card ≤ (S.biUnion fun i : I => C ∩ closedRow G i).card := by
  classical
  by_cases hS : S.Nonempty
  · let J := S.image (Subtype.val : I → V)
    have hJC : (S.biUnion fun i : I => C ∩ closedRow G i) = closedRows G J ∩ C := by
      ext v
      simp only [closedRows, J, mem_biUnion, mem_image, mem_inter]
      constructor
      · rintro ⟨i, hi, hvC, hvN⟩
        exact ⟨⟨i, ⟨i, hi, rfl⟩, hvN⟩, hvC⟩
      · rintro ⟨⟨_, ⟨i, hi, rfl⟩, hvN⟩, hvC⟩
        exact ⟨i, hi, hvC, hvN⟩
    rw [hJC]
    have hsub : J ⊆ I := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact i.property
    have h := hI hsub (hS.image _)
    have hc : J.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hu := card_le_univ (closedRows G J ∪ C)
    have hi := card_union_add_card_inter (closedRows G J) C
    omega
  · simp [not_nonempty_iff_eq_empty.mp hS]

private noncomputable def symbolic (I : Finset V) : Matrix I V (MvPolynomial (I × V) K) :=
  Matrix.of fun i j => if j ∈ closedRow G i then MvPolynomial.X (i, j) else 0

private theorem minor_polynomial_ne_zero {k : ℕ} {I C : Finset V}
    (hcard : C.card + k = Fintype.card V) (hI : AdmissibleRows G k I)
    (e : I ≃ C) :
    ((symbolic G K I).submatrix id (fun j => (e j : V))).det ≠ 0 := by
  classical
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : I => C ∩ closedRow G i)).mp (card_closedRows_inter G hcard hI)
  let g : I → C := fun i => ⟨f i, (mem_inter.mp (hf i)).1⟩
  have hg : Function.Injective g := fun _ _ h => hfinj (congrArg Subtype.val h)
  let matchEquiv : I ≃ C := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, Fintype.card_congr e⟩)
  let perm : Equiv.Perm I := matchEquiv.trans e.symm
  let x : I × V → K := fun p => if f p.1 = p.2 then 1 else 0
  let minor := (symbolic G K I).submatrix id (fun j => (e j : V))
  have hmatrix : (MvPolynomial.eval x).mapMatrix minor =
      (1 : Matrix I I K).submatrix perm id := by
    ext i j
    change MvPolynomial.eval x
      (if (e j : V) ∈ closedRow G i then MvPolynomial.X (i, (e j : V)) else 0) =
        (1 : Matrix I I K) (perm i) j
    have hmatch : perm i = j ↔ f i = (e j : V) := by
      change e.symm (g i) = j ↔ f i = (e j : V)
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext_iff
    by_cases h : (e j : V) ∈ closedRow G i
    · simp [h, x, Matrix.one_apply, hmatch]
    · have hn : f i ≠ (e j : V) := fun he => h (he ▸ (mem_inter.mp (hf i)).2)
      simp [h, hmatch, hn]
  intro hz
  change minor.det = 0 at hz
  have h := congrArg (MvPolynomial.eval x) hz
  rw [RingHom.map_det, hmatrix, Matrix.det_permute, Matrix.det_one, map_zero] at h
  have hu : IsUnit (((Equiv.Perm.sign perm : ℤˣ) : ℤ) : K) :=
    (Equiv.Perm.sign perm).isUnit.map (Int.castRingHom K)
  exact hu.ne_zero (by simpa using h)

private theorem selected_rows_realize [Infinite K] {k : ℕ} {I : Finset V}
    (hcard : I.card + k = Fintype.card V) (hI : AdmissibleRows G k I) :
    ∃ B : Matrix I V K,
      (∀ i j, B i j ≠ 0 ↔ j ∈ closedRow G i) ∧
      ∀ C : Finset V, C.card = I.card →
        Function.Surjective (B.submatrix id (Subtype.val : C → V)).vecMul := by
  classical
  let ColSets := {C : Finset V // C.card = I.card}
  let e (C : ColSets) : I ≃ (C.val : Finset V) :=
    Fintype.equivOfCardEq (by simpa using C.property.symm)
  let minor (C : ColSets) := (symbolic G K I).submatrix id (fun j => (e C j : V))
  let permitted := (univ : Finset (I × V)).filter fun p => p.2 ∈ closedRow G p.1
  let P : MvPolynomial (I × V) K :=
    (∏ C : ColSets, (minor C).det) * ∏ p ∈ permitted, MvPolynomial.X p
  have hP : P ≠ 0 := by
    apply mul_ne_zero
    · exact prod_ne_zero_iff.mpr fun C _ =>
        minor_polynomial_ne_zero G K (by simpa [C.property] using hcard) hI (e C)
    · exact prod_ne_zero_iff.mpr fun p _ => MvPolynomial.X_ne_zero p
  have hx : ∃ x, MvPolynomial.eval x P ≠ 0 := by
    by_contra! hn
    exact hP (MvPolynomial.funext fun x => by simpa using hn x)
  obtain ⟨x, hx⟩ := hx
  have hprod :
      (∏ C : ColSets, MvPolynomial.eval x (minor C).det) *
        (∏ p ∈ permitted, x p) ≠ 0 := by
    simpa [P, map_mul, map_prod] using hx
  let B := (symbolic G K I).map (MvPolynomial.eval x)
  refine ⟨B, ?_, ?_⟩
  · intro i j
    by_cases h : j ∈ closedRow G i
    · have hn := prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod) (i, j)
        (mem_filter.mpr ⟨mem_univ _, h⟩)
      simpa [B, symbolic, h] using hn
    · simp [B, symbolic, h]
  · intro C hC
    let c : ColSets := ⟨C, hC⟩
    have hdet := prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod) c (mem_univ _)
    rw [RingHom.map_det] at hdet
    have hsurj := Matrix.vecMul_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    intro y
    obtain ⟨z, hz⟩ := hsurj (fun j => y (e c j))
    refine ⟨z, funext fun j => ?_⟩
    have hj := congrFun hz ((e c).symm j)
    simpa [B, minor, Matrix.vecMul, dotProduct] using hj

private theorem vecMul_surjective_iff_col_independent {ι ι' : Type*} [Fintype ι] [Finite ι']
    (M : Matrix ι ι' K) :
    Function.Surjective M.vecMul ↔ LinearIndependent K M.col := by
  classical
  let := Fintype.ofFinite ι'
  rw [Matrix.vecMul_surjective_iff_rank_eq_card, M.rank_eq_finrank_span_cols,
    linearIndependent_iff_card_eq_finrank_span, eq_comm, Set.finrank]

omit [DecidableEq V] in
private theorem extend_row [Infinite K] {I : Finset V} (B : Matrix I V K)
    (hsurj : ∀ C : Finset V, C.card = I.card →
      Function.Surjective (B.submatrix id (Subtype.val : C → V)).vecMul)
    (A : Finset V) (hA : Fintype.card V - I.card < A.card) :
    ∃ x : I → K, ∀ j, (x ᵥ* B) j ≠ 0 ↔ j ∈ A := by
  classical
  let coord (j : V) : Module.Dual K (I → K) := (LinearMap.proj j).comp B.vecMulLinear
  let Z := (univ : Finset V) \ A
  let W : Submodule K (I → K) := ⨅ j : Z, LinearMap.ker (coord j)
  have hZ : Z.card = Fintype.card V - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
  have hsize := card_le_univ I
  have hproper : ∀ j : A, ∃ x ∈ W, coord j x ≠ 0 := by
    intro j
    have hjZ : j.val ∉ Z := fun h => (mem_sdiff.mp h).2 j.property
    have hc : (insert j.val Z).card ≤ I.card := by
      have hsizeA := card_le_univ A
      rw [card_insert_of_notMem hjZ, hZ]
      omega
    obtain ⟨C, hZC, _, hC⟩ := exists_subsuperset_card_eq
      (subset_univ (insert j.val Z)) hc (by simpa using hsize)
    let y : C → K := fun a => if a.val = j.val then 1 else 0
    obtain ⟨x, hx⟩ := hsurj C hC y
    have hvalue (v : C) : coord v x = y v := congrFun hx v
    refine ⟨x, ?_, ?_⟩
    · simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
      intro z
      have hzj : z.val ≠ j.val := fun he => hjZ (he ▸ z.property)
      simpa [y, hzj] using hvalue ⟨z, hZC (mem_insert_of_mem z.property)⟩
    · have hj := hvalue ⟨j, hZC (mem_insert_self _ _)⟩
      simp [y, hj]
  obtain ⟨x, hxW, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W (fun j : A => coord j) hproper
  refine ⟨x, fun j => ⟨?_, fun hj => hx ⟨j, hj⟩⟩⟩
  intro h
  by_contra hj
  have hz : j ∈ Z := mem_sdiff.mpr ⟨mem_univ _, hj⟩
  simp only [W, Submodule.mem_iInf, LinearMap.mem_ker] at hxW
  exact h (hxW ⟨j, hz⟩)

private theorem construct_pattern [Infinite K] {k : ℕ}
    (hdegree : ∀ v, k ≤ G.degree v) {I : Finset V}
    (hcard : I.card + k = Fintype.card V) (hI : AdmissibleRows G k I) :
    ∃ A : Matrix V V K, HasGraphPattern G K A ∧ IsFullSpark K A ∧ A.rank = I.card := by
  classical
  obtain ⟨B, hpattern, hsurj⟩ := selected_rows_realize G K hcard hI
  have hall : ∀ v : V, ∃ x : I → K, ∀ j, (x ᵥ* B) j ≠ 0 ↔ j ∈ closedRow G v := by
    intro v
    apply extend_row K B hsurj
    have hd := hdegree v
    rw [closedRow_size]
    omega
  choose coeff hcoeff using hall
  let A : Matrix V V K := Matrix.of fun i j =>
    if hi : i ∈ I then B ⟨i, hi⟩ j else (coeff i ᵥ* B) j
  have hselected (i : I) (j : V) : A i j = B i j := by simp [A, i.property]
  have hB : A.submatrix (Subtype.val : I → V) id = B := by
    ext i j
    exact hselected i j
  have hrowSpan : Submodule.span K (Set.range A.row) = Submodule.span K (Set.range B.row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ I
      · exact Submodule.subset_span ⟨⟨i, hi⟩, by ext j; exact (hselected ⟨i, hi⟩ j).symm⟩
      · rw [← range_vecMulLinear]
        exact ⟨coeff i, by ext j; simp [A, Matrix.row, hi]⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i, by ext j; exact hselected i j⟩
  have hrank : A.rank = I.card := by
    rw [A.rank_eq_finrank_span_row, hrowSpan, ← B.rank_eq_finrank_span_row]
    apply le_antisymm (by simpa using B.rank_le_card_height)
    have hr := (Matrix.vecMul_surjective_iff_rank_eq_card.mp (hsurj I rfl))
    rw [Fintype.card_coe] at hr
    exact hr ▸ B.rank_submatrix_le id (Subtype.val : I → V)
  refine ⟨A, of_closedRow_pattern G K ?_, ?_, hrank⟩
  · intro i j
    by_cases hi : i ∈ I
    · simpa only [hselected ⟨i, hi⟩ j] using hpattern ⟨i, hi⟩ j
    · simpa [A, hi] using hcoeff i j
  · intro C hC
    have hcols := (vecMul_surjective_iff_col_independent K _).mp (hsurj C (hC.trans hrank))
    let restrictRows := LinearMap.funLeft K K (Subtype.val : I → V)
    apply LinearIndependent.of_comp restrictRows
    convert hcols using 1
    funext j i
    exact hselected i j

omit [DecidableEq V] in
private theorem project_rowSpace {A : Matrix V V K} (hA : IsFullSpark K A)
    (C : Finset V) (hC : C.card ≤ A.rank) :
    Function.Surjective ((LinearMap.funLeft K K (Subtype.val : C → V)).domRestrict
      (Submodule.span K (Set.range A.row))) := by
  classical
  obtain ⟨D, hCD, _, hD⟩ := exists_subsuperset_card_eq
    (subset_univ C) hC (by simpa using A.rank_le_card_width)
  have hs : Function.Surjective (A.submatrix id (Subtype.val : D → V)).vecMul :=
    (vecMul_surjective_iff_col_independent K _).mpr (hA D hD)
  intro y
  let z : D → K := fun j => if h : j.val ∈ C then y ⟨j, h⟩ else 0
  obtain ⟨x, hx⟩ := hs z
  have hxW : (x ᵥ* A) ∈ Submodule.span K (Set.range A.row) := by
    rw [← range_vecMulLinear]
    exact ⟨x, rfl⟩
  refine ⟨⟨x ᵥ* A, hxW⟩, funext fun j => ?_⟩
  simpa [z, j.property, Matrix.vecMul, dotProduct] using congrFun hx ⟨j, hCD j.property⟩

omit [DecidableEq V] in
private theorem neighborhood_lower_bound {A : Matrix V V K} (hA : IsFullSpark K A)
    {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → V → K) (hli : LinearIndependent K w)
    (hw : ∀ i, w i ∈ Submodule.span K (Set.range A.row))
    (N : Finset V) (hz : ∀ i j, j ∉ N → w i j = 0) :
    Fintype.card V - A.rank + Fintype.card ι ≤ N.card := by
  classical
  let D := (univ : Finset V) \ N
  obtain ⟨C, hCD, hC⟩ := exists_subset_card_eq
    (s := D) (n := min D.card A.rank) (min_le_left _ _)
  let W := Submodule.span K (Set.range A.row)
  let p := (LinearMap.funLeft K K (Subtype.val : C → V)).domRestrict W
  have hs : Function.Surjective p :=
    project_rowSpace K hA C (hC ▸ min_le_right _ _)
  have hdim := LinearMap.finrank_range_add_finrank_ker p
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Fintype.card_coe,
    ← A.rank_eq_finrank_span_row] at hdim
  let w' (i : ι) : LinearMap.ker p := ⟨⟨w i, hw i⟩, by
    apply LinearMap.mem_ker.mpr
    exact funext fun j => hz i j (mem_sdiff.mp (hCD j.property)).2⟩
  have hli' : LinearIndependent K w' :=
    LinearIndependent.of_comp (W.subtype.comp (LinearMap.ker p).subtype) hli
  have hJ := hli'.fintype_card_le_finrank
  have hpos := Fintype.card_pos (α := ι)
  have hD : D.card = Fintype.card V - N.card := by
    rw [card_sdiff_of_subset (subset_univ N), card_univ]
  have hr := A.rank_le_card_width
  omega

omit [DecidableEq V] in
private theorem degree_of_pattern {A : Matrix V V K} (hA : HasGraphPattern G K A)
    (hs : IsFullSpark K A) (hpos : 0 < A.rank) (v : V) :
    Fintype.card V - A.rank ≤ G.degree v := by
  classical
  obtain ⟨C, hsub, _, hC⟩ := exists_subsuperset_card_eq
    (subset_univ ({v} : Finset V)) (by simpa using Nat.succ_le_of_lt hpos) (by simpa using A.rank_le_card_width)
  have hcol : A.col v ≠ 0 := (hs C hC).ne_zero ⟨v, hsub (mem_singleton_self _)⟩
  have hrow : A.row v ≠ 0 := by
    intro hz
    apply hcol
    funext i
    have hvi : A v i = 0 := congrFun hz i
    by_cases hv : i = v
    · simpa [Matrix.col, hv] using hvi
    · by_contra h
      exact ((hA v i (Ne.symm hv)).mpr (G.adj_symm ((hA i v hv).mp h))) hvi
  have hout : ∀ j ∉ closedRow G v, A v j = 0 := by
    intro j hj
    have hjv : j ≠ v := fun h => hj (h ▸ mem_insert_self v (G.neighborFinset v))
    have hnj : ¬ G.Adj v j := fun h => hj (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h))
    by_contra h
    exact hnj ((hA v j (Ne.symm hjv)).mp h)
  have hbound := neighborhood_lower_bound K hs (fun _ : Unit => A.row v)
    (linearIndependent_unique_iff.mpr hrow)
    (fun _ => Submodule.subset_span ⟨v, rfl⟩) (closedRow G v) (fun _ => hout)
  rw [closedRow_size, Fintype.card_unit] at hbound
  omega

private theorem admissible_rows_of_pattern {A : Matrix V V K}
    (hA : HasGraphPattern G K A) (hs : IsFullSpark K A) :
    ∃ I : Finset V, I.card = A.rank ∧ AdmissibleRows G (Fintype.card V - A.rank) I := by
  classical
  let emptyInd := linearIndepOn_empty K A.row
  let subsetAll : (∅ : Set V) ⊆ Set.univ := Set.empty_subset _
  let s := emptyInd.extend subsetAll
  let sf : s.Finite := Set.toFinite s
  let I := sf.toFinset
  have hIs : (I : Set V) = s := sf.coe_toFinset
  have hli : LinearIndepOn K A.row (I : Set V) := by
    rw [hIs]
    exact emptyInd.linearIndepOn_extend subsetAll
  have hspan : Submodule.span K (A.row '' (I : Set V)) =
      Submodule.span K (Set.range A.row) := by
    rw [hIs, ← Set.image_univ]
    exact emptyInd.span_image_extend_eq_span_image subsetAll
  have hIc : I.card = A.rank := by
    let B := A.submatrix (Subtype.val : I → V) id
    have hB : LinearIndependent K B.row := hli
    have hr := hB.rank_matrix
    have hb : Set.range B.row = A.row '' (I : Set V) := by
      ext w
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
    rw [B.rank_eq_finrank_span_row, hb, hspan, ← A.rank_eq_finrank_span_row,
      Fintype.card_coe] at hr
    exact hr.symm
  refine ⟨I, hIc, ?_⟩
  intro J hJ hn
  let _ : Nonempty J := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  have hliJ : LinearIndependent K (fun i : J => A.row i) := hli.mono hJ
  have hbound := neighborhood_lower_bound K hs (fun i : J => A.row i) hliJ
    (fun i => Submodule.subset_span ⟨i, rfl⟩) (closedRows G J) ?_
  · simpa only [Fintype.card_coe] using hbound
  · intro i j hj
    have hout : j ∉ closedRow G i := fun h =>
      hj (mem_biUnion.mpr ⟨i, i.property, h⟩)
    have hne : i.val ≠ j := fun he => hout (he ▸ mem_insert_self i.val _)
    by_contra h
    exact hout (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((hA _ _ hne).mp h)))

/-- At a positive rank, exact graph-pattern feasibility is characterized by the
global degree bound and all disjoint block inequalities. -/
theorem exists_full_spark_iff [Infinite K] (r : ℕ) (hr : 0 < r)
    (hrV : r ≤ Fintype.card V) :
    (∃ A : Matrix V V K, HasGraphPattern G K A ∧ IsFullSpark K A ∧ A.rank = r) ↔
      (∀ v, Fintype.card V - r ≤ G.degree v) ∧ BlockInequalities G (Fintype.card V - r) := by
  constructor
  · rintro ⟨A, hA, hs, hAr⟩
    have hd : ∀ v, Fintype.card V - r ≤ G.degree v := by
      intro v
      rw [← hAr]
      exact degree_of_pattern G K hA hs (hAr.symm ▸ hr) v
    obtain ⟨I, hIc, hI⟩ := admissible_rows_of_pattern G K hA hs
    refine ⟨hd, (block_inequalities_iff_admissible_rows G _ hd).mpr ⟨I, ?_, ?_⟩⟩
    · omega
    · simpa only [hAr] using hI
  · rintro ⟨hd, hb⟩
    obtain ⟨I, hIc, hI⟩ := (block_inequalities_iff_admissible_rows G _ hd).mp hb
    obtain ⟨A, hA, hs, hAr⟩ := construct_pattern G K hd (by omega) hI
    exact ⟨A, hA, hs, by omega⟩

end D5.FullSpark
