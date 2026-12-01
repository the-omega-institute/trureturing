/- GID: D5/S3/LinearAlgebra/SpnReductions
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/SpnReductions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix reductions for the classification of finite simple SPN graphs. -/

module

public import D5.S3.LinearAlgebra.Copositive
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.FieldSimp

/-!
# Vertex splitting and contractions of SPN graphs

The edge-contraction conclusion addresses Hogben–Shaked-Monderer,
*SPN Graphs*, ELA 35 (2019), 376–386, DOI 10.13001/1081-3810.3747,
Conjecture 5.4 (p. 385). The construction uses regularization, a quadratic
penalty and nonnegative congruence.
-/

@[expose] public section


open Matrix Filter Set
open scoped BigOperators Topology

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

section Congruence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {A : Matrix ι ι ℝ}

private theorem quad_congr (A : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ⬝ᵥ ((Lᴴ * A * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (A *ᵥ (L *ᵥ x)) := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]

/-- Rectangular nonnegative congruence preserves copositivity. -/
theorem COP.cop_congr_nonneg (hA : COP A) (L : Matrix ι κ ℝ)
    (hL : ∀ i j, 0 ≤ L i j) : COP (Lᴴ * A * L) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul L hA.isHermitian, fun x hx => ?_⟩
  rw [quad_congr]
  apply hA.quad_nonneg
  intro i
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hL i j) (hx j)

/-- Rectangular nonnegative congruence preserves SPN. -/
theorem SPN.spn_congr_nonneg (hA : SPN A) (L : Matrix ι κ ℝ)
    (hL : ∀ i j, 0 ≤ L i j) : SPN (Lᴴ * A * L) := by
  obtain ⟨P, N, hP, hN, hN0, rfl⟩ := hA
  refine ⟨Lᴴ * P * L, Lᴴ * N * L, hP.conjTranspose_mul_mul_same L,
    Matrix.isHermitian_conjTranspose_mul_mul L hN, ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (Finset.sum_nonneg fun l _ => mul_nonneg (hL l i) (hN0 l k)) (hL k j)
  · rw [Matrix.mul_add, Matrix.add_mul]

end Congruence

section Border

variable {ι : Type*} [Fintype ι]

/-- A symmetric bordering with one distinguished coordinate `none`. -/
def borderMatrix (Q : Matrix ι ι ℝ) (b : ι → ℝ) (α : ℝ) :
    Matrix (Option ι) (Option ι) ℝ
  | none, none => α
  | none, some j => b j
  | some i, none => b i
  | some i, some j => Q i j

private theorem borderMatrix_isHermitian {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (b : ι → ℝ) (α : ℝ) : (borderMatrix Q b α).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  cases i <;> cases j <;> simp [borderMatrix, hQ.isSymm.apply]

private theorem eq_borderMatrix {A : Matrix (Option ι) (Option ι) ℝ}
    (hA : A.IsHermitian) :
    A = borderMatrix (A.submatrix some some) (fun i => A (some i) none) (A none none) := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact hA.isSymm.apply (some j) none
  | some i => cases j <;> rfl

private theorem borderMatrix_quad (Q : Matrix ι ι ℝ) (b : ι → ℝ) (α : ℝ)
    (x : Option ι → ℝ) :
    x ⬝ᵥ (borderMatrix Q b α *ᵥ x) =
      (x ∘ some) ⬝ᵥ (Q *ᵥ (x ∘ some)) +
        2 * x none * (b ⬝ᵥ (x ∘ some)) + α * x none ^ 2 := by
  let y : ι → ℝ := x ∘ some
  have hn : (borderMatrix Q b α *ᵥ x) none = α * x none + b ⬝ᵥ y := by
    simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, dotProduct,
      borderMatrix, y, Function.comp_apply]
  have hs (i : ι) : (borderMatrix Q b α *ᵥ x) (some i) = b i * x none + (Q *ᵥ y) i := by
    simp only [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, borderMatrix, y,
      Function.comp_apply]
  have hsum : (∑ i, x (some i) * (b i * x none)) = x none * (b ⬝ᵥ y) := by
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change x (some i) * (b i * x none) = x none * (b i * x (some i))
    ring
  have hrest : (∑ i, x (some i) * (borderMatrix Q b α *ᵥ x) (some i)) =
      x none * (b ⬝ᵥ y) + y ⬝ᵥ (Q *ᵥ y) := by
    simp_rw [hs, mul_add, Finset.sum_add_distrib]
    rw [hsum] <;> rfl
  change (∑ i, x i * (borderMatrix Q b α *ᵥ x) i) =
    y ⬝ᵥ (Q *ᵥ y) + 2 * x none * (b ⬝ᵥ y) + α * x none ^ 2
  rw [Fintype.sum_option, hn, hrest]
  ring

end Border

section Regularization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Add a positive scalar to the diagonal. -/
def regularize (A : Matrix ι ι ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  A + ε • (1 : Matrix ι ι ℝ)

@[simp] theorem regularize_apply_diag (A : Matrix ι ι ℝ) (ε : ℝ) (i : ι) :
    regularize A ε i i = A i i + ε := by
  simp [regularize, Matrix.one_apply]

@[simp] theorem regularize_apply_offdiag (A : Matrix ι ι ℝ) (ε : ℝ) {i j : ι} (h : i ≠ j) :
    regularize A ε i j = A i j := by
  simp [regularize, Matrix.one_apply, h]

private theorem regularize_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (ε : ℝ) : (regularize A ε).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change regularize A ε j i = regularize A ε i j
  by_cases h : i = j
  · subst j
    rfl
  · rw [regularize_apply_offdiag _ _ (Ne.symm h), regularize_apply_offdiag _ _ h]
    exact hA.isSymm.apply i j

private theorem regularize_quad (A : Matrix ι ι ℝ) (ε : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (regularize A ε *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + ε * ∑ i, x i ^ 2 := by
  rw [regularize, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, pow_two]

/-- Closedness permits removing arbitrary positive diagonal regularizations. -/
theorem spn_of_regularize {A : Matrix ι ι ℝ}
    (h : ∀ ε : ℝ, 0 < ε → SPN (regularize A ε)) : SPN A := by
  have hC : Continuous (regularize A) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun ε : ℝ => A i j + ε * (1 : Matrix ι ι ℝ) i j)
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hclosed : IsClosed ((regularize A) ⁻¹' {B : Matrix ι ι ℝ | SPN B}) :=
    isClosed_SPN.preimage hC
  have hsubset : Ioi (0 : ℝ) ⊆ (regularize A) ⁻¹' {B : Matrix ι ι ℝ | SPN B} :=
    fun ε hε => h ε hε
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hA : SPN (regularize A 0) := closure_minimal hsubset hclosed hzero
  simpa [regularize] using hA

end Regularization

section SplitMatrix

variable {ι : Type*} [Fintype ι]

/-- The quotient identifies the first two distinguished coordinates. -/
def splitCollapse : Option (Option ι) → Option ι
  | none => none
  | some i => i

/-- Duplicate the distinguished coordinate of a vector. -/
def splitDuplication [DecidableEq ι] : Matrix (Option (Option ι)) (Option ι) ℝ :=
  fun i j => if splitCollapse i = j then 1 else 0

/-- The rectangular matrix acts by duplicating the contracted coordinate. -/
theorem splitDuplication_mulVec [DecidableEq ι] (x : Option ι → ℝ) :
    splitDuplication *ᵥ x = x ∘ splitCollapse := by
  funext i
  simp [Matrix.mulVec_apply_eq_sum, splitDuplication, ite_mul, Function.comp_apply]

private theorem splitDuplication_nonneg [DecidableEq ι] (i : Option (Option ι))
    (j : Option ι) : 0 ≤ splitDuplication i j := by
  unfold splitDuplication
  split <;> norm_num

/-- The matrix before the two distinguished coordinates are identified.
The caller supplies a regularized matrix `A` and splits its incident weights as `b+c`. -/
def splitMatrix (A : Matrix (Option ι) (Option ι) ℝ) (b c : ι → ℝ) (t : ℝ) :
    Matrix (Option (Option ι)) (Option (Option ι)) ℝ :=
  borderMatrix (borderMatrix (A.submatrix some some) c t)
    (fun i => i.elim (-t) b) (A none none + t)

private theorem splitMatrix_isHermitian {A : Matrix (Option ι) (Option ι) ℝ}
    (hA : A.IsHermitian) (b c : ι → ℝ) (t : ℝ) : (splitMatrix A b c t).IsHermitian :=
  borderMatrix_isHermitian (borderMatrix_isHermitian (hA.submatrix some) c t) _ _

/-- The quadratic identity for freely signed incident weights. -/
theorem splitMatrix_quad {A : Matrix (Option ι) (Option ι) ℝ} (hA : A.IsHermitian)
    (b c : ι → ℝ) (hbc : ∀ i, b i + c i = A (some i) none) (t : ℝ)
    (x : Option (Option ι) → ℝ) :
    let y : ι → ℝ := fun i => x (some (some i))
    let w : Option ι → ℝ := fun i => i.elim (x none) y
    x ⬝ᵥ (splitMatrix A b c t *ᵥ x) = w ⬝ᵥ (A *ᵥ w) +
      t * (x (some none) - x none) ^ 2 +
      2 * (x (some none) - x none) * (c ⬝ᵥ y) := by
  let v : Option ι → ℝ := x ∘ some
  let y : ι → ℝ := v ∘ some
  let w : Option ι → ℝ := fun i => i.elim (x none) y
  let Q := A.submatrix some some
  have hcross : ((fun i : Option ι => i.elim (-t) b) ⬝ᵥ v) =
      -t * x (some none) + b ⬝ᵥ y := by
    simp only [dotProduct, Fintype.sum_option, Option.elim, v, y, Function.comp_apply]
  have hrow : (fun i => A (some i) none) = b + c := by
    funext i
    exact (hbc i).symm
  have hvec : w ∘ some = y := rfl
  have hwn : w none = x none := rfl
  have hAq : w ⬝ᵥ (A *ᵥ w) = y ⬝ᵥ (Q *ᵥ y) +
      2 * x none * (b ⬝ᵥ y + c ⬝ᵥ y) + A none none * x none ^ 2 := by
    have h := borderMatrix_quad Q (fun i => A (some i) none) (A none none) w
    rw [hrow, add_dotProduct, hvec, hwn] at h
    have hmat : borderMatrix Q (b + c) (A none none) = A := by
      rw [← hrow]
      exact (eq_borderMatrix hA).symm
    rw [hmat] at h
    exact h
  change x ⬝ᵥ (splitMatrix A b c t *ᵥ x) = w ⬝ᵥ (A *ᵥ w) +
    t * (x (some none) - x none) ^ 2 + 2 * (x (some none) - x none) * (c ⬝ᵥ y)
  have houter := borderMatrix_quad (borderMatrix Q c t)
    (fun i : Option ι => i.elim (-t) b) (A none none + t) x
  change x ⬝ᵥ (splitMatrix A b c t *ᵥ x) =
    v ⬝ᵥ (borderMatrix Q c t *ᵥ v) +
      2 * x none * ((fun i : Option ι => i.elim (-t) b) ⬝ᵥ v) +
      (A none none + t) * x none ^ 2 at houter
  have hinner := borderMatrix_quad Q c t v
  change v ⬝ᵥ (borderMatrix Q c t *ᵥ v) = y ⬝ᵥ (Q *ᵥ y) +
    2 * x (some none) * (c ⬝ᵥ y) + t * x (some none) ^ 2 at hinner
  rw [houter, hinner, hcross, hAq]
  ring

/-- For every positive diagonal regularization the penalty is chosen strictly
larger than the squared Euclidean norm of `c` divided by the regularization. -/
theorem cop_splitMatrix_regularize [DecidableEq ι]
    {A : Matrix (Option ι) (Option ι) ℝ} (hA : COP A)
    (b c : ι → ℝ) (hbc : ∀ i, b i + c i = A (some i) none)
    {ε t : ℝ} (hε : 0 < ε) (ht : (∑ i, c i ^ 2) / ε < t) :
    COP (splitMatrix (regularize A ε) b c t) := by
  have hc0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht0 : 0 < t := (div_nonneg hc0 hε.le).trans_lt ht
  have htbound : (∑ i, c i ^ 2) ≤ t * ε := ((div_lt_iff₀ hε).mp ht).le
  have hAε := regularize_isHermitian hA.isHermitian ε
  have hbcε (i : ι) : b i + c i = regularize A ε (some i) none := by
    rw [regularize_apply_offdiag _ _ (show (some i : Option ι) ≠ none by simp)]
    exact hbc i
  refine ⟨splitMatrix_isHermitian hAε b c t, fun x hx => ?_⟩
  let y : ι → ℝ := fun i => x (some (some i))
  let w : Option ι → ℝ := fun i => i.elim (x none) y
  have hw (i : Option ι) : 0 ≤ w i := by
    cases i with
    | none => exact hx none
    | some i => exact hx (some (some i))
  have hnorm : (∑ i : Option ι, w i ^ 2) = x none ^ 2 + ∑ i, y i ^ 2 := by
    rw [Fintype.sum_option] <;> rfl
  have hreg : ε * x none ^ 2 + ε * (∑ i, y i ^ 2) ≤
      w ⬝ᵥ (regularize A ε *ᵥ w) := by
    rw [regularize_quad, hnorm, mul_add]
    exact le_add_of_nonneg_left (hA.quad_nonneg hw)
  have hy0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (c ⬝ᵥ y) ^ 2 ≤ (∑ i, c i ^ 2) * (∑ i, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c y
  have hquot : (c ⬝ᵥ y) ^ 2 / t ≤ ε * (∑ i, y i ^ 2) := by
    apply (div_le_iff₀ ht0).2
    calc
      (c ⬝ᵥ y) ^ 2 ≤ (∑ i, c i ^ 2) * ∑ i, y i ^ 2 := hcs
      _ ≤ (t * ε) * ∑ i, y i ^ 2 := mul_le_mul_of_nonneg_right htbound hy0
      _ = (ε * ∑ i, y i ^ 2) * t := by ring
  let d := x (some none) - x none
  have hsquare : t * d ^ 2 + 2 * d * (c ⬝ᵥ y) =
      t * (d + (c ⬝ᵥ y) / t) ^ 2 - (c ⬝ᵥ y) ^ 2 / t := by
    field_simp [ht0.ne']
    <;> ring
  have hq := splitMatrix_quad hAε b c hbcε t x
  change x ⬝ᵥ (splitMatrix (regularize A ε) b c t *ᵥ x) =
    w ⬝ᵥ (regularize A ε *ᵥ w) + t * d ^ 2 + 2 * d * (c ⬝ᵥ y) at hq
  rw [hq, add_assoc, hsquare]
  have hsq := mul_nonneg ht0.le (sq_nonneg (d + (c ⬝ᵥ y) / t))
  have hdiag := mul_nonneg hε.le (sq_nonneg (x none))
  linarith only [hreg, hquot, hsq, hdiag]

/-- Compression by duplicating the distinguished coordinate recovers the matrix. -/
theorem splitMatrix_compress [DecidableEq ι]
    {A : Matrix (Option ι) (Option ι) ℝ} (hA : A.IsHermitian)
    (b c : ι → ℝ) (hbc : ∀ i, b i + c i = A (some i) none) (t : ℝ) :
    splitDuplicationᴴ * splitMatrix A b c t * splitDuplication = A := by
  let L : Matrix (Option (Option ι)) (Option ι) ℝ := splitDuplication
  let B := splitMatrix A b c t
  have hleft (i : Option ι) (j : Option (Option ι)) :
      (Lᴴ * B) i j = (if none = i then B none j else 0) + B (some i) j := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    change (if none = i then (1 : ℝ) else 0) * B none j +
      (∑ k : Option ι, (if k = i then (1 : ℝ) else 0) * B (some k) j) = _
    simp [ite_mul]
  have hright (i j : Option ι) : ((Lᴴ * B) * L) i j =
      (if none = j then (Lᴴ * B) i none else 0) + (Lᴴ * B) i (some j) := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    change (Lᴴ * B) i none * (if none = j then (1 : ℝ) else 0) +
      (∑ k : Option ι, (Lᴴ * B) i (some k) * (if k = j then (1 : ℝ) else 0)) = _
    simp [mul_ite]
  change Lᴴ * B * L = A
  ext i j
  rw [hright]
  simp only [hleft]
  cases i with
  | none =>
    cases j with
    | none =>
      simp [B, splitMatrix, borderMatrix]
      <;> ring
    | some j =>
      simpa [B, splitMatrix, borderMatrix, add_comm] using
        (hbc j).trans (hA.isSymm.apply none (some j))
  | some i =>
    cases j with
    | none => simpa [B, splitMatrix, borderMatrix, add_comm] using hbc i
    | some j => simp [B, splitMatrix, borderMatrix, Matrix.submatrix_apply]

/-- The split lift transports SPN back to the unsplit matrix at every positive
regularization, after which closedness removes the regularization. -/
theorem spn_of_split_regularize [DecidableEq ι]
    {A : Matrix (Option ι) (Option ι) ℝ} (hA : COP A)
    (b c : ι → ℝ) (hbc : ∀ i, b i + c i = A (some i) none)
    (h : ∀ ε : ℝ, 0 < ε → SPN
      (splitMatrix (regularize A ε) b c (1 + (∑ i, c i ^ 2) / ε))) : SPN A := by
  apply spn_of_regularize
  intro ε hε
  have hbcε (i : ι) : b i + c i = regularize A ε (some i) none := by
    rw [regularize_apply_offdiag _ _ (show (some i : Option ι) ≠ none by simp)]
    exact hbc i
  have hspn := (h ε hε).spn_congr_nonneg splitDuplication splitDuplication_nonneg
  rw [splitMatrix_compress (regularize_isHermitian hA.isHermitian ε) b c hbcε] at hspn
  exact hspn

end SplitMatrix

section Graph

variable {V W ι : Type*} [Fintype V] [Fintype W] [Fintype ι]

/-- Only off-diagonal nonedges are constrained. Edges may carry zero weights. -/
def SupportedOn (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → A i j = 0

/-- Every symmetric real copositive matrix supported on this finite graph is SPN.
The two summands in SPN are unrestricted by the graph support. -/
def SPNGraph (G : SimpleGraph V) : Prop :=
  ∀ A : Matrix V V ℝ, SupportedOn G A → COP A → SPN A

/-- Deleting edges on a fixed vertex type preserves the SPN graph property. -/
theorem SPNGraph.mono {G H : SimpleGraph V} (hG : SPNGraph G) (hHG : H ≤ G) :
    SPNGraph H := by
  intro A hAs hA
  apply hG A _ hA
  intro i j hij hn
  exact hAs i j hij (fun h => hn (hHG h))

/-- Reindexing a graph along a vertex equivalence preserves the SPN property. -/
theorem SPNGraph.comap_equiv {G : SimpleGraph V} (hG : SPNGraph G) (e : W ≃ V) :
    SPNGraph (G.comap e) := by
  intro A hAs hA
  let B := A.submatrix e.symm e.symm
  have hB : COP B := hA.submatrix e.symm.toEmbedding
  have hBs : SupportedOn G B := by
    intro i j hij hn
    change A (e.symm i) (e.symm j) = 0
    apply hAs (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    intro hadj
    apply hn
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using hadj
  have hsp := (hG B hBs hB).submatrix e
  have heq : B.submatrix e e = A := by
    ext i j
    simp only [B, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact heq ▸ hsp

/-- The adjacency of the merged vertex is the union of the two old incidences. -/
private theorem collapse_adj_none_some (G : SimpleGraph (Option (Option ι))) (i : ι) :
    (G.map splitCollapse).Adj none (some i) ↔
      G.Adj none (some (some i)) ∨ G.Adj (some none) (some (some i)) := by
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨_, u, v, huv, hu, hv⟩
    cases v with
    | none => simp [splitCollapse] at hv
    | some v =>
      have hv' : v = some i := by simpa [splitCollapse] using hv
      subst v
      cases u with
      | none => exact Or.inl huv
      | some u =>
        have hu' : u = none := by simpa [splitCollapse] using hu
        subst u
        exact Or.inr huv
  · rintro (h | h)
    · exact ⟨by simp, none, some (some i), h, rfl, rfl⟩
    · exact ⟨by simp, some none, some (some i), h, rfl, rfl⟩

/-- Two residual vertices retain exactly their old adjacency. -/
private theorem collapse_adj_some_some (G : SimpleGraph (Option (Option ι))) (i j : ι) :
    (G.map splitCollapse).Adj (some i) (some j) ↔
      G.Adj (some (some i)) (some (some j)) := by
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨_, u, v, huv, hu, hv⟩
    cases u with
    | none => simp [splitCollapse] at hu
    | some u =>
      have hu' : u = some i := by simpa [splitCollapse] using hu
      subst u
      cases v with
      | none => simp [splitCollapse] at hv
      | some v =>
        have hv' : v = some j := by simpa [splitCollapse] using hv
        subst v
        exact huv
  · intro h
    refine ⟨?_, some (some i), some (some j), h, rfl, rfl⟩
    intro he
    apply h.ne
    exact congrArg some he

private theorem SupportedOn.regularize_supported {G : SimpleGraph V} {A : Matrix V V ℝ}
    [DecidableEq V] (hAs : SupportedOn G A) (ε : ℝ) : SupportedOn G (regularize A ε) := by
  intro i j hij hn
  rw [regularize_apply_offdiag _ _ hij]
  exact hAs i j hij hn

/-- The graph support of the split lift is certified by the two incident rows,
the edge joining the split vertices, and the unchanged residual support. -/
private theorem supportedOn_splitMatrix {G : SimpleGraph (Option (Option ι))}
    (hEdge : G.Adj none (some none)) {A : Matrix (Option ι) (Option ι) ℝ}
    (hAs : SupportedOn (G.map splitCollapse) A) (b c : ι → ℝ)
    (hb : ∀ i, ¬ G.Adj none (some (some i)) → b i = 0)
    (hc : ∀ i, ¬ G.Adj (some none) (some (some i)) → c i = 0) (t : ℝ) :
    SupportedOn G (splitMatrix A b c t) := by
  intro i j hij hn
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      cases j with
      | none => exact (hn hEdge).elim
      | some j => exact hb j hn
  | some i =>
    cases i with
    | none =>
      cases j with
      | none => exact (hn hEdge.symm).elim
      | some j =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hc j hn
    | some i =>
      cases j with
      | none => exact hb i (fun h => hn h.symm)
      | some j =>
        cases j with
        | none => exact hc i (fun h => hn h.symm)
        | some j =>
          change A (some i) (some j) = 0
          apply hAs (some i) (some j) (fun h => hij (congrArg some h))
          intro h
          exact hn ((collapse_adj_some_some G i j).mp h)

/-- Contracting the edge `none -- some none` in a simple graph preserves SPN.
The native graph map deletes loops and merges multiple realizations of an adjacency. -/
theorem SPNGraph.map_splitCollapse {G : SimpleGraph (Option (Option ι))}
    (hG : SPNGraph G) (hEdge : G.Adj none (some none)) :
    SPNGraph (G.map splitCollapse) := by
  classical
  intro A hAs hA
  let b : ι → ℝ := fun i => if G.Adj none (some (some i)) then A (some i) none else 0
  let c : ι → ℝ := fun i => A (some i) none - b i
  have hbc (i : ι) : b i + c i = A (some i) none := by
    dsimp [c]
    ring
  have hb (i : ι) (hn : ¬ G.Adj none (some (some i))) : b i = 0 := by simp [b, hn]
  have hc (i : ι) (hn : ¬ G.Adj (some none) (some (some i))) : c i = 0 := by
    by_cases h : G.Adj none (some (some i))
    · simp [c, b, h]
    · have hno : ¬ (G.map splitCollapse).Adj (some i) none := by
        intro ha
        rcases (collapse_adj_none_some G i).mp ha.symm with ha | ha
        · exact h ha
        · exact hn ha
      have ha := hAs (some i) none (by simp) hno
      simp [c, b, h, ha]
  apply spn_of_split_regularize hA b c hbc
  intro ε hε
  let t : ℝ := 1 + (∑ i, c i ^ 2) / ε
  have ht : (∑ i, c i ^ 2) / ε < t := by dsimp [t]; linarith
  have hB := cop_splitMatrix_regularize hA b c hbc hε ht
  exact hG _ (supportedOn_splitMatrix hEdge (hAs.regularize_supported ε) b c hb hc t) hB

/-- Label the two endpoints first, followed by all other vertices. -/
def edgeSplitEquiv [DecidableEq V] (u v : V) (h : u ≠ v) :
    Option (Option {i : V // i ≠ u ∧ i ≠ v}) ≃ V where
  toFun
    | none => u
    | some none => v
    | some (some i) => i.val
  invFun i := if hu : i = u then none else
    if hv : i = v then some none else some (some ⟨i, hu, hv⟩)
  left_inv x := by
    cases x with
    | none => simp
    | some x =>
      cases x with
      | none => simp [h.symm]
      | some i => simp [i.property.1, i.property.2]
  right_inv i := by
    by_cases hu : i = u
    · simp [hu]
    · by_cases hv : i = v
      · subst i
        simp [h.symm]
      · simp [hu, hv]

/-- The quotient map of a single-edge contraction, with exactly the two endpoints
identified and the other vertices kept as distinct residual coordinates. -/
def edgeCollapse [DecidableEq V] (u v : V) (h : u ≠ v) :
    V → Option {i : V // i ≠ u ∧ i ≠ v} :=
  splitCollapse ∘ (edgeSplitEquiv u v h).symm

/-- Ordinary single-edge contraction for an arbitrary finite vertex type.
The contracted simple graph uses Mathlib's native `SimpleGraph.map`. -/
theorem SPNGraph.edge_contraction [DecidableEq V] {G : SimpleGraph V}
    (hG : SPNGraph G) {u v : V} (hEdge : G.Adj u v) :
    SPNGraph (G.map (edgeCollapse u v hEdge.ne)) := by
  let e := edgeSplitEquiv u v hEdge.ne
  have hG' := hG.comap_equiv e
  have hEdge' : (G.comap e).Adj none (some none) := hEdge
  have hsp := hG'.map_splitCollapse hEdge'
  have hmap : (G.comap e).map splitCollapse = G.map (edgeCollapse u v hEdge.ne) := by
    ext i j
    change ((G.comap e).map splitCollapse).Adj i j ↔
      (G.map (splitCollapse ∘ e.symm)).Adj i j
    simp only [SimpleGraph.map_adj', SimpleGraph.comap_adj, Function.comp_apply]
    constructor
    · rintro ⟨hne, a, b, hab, ha, hb⟩
      exact ⟨hne, e a, e b, hab, by simpa only [Equiv.symm_apply_apply] using ha,
        by simpa only [Equiv.symm_apply_apply] using hb⟩
    · rintro ⟨hne, a, b, hab, ha, hb⟩
      exact ⟨hne, e.symm a, e.symm b,
        by simpa only [Equiv.apply_symm_apply] using hab, ha, hb⟩
  rw [← hmap]
  exact hsp

end Graph

section NegativeRow

variable {ι : Type*} [Fintype ι]

/-- The scalar-pivot Schur complement. -/
def scalarSchur (Q : Matrix ι ι ℝ) (e : ι → ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  fun i j => Q i j - e i * e j / α

private theorem scalarSchur_isHermitian {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (e : ι → ℝ) (α : ℝ) : (scalarSchur Q e α).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change Q j i - e j * e i / α = Q i j - e i * e j / α
  rw [hQ.isSymm.apply i j, mul_comm (e j) (e i)]

private theorem scalarSchur_quad (Q : Matrix ι ι ℝ) (e : ι → ℝ) (α : ℝ) (y : ι → ℝ) :
    y ⬝ᵥ (scalarSchur Q e α *ᵥ y) = y ⬝ᵥ (Q *ᵥ y) - (e ⬝ᵥ y) ^ 2 / α := by
  have hrow (i : ι) : (scalarSchur Q e α *ᵥ y) i = (Q *ᵥ y) i - (e i / α) * (e ⬝ᵥ y) := by
    simp only [Matrix.mulVec_apply_eq_sum, scalarSchur, sub_mul, Finset.sum_sub_distrib,
      dotProduct, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [dotProduct, hrow, mul_sub, Finset.sum_sub_distrib]
  congr 1
  change (∑ i, y i * ((e i / α) * (e ⬝ᵥ y))) = (e ⬝ᵥ y) ^ 2 / α
  calc
    _ = ∑ i, (e i * y i) * ((e ⬝ᵥ y) / α) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (e ⬝ᵥ y) * ((e ⬝ᵥ y) / α) := (Finset.sum_mul ..).symm
    _ = (e ⬝ᵥ y) ^ 2 / α := by ring

/-- A positive pivot whose incident row is nonpositive can be eliminated from a
copositive matrix by choosing the nonnegative minimizing pivot coordinate. -/
theorem COP.scalarSchur_cop {Q : Matrix ι ι ℝ} {e : ι → ℝ} {α : ℝ}
    (hA : COP (borderMatrix Q e α)) (hα : 0 < α) (he : ∀ i, e i ≤ 0) :
    COP (scalarSchur Q e α) := by
  have hQ : Q.IsHermitian := hA.isHermitian.submatrix some
  refine ⟨scalarSchur_isHermitian hQ e α, fun y hy => ?_⟩
  let t : ℝ := -(e ⬝ᵥ y) / α
  have hdot : e ⬝ᵥ y ≤ 0 := Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (he i) (hy i)
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hdot) hα.le
  let x : Option ι → ℝ := fun i => i.elim t y
  have hx (i : Option ι) : 0 ≤ x i := by
    cases i with
    | none => exact ht
    | some i => exact hy i
  have h := hA.quad_nonneg hx
  rw [borderMatrix_quad] at h
  change 0 ≤ y ⬝ᵥ (Q *ᵥ y) + 2 * t * (e ⬝ᵥ y) + α * t ^ 2 at h
  rw [scalarSchur_quad]
  have heq : y ⬝ᵥ (Q *ᵥ y) + 2 * t * (e ⬝ᵥ y) + α * t ^ 2 =
      y ⬝ᵥ (Q *ᵥ y) - (e ⬝ᵥ y) ^ 2 / α := by
    dsimp [t]
    field_simp [hα.ne']
    <;> ring
  exact heq ▸ h

/-- Adding back the rank-one positive semidefinite pivot term restores SPN.
This direction needs only a positive pivot, with arbitrary signs in its row. -/
theorem spn_borderMatrix_of_scalarSchur {Q : Matrix ι ι ℝ} {e : ι → ℝ} {α : ℝ}
    (hα : 0 < α) (hS : SPN (scalarSchur Q e α)) : SPN (borderMatrix Q e α) := by
  classical
  let v : Option ι → ℝ := fun i => i.elim α e
  let P : Matrix (Option ι) (Option ι) ℝ := α⁻¹ • Matrix.vecMulVec v v
  have hP : P.PosSemidef := by
    have hv : (Matrix.vecMulVec v v).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    exact hv.smul (inv_nonneg.mpr hα.le)
  let L : Matrix ι (Option ι) ℝ := fun i j => j.elim 0 (fun k => if i = k then 1 else 0)
  have hL (i : ι) (j : Option ι) : 0 ≤ L i j := by
    cases j with
    | none => exact le_rfl
    | some j => by_cases h : i = j <;> simp [L, h]
  have hSL := hS.spn_congr_nonneg L hL
  let S := scalarSchur Q e α
  have hleft0 (j : ι) : (Lᴴ * S) none j = 0 := by
    rw [Matrix.mul_apply]
    change (∑ k : ι, 0 * S k j) = 0
    simp
  have hleft (i j : ι) : (Lᴴ * S) (some i) j = S i j := by
    rw [Matrix.mul_apply]
    change (∑ k : ι, (if k = i then (1 : ℝ) else 0) * S k j) = S i j
    simp [ite_mul]
  have hright0 (i : Option ι) : (Lᴴ * S * L) i none = 0 := by
    rw [Matrix.mul_apply]
    change (∑ k : ι, (Lᴴ * S) i k * 0) = 0
    simp
  have hright (i : Option ι) (j : ι) : (Lᴴ * S * L) i (some j) = (Lᴴ * S) i j := by
    rw [Matrix.mul_apply]
    simp [L, mul_ite]
  have hEq : borderMatrix Q e α = P + Lᴴ * S * L := by
    ext i j
    change borderMatrix Q e α i j = P i j + (Lᴴ * S * L) i j
    cases i with
    | none =>
      cases j with
      | none =>
        rw [hright0]
        change α = α⁻¹ * (α * α) + 0
        field_simp [hα.ne'] <;> ring
      | some j =>
        rw [hright, hleft0]
        change e j = α⁻¹ * (α * e j) + 0
        field_simp [hα.ne'] <;> ring
    | some i =>
      cases j with
      | none =>
        rw [hright0]
        change e i = α⁻¹ * (e i * α) + 0
        field_simp [hα.ne'] <;> ring
      | some j =>
        rw [hright, hleft]
        change Q i j = α⁻¹ * (e i * e j) + (Q i j - e i * e j / α)
        rw [div_eq_mul_inv]
        ring
  rw [hEq]
  exact (spn_of_posSemidef hP).add hSL

end NegativeRow

end

end D5.S3.LinearAlgebra.Copositive
