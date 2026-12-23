/- GID: D5/S3/QuadraticForms/QiCuiXuLongCycles
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/QiCuiXuLongCycles
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Arbitrarily long dependency cycles with minimum real bilinear SOS length. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Long dependency cycles with minimum bilinear SOS length

Qi, Cui and Xu, *A Weak Condition for Limited Augmented Zarankiewicz Numbers*,
Section 9, Open Problem 2 (doi:10.3390/math14173052).
The graph definitions use the journal's Definitions 1–4 and zero-based indices.
The cyclic examples specialize in the first column to the sum of all row
coordinate squares. The limited condition is treated separately in two columns.
-/
namespace D5.S3.QuadraticForms.QiCuiXuLongCycles

open scoped BigOperators
noncomputable section

abbrev Cell (m n : ℕ) := Fin m × Fin n
abbrev TwoEdge (m n : ℕ) := Cell m n × Cell m n

structure Configuration (m n : ℕ) where
  one : Finset (Cell m n)
  two : Finset (TwoEdge m n)

def halves {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) := {e.1, e.2}
def opposite {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) :=
  {(e.1.1, e.2.2), (e.2.1, e.1.2)}
def nondegenerate {m n : ℕ} (e : TwoEdge m n) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
def occupied {m n : ℕ} (G : Configuration m n) (c : Cell m n) : Prop :=
  c ∈ G.one ∨ ∃ e ∈ G.two, c ∈ halves e

def simplicity {m n : ℕ} (G : Configuration m n) : Prop :=
  (∀ e ∈ G.two, e.1 ≠ e.2 ∧ Disjoint (halves e) G.one) ∧
    ∀ e ∈ G.two, ∀ f ∈ G.two, e ≠ f → Disjoint (halves e) (halves f)

/-- W1 is not triggered: no two distinct rows and columns form a one-edge C4. -/
def W1 {m n : ℕ} (G : Configuration m n) : Prop :=
  ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
    ¬ ((i,j) ∈ G.one ∧ (i,l) ∈ G.one ∧ (k,j) ∈ G.one ∧ (k,l) ∈ G.one)

def complementary {m n : ℕ} (e f : TwoEdge m n) : Prop :=
  nondegenerate e ∧ nondegenerate f ∧ halves f = opposite e

def dependency {m n : ℕ} (G : Configuration m n) (e f : TwoEdge m n) : Prop :=
  e ∈ G.two ∧ f ∈ G.two ∧ nondegenerate e ∧ nondegenerate f ∧ e ≠ f ∧
    (∀ c ∈ opposite e, occupied G c) ∧ ∃ c ∈ halves f, c ∈ opposite e

/-- Successor around a k-cycle. Fin's modular arithmetic includes wraparound. -/
def next {k : ℕ} (i : Fin k) : Fin k :=
  finRotate k i

def hasDependencyCycle {m n : ℕ} (G : Configuration m n) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ e : Fin k → TwoEdge m n, Function.Injective e ∧
    ∀ i : Fin k, dependency G (e i) (e (next i))

/-- The journal's contracted vertex blocks, as sets of selected nondegenerate edges. -/
def contractionBlock {m n : ℕ} (G : Configuration m n)
    (B : Finset (TwoEdge m n)) : Prop :=
  (∃ e ∈ G.two, nondegenerate e ∧
    (∀ f ∈ G.two, ¬ complementary e f) ∧ B = {e}) ∨
  (∃ e ∈ G.two, ∃ f ∈ G.two, complementary e f ∧ B = {e,f})

/-- Internal arcs of a contracted pair disappear; they do not become loops. -/
def contractedDependency {m n : ℕ} (G : Configuration m n)
    (B C : Finset (TwoEdge m n)) : Prop :=
  contractionBlock G B ∧ contractionBlock G C ∧ B ≠ C ∧
    ∃ e ∈ B, ∃ f ∈ C, dependency G e f

def W2 {m n : ℕ} (G : Configuration m n) : Prop :=
  ¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ B : Fin k → Finset (TwoEdge m n),
    Function.Injective B ∧ ∀ i : Fin k, contractedDependency G (B i) (B (next i))

/-- W2' is not triggered. -/
def W2prime {m n : ℕ} (G : Configuration m n) : Prop :=
  ∀ e ∈ G.two, nondegenerate e → ¬ ∀ c ∈ opposite e, c ∈ G.one

/-- Row and column vertices live in separate sorts. -/
def vertexDisjoint {m n : ℕ} (A B : Finset (Cell m n)) : Prop :=
  Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧
    Disjoint (A.image Prod.snd) (B.image Prod.snd)

/-- Journal Definition 4: O(e,f) = S(e) × T(f) ∪ S(f) × T(e). -/
def oppositeBetween {m n : ℕ} (A B : Finset (Cell m n)) : Finset (Cell m n) :=
  (A.image Prod.fst).product (B.image Prod.snd) ∪
    (B.image Prod.fst).product (A.image Prod.snd)

/-- Both sorts of pairs in W3, with the journal's corrected prohibition. -/
def W3 {m n : ℕ} (G : Configuration m n) : Prop :=
  (∀ c ∈ G.one, ∀ e ∈ G.two, vertexDisjoint {c} (halves e) →
    ∃ q ∈ oppositeBetween {c} (halves e), ¬ occupied G q) ∧
  (∀ e ∈ G.two, ∀ f ∈ G.two, e ≠ f → vertexDisjoint (halves e) (halves f) →
    ∃ q ∈ oppositeBetween (halves e) (halves f), ¬ occupied G q)

def displayedLength {m n : ℕ} (G : Configuration m n) : ℕ := G.one.card + G.two.card

def form {m n : ℕ} (G : Configuration m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ c ∈ G.one, (x c.1 * y c.2)^2) +
    ∑ e ∈ G.two, (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2

/-- All real bilinear squares, using Mathlib's existing curried linear maps. -/
def hasSOS {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ f : Fin r → ((Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ),
    ∀ (x : Fin m → ℝ) (y : Fin n → ℝ), P x y = ∑ a : Fin r, (f a x y)^2

/-- Existence at the displayed length and minimality, with no partial infimum. -/
def irreducible {m n : ℕ} (G : Configuration m n) : Prop :=
  hasSOS (form G) (displayedLength G) ∧
    ∀ r : ℕ, hasSOS (form G) r → displayedLength G ≤ r

/-- For each length at least three, there is an irreducible witness preserving S, W1,
W2′ and W3, with no complementary pair to contract. -/
def claim : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ (m n : ℕ) (G : Configuration m n),
      2 ≤ n ∧ n ≤ m ∧ G.one.Nonempty ∧ simplicity G ∧ W1 G ∧ W2prime G ∧ W3 G ∧
      (∀ e ∈ G.two, ∀ f ∈ G.two, ¬ complementary e f) ∧
      hasDependencyCycle G k ∧ irreducible G

private theorem next_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : next i ≠ i := by
  apply Equiv.Perm.mem_support.mp
  rw [support_finRotate_of_le hk]
  exact Finset.mem_univ i

private theorem next_next_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    next (next i) ≠ i := by
  intro h
  have hk₂ : 2 ≤ k := by omega
  have hc := isCycle_finRotate_of_le hk₂
  have hpow : finRotate k ^ 2 = 1 :=
    (hc.pow_eq_one_iff' (next_ne hk₂ i)).2 (by simpa [pow_two, Equiv.Perm.mul_apply, next] using h)
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [hc.orderOf, support_finRotate_of_le hk₂, Finset.card_univ, Fintype.card_fin] at hdvd
  exact (by omega : ¬ k ≤ 2) (Nat.le_of_dvd (by decide) hdvd)

private def edge {k : ℕ} (i : Fin k) : TwoEdge (k + 1) 2 :=
  ((i.castSucc, 0), ((next i).castSucc, 1))

private theorem edge_injective {k : ℕ} : Function.Injective (@edge k) := by
  intro i j h
  exact Fin.castSucc_injective _ (congrArg (fun e : TwoEdge (k+1) 2 => e.1.1) h)

/-- One last-row one-edge and the cyclic two-edges between the first k rows. -/
def cyclic (k : ℕ) : Configuration (k + 1) 2 where
  one := {(Fin.last k, 0)}
  two := Finset.univ.image edge

private theorem mem_two {k : ℕ} {e : TwoEdge (k + 1) 2} :
    e ∈ (cyclic k).two ↔ ∃ i : Fin k, edge i = e := by
  simp [cyclic]

private theorem edge_mem_two {k : ℕ} (i : Fin k) :
    edge i ∈ (cyclic k).two :=
  mem_two.mpr ⟨i, rfl⟩

private theorem edge_nondegenerate {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    nondegenerate (edge i) := by
  refine ⟨?_, (by decide : (0 : Fin 2) ≠ 1)⟩
  exact fun h => next_ne (by omega : 2 ≤ k) i (Fin.castSucc_injective _ h.symm)

private theorem cyclic_simplicity {k : ℕ} (hk : 3 ≤ k) : simplicity (cyclic k) := by
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := mem_two.mp he
    refine ⟨fun h => (edge_nondegenerate hk i).2 (congrArg Prod.snd h), ?_⟩
    have hlast : Fin.last k ≠ i.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [cyclic, halves, edge, hlast]
  · intro e he f hf hne
    obtain ⟨i, rfl⟩ := mem_two.mp he
    obtain ⟨j, rfl⟩ := mem_two.mp hf
    have hij : i ≠ j := fun eq => hne (congrArg edge eq)
    have hn : next i ≠ next j := fun eq => hij ((finRotate _).injective eq)
    simp [halves, edge, Ne.symm hij, Ne.symm hn]

private theorem cyclic_W1 (k : ℕ) : W1 (cyclic k) := by
  intro i j a b hij hab h
  have ha : a = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h.1)
  have hb : b = 0 := congrArg Prod.snd (Finset.mem_singleton.mp h.2.1)
  exact hab (ha.trans hb.symm)

private theorem cyclic_W2prime (k : ℕ) : W2prime (cyclic k) := by
  intro e he _ h
  obtain ⟨i, rfl⟩ := mem_two.mp he
  have hmem := h (i.castSucc, 1) (by simp [opposite, edge])
  have hcol : (1 : Fin 2) = 0 := congrArg Prod.snd (Finset.mem_singleton.mp hmem)
  exact (by decide : (1 : Fin 2) ≠ 0) hcol

private theorem firstColumn_mem {k : ℕ} (i : Fin k) :
    (0 : Fin 2) ∈ (halves (edge i)).image Prod.snd := by
  exact Finset.mem_image.mpr ⟨(i.castSucc, 0), by simp [halves, edge], rfl⟩

private theorem cyclic_W3 (k : ℕ) : W3 (cyclic k) := by
  constructor
  · intro c hc e he hd
    obtain ⟨i, rfl⟩ := mem_two.mp he
    have hc' : c = (Fin.last k, 0) := Finset.mem_singleton.mp hc
    subst c
    exact (Finset.disjoint_left.mp hd.2 (by simp) (firstColumn_mem i)).elim
  · intro e he f hf _ hd
    obtain ⟨i, rfl⟩ := mem_two.mp he
    obtain ⟨j, rfl⟩ := mem_two.mp hf
    exact (Finset.disjoint_left.mp hd.2 (firstColumn_mem i) (firstColumn_mem j)).elim

private theorem cyclic_no_complementary {k : ℕ} (hk : 3 ≤ k)
    (e : TwoEdge (k + 1) 2) (he : e ∈ (cyclic k).two)
    (f : TwoEdge (k + 1) 2) (hf : f ∈ (cyclic k).two) : ¬ complementary e f := by
  obtain ⟨i, rfl⟩ := mem_two.mp he
  obtain ⟨j, rfl⟩ := mem_two.mp hf
  rintro ⟨_, _, h⟩
  have h₀ : ((next i).castSucc, (0 : Fin 2)) ∈ halves (edge j) := by
    rw [h]
    simp [opposite, edge]
  have h₁ : (i.castSucc, (1 : Fin 2)) ∈ halves (edge j) := by
    rw [h]
    simp [opposite, edge]
  have hj : next i = j := by simpa [halves, edge] using h₀
  have hi : i = next j := by simpa [halves, edge] using h₁
  exact next_next_ne hk i ((congrArg next hj).trans hi.symm)

private theorem cyclic_dependency {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    dependency (cyclic k) (edge i) (edge (next i)) := by
  refine ⟨edge_mem_two i, edge_mem_two (next i), edge_nondegenerate hk i,
    edge_nondegenerate hk (next i), fun h => next_ne (by omega : 2 ≤ k) i (edge_injective h).symm, ?_, ?_⟩
  · intro c hc
    simp only [opposite, edge, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · obtain ⟨j, hj⟩ := (finRotate _).surjective i
      change next j = i at hj
      exact Or.inr ⟨edge j, edge_mem_two j, by simp [halves, edge, hj]⟩
    · exact Or.inr ⟨edge (next i), edge_mem_two (next i), by simp [halves, edge]⟩
  · exact ⟨((next i).castSucc, 0), by simp [halves, edge], by simp [opposite, edge]⟩

private abbrev Bilinear (m n : ℕ) := (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ

private def cellForm {m n : ℕ} (c : Cell m n) : Bilinear m n :=
  LinearMap.mk₂ ℝ (fun x y => x c.1 * y c.2)
    (fun _ _ _ => add_mul ..) (fun _ _ _ => mul_assoc ..)
    (fun _ _ _ => mul_add ..) (fun _ _ _ => mul_left_comm ..)

private theorem form_cyclic (k : ℕ) (x : Fin (k + 1) → ℝ) (y : Fin 2 → ℝ) :
    form (cyclic k) x y =
      (x (Fin.last k) * y 0)^2 + ∑ i : Fin k, (x i.castSucc * y 0 +
        x (next i).castSucc * y 1)^2 := by
  unfold form
  simp only [cyclic, Finset.sum_singleton]
  rw [Finset.sum_image (fun a _ b _ hab => edge_injective hab)]
  rfl

private theorem cyclic_length (k : ℕ) : displayedLength (cyclic k) = k + 1 := by
  simp [displayedLength, cyclic, Finset.card_image_of_injective _ edge_injective, Nat.add_comm]

private theorem cyclic_hasSOS (k : ℕ) : hasSOS (form (cyclic k)) (k + 1) := by
  refine ⟨Fin.lastCases (cellForm (Fin.last k, 0)) (fun i =>
    cellForm (edge i).1 + cellForm (edge i).2), ?_⟩
  intro x y
  rw [form_cyclic, Fin.sum_univ_castSucc, add_comm]
  simp [cellForm, edge, LinearMap.mk₂_apply]

private theorem length_le_of_coordinate_slice {m n r : ℕ}
    {P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} (h : hasSOS P r)
    (y₀ : Fin n → ℝ) (hslice : ∀ x, P x y₀ = ∑ i : Fin m, (x i)^2) :
    m ≤ r := by
  obtain ⟨f, hf⟩ := h
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun a =>
      { toFun := fun x => f a x y₀
        map_add' := by intro x z; simp
        map_smul' := by intro c x; simp }
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz : L x = 0 := LinearMap.mem_ker.mp hx
    have hzero (a : Fin r) : f a x y₀ = 0 := by
      change L x a = (0 : Fin r → ℝ) a
      rw [hz]
    have hsum : ∑ i : Fin m, (x i)^2 = 0 := by
      rw [← hslice, hf]
      simp [hzero]
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (x j))).mp hsum i (Finset.mem_univ i)
    simpa [pow_two] using hi
  simpa using LinearMap.finrank_le_finrank_of_injective hL

private theorem cyclic_irreducible (k : ℕ) : irreducible (cyclic k) := by
  rw [irreducible, cyclic_length]
  refine ⟨cyclic_hasSOS k, fun r hr => ?_⟩
  apply length_le_of_coordinate_slice hr (fun j => if j = 0 then 1 else 0)
  intro x
  rw [form_cyclic, Fin.sum_univ_castSucc, add_comm]
  simp

/-- Every cycle length from three onward occurs in the class in the claim. -/
theorem result : claim := by
  intro k hk
  refine ⟨k + 1, 2, cyclic k, le_rfl, by omega, ?_,
    cyclic_simplicity hk, cyclic_W1 k, cyclic_W2prime k, cyclic_W3 k,
    ?_, ⟨by omega, edge, edge_injective, cyclic_dependency hk⟩, cyclic_irreducible k⟩
  · exact ⟨(Fin.last k, 0), by simp [cyclic]⟩
  · intro e he f hf
    exact cyclic_no_complementary hk e he f hf

private theorem cyclic_violates_W2_of_three_le {k : ℕ} (hk : 3 ≤ k) : ¬ W2 (cyclic k) := by
  intro h
  have hblock (i : Fin k) : contractionBlock (cyclic k) {edge i} :=
    Or.inl ⟨edge i, edge_mem_two i, edge_nondegenerate hk i, fun f hf =>
      cyclic_no_complementary hk (edge i) (edge_mem_two i) f hf, rfl⟩
  have hinj : Function.Injective (fun i : Fin k => ({edge i} : Finset (TwoEdge (k + 1) 2))) := by
    intro i j hij
    exact edge_injective (Finset.singleton_inj.mp hij)
  refine h ⟨k, by omega, fun i => {edge i}, hinj, fun i => ?_⟩
  exact ⟨hblock i, hblock (next i), fun he => next_ne (by omega : 2 ≤ k) i (hinj he).symm,
    edge i, by simp, edge (next i), by simp, cyclic_dependency hk i⟩

private theorem cyclic_small_block (k : ℕ) (hk : k < 3)
    (B : Finset (TwoEdge (k + 1) 2)) (hB : contractionBlock (cyclic k) B) :
    B = (cyclic k).two := by
  have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases_k with rfl | rfl | rfl
  · rcases hB with ⟨e, he, _, _, _⟩ | ⟨e, he, _, _, _, _⟩
    all_goals obtain ⟨i, _⟩ := mem_two.mp he; exact Fin.elim0 i
  · rcases hB with ⟨e, he, hn, _, _⟩ | ⟨e, he, _, _, hn, _⟩
    · obtain ⟨i, rfl⟩ := mem_two.mp he
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hn.1 (by decide)).elim
    · obtain ⟨i, rfl⟩ := mem_two.mp he
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hn.1.1 (by decide)).elim
  · let (e f : TwoEdge 3 2) : Decidable (complementary e f) := by
      unfold complementary nondegenerate
      infer_instance
    have hcomp (i : Fin 2) : complementary (edge i) (edge (next i)) := by
      fin_cases i <;> decide
    rcases hB with ⟨e, he, _, hno, _⟩ | ⟨e, he, f, hf, hcf, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_two.mp he
      exact (hno _ (edge_mem_two (next i)) (hcomp i)).elim
    · obtain ⟨i, rfl⟩ := mem_two.mp he
      obtain ⟨j, rfl⟩ := mem_two.mp hf
      have hne : i ≠ j := by
        intro h
        subst j
        have hfalse (i : Fin 2) : ¬ complementary (edge i) (edge i) := by
          fin_cases i <;> decide
        exact hfalse i hcf
      fin_cases i <;> fin_cases j <;> first | decide | exact (hne rfl).elim

/-- The cyclic construction violates W2 exactly at lengths at least three. -/
theorem cyclic_violates_W2 {k : ℕ} : ¬ W2 (cyclic k) ↔ 3 ≤ k := by
  refine ⟨fun h => ?_, cyclic_violates_W2_of_three_le⟩
  by_contra! hk
  apply h
  rintro ⟨n, hn, B, _, hArc⟩
  have hpos : 0 < n := by omega
  obtain ⟨h₁, h₂, hne, _⟩ := hArc ⟨0, hpos⟩
  exact hne ((cyclic_small_block k hk _ h₁).trans (cyclic_small_block k hk _ h₂).symm)

/-- Attaining the C4-free one-edge maximum, the paper's limited condition. -/
def limited {m n : ℕ} (G : Configuration m n) : Prop :=
  W1 G ∧ ∀ H : Configuration m n, W1 H → H.one.card ≤ G.one.card

/-- A maximum C4-free one-edge set in two columns meets every row. -/
theorem limited_row_nonempty {m : ℕ} {G : Configuration m 2}
    (hG : limited G) (i : Fin m) : ∃ j : Fin 2, (i,j) ∈ G.one := by
  by_contra hi
  let H : Configuration m 2 := ⟨insert (i, 0) G.one, ∅⟩
  have hnew : (i, (0 : Fin 2)) ∉ G.one := fun h => hi ⟨0, h⟩
  have hins {a : Fin m} {j : Fin 2} (h : (a,j) ∈ H.one) :
      (a,j) = (i,0) ∨ (a,j) ∈ G.one := Finset.mem_insert.mp h
  have hcol {a : Fin m} {j : Fin 2} (ha : a = i) (h : (a,j) ∈ H.one) : j = 0 := by
    rcases hins h with he | he
    · exact congrArg Prod.snd he
    · exact (hi ⟨j, ha ▸ he⟩).elim
  have hold {a : Fin m} {j : Fin 2} (ha : a ≠ i) (h : (a,j) ∈ H.one) :
      (a,j) ∈ G.one := (hins h).resolve_left (fun he => ha (congrArg Prod.fst he))
  have hW : W1 H := by
    intro a b j l hab hjl ⟨haj, hal, hbj, hbl⟩
    have ha : a ≠ i := fun h => hjl ((hcol h haj).trans (hcol h hal).symm)
    have hb : b ≠ i := fun h => hjl ((hcol h hbj).trans (hcol h hbl).symm)
    exact hG.1 a b j l hab hjl ⟨hold ha haj, hold ha hal, hold hb hbj, hold hb hbl⟩
  have hcard := hG.2 H hW
  change (insert (i, 0) G.one).card ≤ G.one.card at hcard
  rw [Finset.card_insert_of_notMem hnew] at hcard
  omega

/-- In two columns, if each edge spanning both columns has one-edge incidences
in its endpoint rows and its halves avoid those one-edges, W2′ is avoided exactly
when every two-edge uses one column. Limitedness supplies the row incidences. -/
theorem two_columns_W2prime_iff_same_column {m : ℕ} {G : Configuration m 2}
    (hRows : ∀ e ∈ G.two, e.1.2 ≠ e.2.2 →
      (∃ j : Fin 2, (e.1.1, j) ∈ G.one) ∧ (∃ j : Fin 2, (e.2.1, j) ∈ G.one))
    (hS : ∀ e ∈ G.two, Disjoint (halves e) G.one) :
    W2prime G ↔ ∀ e ∈ G.two, e.1.2 = e.2.2 := by
  refine ⟨fun hW e he => ?_, fun h e he hn => (hn.2 (h e he)).elim⟩
  by_contra hcol
  have hd := Finset.disjoint_left.mp (hS e he)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hRows e he hcol
  have hrow : e.1.1 ≠ e.2.1 := by
    intro hr
    have hleft : a ≠ e.1.2 := by
      rintro rfl
      exact hd (by simp [halves]) ha
    have hright : a ≠ e.2.2 := by
      rintro rfl
      exact hd (by simp [halves]) (hr ▸ ha)
    exact hcol (Fin.ext (by
      have hl : a.val ≠ e.1.2.val := fun h => hleft (Fin.ext h)
      have hr' : a.val ≠ e.2.2.val := fun h => hright (Fin.ext h)
      omega))
  have hn : nondegenerate e := ⟨hrow, hcol⟩
  have ha' : a ≠ e.1.2 := by
    rintro rfl
    exact hd (by simp [halves]) ha
  have hb' : b ≠ e.2.2 := by
    rintro rfl
    exact hd (by simp [halves]) hb
  have hac : a = e.2.2 := by
    apply Fin.ext
    have haV : a.val ≠ e.1.2.val := fun h => ha' (Fin.ext h)
    have hnV : e.1.2.val ≠ e.2.2.val := fun h => hn.2 (Fin.ext h)
    omega
  have hbc : b = e.1.2 := by
    apply Fin.ext
    have hbV : b.val ≠ e.2.2.val := fun h => hb' (Fin.ext h)
    have hnV : e.1.2.val ≠ e.2.2.val := fun h => hn.2 (Fin.ext h)
    omega
  apply hW e he hn
  intro q hq
  simp only [opposite, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact hac ▸ ha
  · exact hbc ▸ hb

end
end D5.S3.QuadraticForms.QiCuiXuLongCycles
