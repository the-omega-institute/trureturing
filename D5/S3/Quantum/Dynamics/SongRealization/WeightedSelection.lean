/- GID: D5/S3/Quantum/Dynamics/SongRealization/WeightedSelection
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/SongRealization/WeightedSelection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic cell selection preserves every marked transfer in an unweighted oriented graph. -/

module

public import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
import all D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
import Batteries.Tactic.OpenPrivate
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Song, Lemma 4.1 and Theorem 4.2, for integral skew adjacency and Cartesian exponent two. -/

namespace D5.S3.Quantum.Dynamics.SongRealization.WeightedSelection

open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer (walk Transfers)
open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization (IsSigned)
open Matrix
open scoped BigOperators Kronecker
attribute [local instance] Classical.propDecidable

noncomputable section

open private exp_intertwines exp_kronecker_sum from D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

abbrev Skew {V : Type*} (B : Matrix V V ℤ) := ∀ u v, B v u = -B u v

theorem diagonal_zero {V : Type*} {B : Matrix V V ℤ} (hB : Skew B) (u : V) :
    B u u = 0 := by have h := hB u u; omega

def support {V : Type*} (B : Matrix V V ℤ) (hB : Skew B) : SimpleGraph V where
  Adj u v := B u v ≠ 0
  symm := ⟨fun {u v} h => by simpa [hB u v] using h⟩
  loopless := ⟨fun u => by simp [diagonal_zero hB]⟩

def square {V : Type*} [DecidableEq V] (B : Matrix V V ℤ) :
    Matrix (V × V) (V × V) ℤ :=
  B ⊗ₖ (1 : Matrix V V ℤ) + (1 : Matrix V V ℤ) ⊗ₖ B

theorem square_entry {V : Type*} [DecidableEq V] {B : Matrix V V ℤ}
    (hB : Skew B) (x y : V × V) :
    square B x y = if x.1 = y.1 then B x.2 y.2 else if x.2 = y.2 then B x.1 y.1 else 0 := by
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [square, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h₁, h₂,
      diagonal_zero hB]

theorem square_skew {V : Type*} [DecidableEq V] {B : Matrix V V ℤ} (hB : Skew B) :
    Skew (square B) := by
  intro x y
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [square_entry hB, h₁, h₂, eq_comm (a := y.1) (b := x.1),
      eq_comm (a := y.2) (b := x.2), hB x.1 y.1, hB x.2 y.2, diagonal_zero hB]

theorem square_support {V : Type*} [DecidableEq V] {B : Matrix V V ℤ} (hB : Skew B) :
    support (square B) (square_skew hB) = (support B hB).boxProd (support B hB) := by
  ext x y
  rw [SimpleGraph.boxProd_adj]
  change square B x y ≠ 0 ↔ (B x.1 y.1 ≠ 0 ∧ x.2 = y.2) ∨
    (B x.2 y.2 ≠ 0 ∧ x.1 = y.1)
  rw [square_entry hB]
  by_cases h₁ : x.1 = y.1
  · simp [h₁, diagonal_zero hB]
  · by_cases h₂ : x.2 = y.2 <;> simp [h₁, h₂]

def markedDiagonal {V : Type*} (M : Set V) : Set (V × V) :=
  {x | x.1 = x.2 ∧ x.1 ∈ M}

theorem marked_independent {V : Type*} [DecidableEq V] {B : Matrix V V ℤ}
    (hB : Skew B) (M : Set V) :
    ∀ u ∈ markedDiagonal M, ∀ v ∈ markedDiagonal M, square B u v = 0 := by
  rintro ⟨a,b⟩ ⟨hab : a = b, _⟩ ⟨d,e⟩ ⟨hde : d = e, _⟩
  subst b
  subst e
  by_cases h : a = d <;> simp [square_entry hB, h, diagonal_zero hB]

theorem shared_mark_weight {V : Type*} [DecidableEq V] {B : Matrix V V ℤ}
    (hB : Skew B) (a b p q : V)
    (hp : square B (a,b) (p,p) ≠ 0) (hq : square B (a,b) (q,q) ≠ 0) :
    (square B (a,b) (p,p)).natAbs = (square B (a,b) (q,q)).natAbs := by
  have coordinate (z : V) (hz : square B (a,b) (z,z) ≠ 0) : z = a ∨ z = b := by
    by_cases ha : a = z
    · exact Or.inl ha.symm
    by_cases hb : b = z
    · exact Or.inr hb.symm
    · exact False.elim (hz (by simp [square_entry hB, ha, hb]))
  have hab : a ≠ b := by
    intro he
    subst b
    exact hp (by
      by_cases h : a = p <;> simp [square_entry hB, h, diagonal_zero hB])
  have swapWeight : (B a b).natAbs = (B b a).natAbs := by rw [hB a b, Int.natAbs_neg]
  rcases coordinate p hp with rfl | rfl <;> rcases coordinate q hq with rfl | rfl
  · rfl
  · simpa [square_entry hB, hab] using swapWeight.symm
  · simpa [square_entry hB, hab] using swapWeight
  · rfl

section Cells

variable {W : Type*} (M : Set W) (r : ℕ) (c : W → ℕ)

def root (u : W) : ℕ := if u ∈ M then 1 else r * c u

def Cell (u : W) : Type :=
  if u ∈ M then Unit else ZMod (r ^ 2) × Fin (c u ^ 2)

def markedEquiv {u : W} (h : u ∈ M) : Cell M r c u ≃ Unit :=
  Equiv.cast (ite_eq_left h)

def unmarkedEquiv {u : W} (h : u ∉ M) : Cell M r c u ≃ ZMod (r ^ 2) × Fin (c u ^ 2) :=
  Equiv.cast (ite_eq_right h)

instance cellFintype [NeZero r] (u : W) : Fintype (Cell M r c u) :=
  if h : u ∈ M then Fintype.ofEquiv Unit (markedEquiv M r c h).symm
  else Fintype.ofEquiv _ (unmarkedEquiv M r c h).symm

theorem card_cell [NeZero r] (u : W) : Fintype.card (Cell M r c u) = root M r c u ^ 2 := by
  by_cases h : u ∈ M
  · rw [Fintype.card_congr (markedEquiv M r c h)]
    simp [root, h]
  · rw [Fintype.card_congr (unmarkedEquiv M r c h)]
    simp [root, h, mul_pow, ZMod.card]

abbrev Vertex := (u : W) × Cell M r c u

def markedVertex (u : M) : Vertex M r c :=
  ⟨u, (markedEquiv M r c u.property).symm ()⟩

theorem markedVertex_injective : Function.Injective (markedVertex M r c) :=
  fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

theorem mem_marked_range_iff (x : Vertex M r c) :
    x ∈ Set.range (markedVertex M r c) ↔ x.1 ∈ M := by
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · rintro h
    refine ⟨⟨x.1,h⟩, Sigma.ext rfl ?_⟩
    apply heq_of_eq
    apply (markedEquiv M r c h).injective
    exact Subsingleton.elim _ _

def cyclicCoord (x : Vertex M r c) : ZMod (r^2) :=
  if h : x.1 ∈ M then 0 else (unmarkedEquiv M r c h x.2).1

variable {M r c}

def threshold (C : Matrix W W ℤ) (u v : W) : ℕ :=
  r * (C u v).natAbs / (c u * c v)

def selected (C : Matrix W W ℤ) (x y : Vertex M r c) : Prop :=
  C x.1 y.1 ≠ 0 ∧
    (x.1 ∈ M ∨ y.1 ∈ M ∨ (cyclicCoord M r c x + cyclicCoord M r c y).val <
      threshold (r := r) (c := c) C x.1 y.1)

theorem selected_symm {C : Matrix W W ℤ} (hC : Skew C) (x y : Vertex M r c) :
    selected C y x ↔ selected C x y := by
  simp only [selected, threshold, hC x.1 y.1, neg_ne_zero, Int.natAbs_neg,
    add_comm (cyclicCoord M r c y), mul_comm (c y.1) (c x.1)]
  tauto

def adjacency (C : Matrix W W ℤ) : Matrix (Vertex M r c) (Vertex M r c) ℤ :=
  fun x y => if selected C x y then (C x.1 y.1).sign else 0

theorem adjacency_skew {C : Matrix W W ℤ} (hC : Skew C) :
    Skew (adjacency (M := M) (r := r) (c := c) C) := by
  intro x y
  simp only [adjacency, selected_symm hC x y, hC x.1 y.1, Int.sign_neg]
  split <;> simp

theorem adjacency_signed (C : Matrix W W ℤ) (x y : Vertex M r c) :
    adjacency C x y = 0 ∨ adjacency C x y = 1 ∨ adjacency C x y = -1 := by
  by_cases h : selected C x y
  · simp only [adjacency, ite_eq_left h]
    rcases lt_trichotomy (C x.1 y.1) 0 with hn | hz | hp
    · exact Or.inr (Or.inr (Int.sign_eq_neg_one_of_neg hn))
    · simp [hz]
    · exact Or.inr (Or.inl (Int.sign_eq_one_of_pos hp))
  · simp [adjacency, h]

theorem adjacency_ne_zero {C : Matrix W W ℤ} {x y : Vertex M r c} :
    adjacency C x y ≠ 0 ↔ selected C x y := by
  by_cases h : selected C x y
  · simp [adjacency, h, h.1]
  · simp [adjacency, h]

theorem adjacency_same_cell {C : Matrix W W ℤ} (hC : Skew C)
    (x y : Vertex M r c) (h : x.1 = y.1) : adjacency C x y = 0 := by
  simp [adjacency, selected, h, diagonal_zero hC]

end Cells

section RowCount

private theorem val_finEquiv {n : ℕ} [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x).val = x.val := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n => rfl

theorem cyclic_count {n k : ℕ} [NeZero n] (a : ZMod n) :
    (∑ j : ZMod n, if (a + j).val < k then 1 else 0) = min n k := by
  calc
    _ = ∑ j : Fin n, if j.val < k then 1 else 0 := by
      symm
      refine Fintype.sum_equiv ((ZMod.finEquiv n).toEquiv.trans (Equiv.addLeft a).symm) _ _ ?_
      intro j
      change (if j.val < k then 1 else 0) =
        if (Equiv.addLeft a ((Equiv.addLeft a).symm (ZMod.finEquiv n j))).val < k then 1 else 0
      rw [Equiv.apply_symm_apply, val_finEquiv]
    _ = _ := by
      rw [Finset.sum_boole]
      exact Fin.card_filter_val_lt

variable {W : Type*} {M : Set W} {r : ℕ} {c : W → ℕ} [NeZero r]

def rowDegree (C : Matrix W W ℤ) (x : Vertex M r c) (v : W) : ℕ :=
  ∑ y : Cell M r c v, if selected C x ⟨v,y⟩ then 1 else 0

theorem rowDegree_zero {C : Matrix W W ℤ} (x : Vertex M r c) (v : W) (h : C x.1 v = 0) :
    rowDegree C x v = 0 := by simp [rowDegree, selected, h]

theorem rowDegree_complete {C : Matrix W W ℤ} (x : Vertex M r c) (v : W)
    (h : C x.1 v ≠ 0) (hm : x.1 ∈ M ∨ v ∈ M) :
    rowDegree C x v = root M r c v ^ 2 := by
  rcases hm with hm | hm <;> simp [rowDegree, selected, h, hm, card_cell]

theorem rowDegree_cyclic {C : Matrix W W ℤ} (x : Vertex M r c) (v : W)
    (h : C x.1 v ≠ 0) (hu : x.1 ∉ M) (hv : v ∉ M)
    (hk : threshold (r := r) (c := c) C x.1 v ≤ r ^ 2) :
    rowDegree C x v = threshold (r := r) (c := c) C x.1 v * c v ^ 2 := by
  let a := cyclicCoord M r c x
  let k := threshold (r := r) (c := c) C x.1 v
  calc
    _ = ∑ y : ZMod (r^2) × Fin (c v^2), if (a + y.1).val < k then 1 else 0 := by
      refine Fintype.sum_equiv (unmarkedEquiv M r c hv) _ _ ?_
      intro y
      simp [selected, h, hu, hv, cyclicCoord, a, k]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ j : ZMod (r^2), ∑ _ : Fin (c v^2), (if (a + j).val < k then 1 else 0 : ℕ)) = _
      calc
        _ = ∑ j : ZMod (r^2), (if (a + j).val < k then 1 else 0 : ℕ) * c v ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          simp [Finset.sum_const]
        _ = _ := by rw [← Finset.sum_mul, cyclic_count, min_eq_right hk]

end RowCount

section Lift

variable {W : Type*} {M : Set W} {r : ℕ} {c : W → ℕ} {C : Matrix W W ℤ}

/-- Numeric conditions for complete marked blocks and cyclic unmarked blocks. -/
structure Parameters (C : Matrix W W ℤ) (M : Set W) (r : ℕ) (c : W → ℕ) : Prop where
  scale : 2 ≤ r
  positive : ∀ v, 0 < c v
  independent : ∀ u ∈ M, ∀ v ∈ M, C u v = 0
  incident : ∀ u v, v ∈ M → C u v ≠ 0 → c u = (C u v).natAbs
  divisible : ∀ u v, c u * c v ∣ r
  weight_bound : ∀ u v, (C u v).natAbs ≤ r

theorem root_pos (p : Parameters C M r c) (u : W) : 0 < root M r c u := by
  have hr := p.scale
  unfold root
  split
  · decide
  · exact Nat.mul_pos (by omega : 0 < r) (p.positive u)

theorem threshold_exact (p : Parameters C M r c) (u v : W) :
    threshold (r := r) (c := c) C u v * (c u * c v) = r * (C u v).natAbs :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_left (p.divisible u v) _)

theorem threshold_bound (p : Parameters C M r c) (u v : W) :
    threshold (r := r) (c := c) C u v ≤ r ^ 2 :=
  calc
    _ ≤ r * (C u v).natAbs := Nat.div_le_self ..
    _ ≤ r ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left r (p.weight_bound u v)

theorem rowDegree_exact [NeZero r] (hC : Skew C) (p : Parameters C M r c)
    (x : Vertex M r c) (v : W) :
    rowDegree C x v * root M r c x.1 = r * (C x.1 v).natAbs * root M r c v := by
  by_cases h : C x.1 v = 0
  · simp [rowDegree_zero x v h, h]
  by_cases hu : x.1 ∈ M
  · have hv : v ∉ M := fun hv => h (p.independent _ hu _ hv)
    have hr := p.incident v x.1 hu (by simpa [hC x.1 v] using h)
    rw [hC x.1 v, Int.natAbs_neg] at hr
    rw [rowDegree_complete x v h (Or.inl hu)]
    simp [root, hu, hv, hr, pow_two]
  by_cases hv : v ∈ M
  · rw [rowDegree_complete x v h (Or.inr hv)]
    simp [root, hu, hv, p.incident _ _ hv h]
  rw [rowDegree_cyclic x v h hu hv (threshold_bound p _ _)]
  simp only [root, ite_eq_right hu, ite_eq_right hv]
  calc
    _ = (threshold (r := r) (c := c) C x.1 v * (c x.1 * c v)) * (r * c v) := by ring
    _ = _ := by rw [threshold_exact p]

theorem rowDegree_pos [NeZero r] (hC : Skew C) (p : Parameters C M r c)
    (x : Vertex M r c) (v : W) (h : C x.1 v ≠ 0) :
    0 < rowDegree C x v := by
  have hprod := rowDegree_exact hC p x v
  have hr : 0 < r := by have := p.scale; omega
  have hp := Nat.mul_pos (Nat.mul_pos hr (Int.natAbs_pos.mpr h)) (root_pos p v)
  rw [← hprod] at hp
  exact Nat.pos_of_mul_pos_right hp

theorem adjacency_connected [NeZero r] (hC : Skew C) (p : Parameters C M r c)
    (hConn : (support C hC).Connected) (hM : M.Nonempty) :
    (support (adjacency (M := M) (r := r) (c := c) C) (adjacency_skew hC)).Connected := by
  let G := support (adjacency (M := M) (r := r) (c := c) C) (adjacency_skew hC)
  obtain ⟨a,ha⟩ := hM
  let start := markedVertex M r c ⟨a,ha⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr ⟨start, ?_⟩
  have reachable (v : W) : ∀ y : Cell M r c v, G.Reachable start ⟨v,y⟩ := by
    have path := (SimpleGraph.reachable_iff_reflTransGen a v).mp (hConn.preconnected a v)
    induction path with
    | refl =>
      intro y
      have hy : (⟨a,y⟩ : Vertex M r c) = start := by
        change (⟨a,y⟩ : Vertex M r c) = ⟨a,(markedEquiv M r c ha).symm ()⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply (markedEquiv M r c ha).injective
        exact Subsingleton.elim _ _
      rw [hy]
    | @tail u v _ huv ih =>
      intro y
      have hback : C v u ≠ 0 := by
        change C u v ≠ 0 at huv
        simpa [hC u v] using huv
      have hpos := rowDegree_pos hC p (⟨v,y⟩ : Vertex M r c) u hback
      have neighbor : ∃ z : Cell M r c u, selected C ⟨v,y⟩ ⟨u,z⟩ := by
        by_contra! hnone
        simp [rowDegree, hnone] at hpos
      obtain ⟨z,hz⟩ := neighbor
      have edge : G.Adj ⟨v,y⟩ ⟨u,z⟩ := adjacency_ne_zero.mpr hz
      exact (ih z).trans edge.symm.reachable
  exact fun x => reachable x.1 x.2

def asComplex {U V : Type*} (A : Matrix U V ℤ) : Matrix U V ℂ := A.map Int.cast

def inclusion (M : Set W) (r : ℕ) (c : W → ℕ) : Matrix (Vertex M r c) W ℂ :=
  fun x v => if x.1 = v then (root M r c v : ℂ)⁻¹ else 0

variable [Fintype W]

theorem inclusion_orthonormal [NeZero r] [DecidableEq W] (p : Parameters C M r c) :
    (inclusion M r c)ᴴ * inclusion M r c = 1 := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    have hn : (root M r c u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (root_pos p u).ne'
    simp [Matrix.conjTranspose_apply, inclusion, card_cell, pow_two]
    field_simp
  · calc
      _ = ∑ w : W, ∑ z : Cell M r c w, (0 : ℂ) := by
        congr 1
        funext w
        apply Finset.sum_congr rfl
        intro z _
        by_cases hw : w = u
        · subst w
          simp [Matrix.conjTranspose_apply, inclusion, h]
        · simp [Matrix.conjTranspose_apply, inclusion, hw]
      _ = _ := by simp [h]

omit [Fintype W] in
theorem arbitrary_row [NeZero r] (hC : Skew C) (p : Parameters C M r c)
    (x : Vertex M r c) (v : W) :
    (∑ y : Cell M r c v, asComplex (adjacency C) x ⟨v,y⟩ *
      (root M r c v : ℂ)⁻¹) =
      (root M r c x.1 : ℂ)⁻¹ * ((r : ℂ) * asComplex C x.1 v) := by
  have he := rowDegree_exact hC p x v
  have hcast : (rowDegree C x v : ℂ) * (root M r c x.1 : ℂ) =
      (r : ℂ) * ((C x.1 v).natAbs : ℂ) * (root M r c v : ℂ) := by exact_mod_cast he
  have hu : (root M r c x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (root_pos p _).ne'
  have hv : (root M r c v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (root_pos p _).ne'
  have hs : ((C x.1 v).sign : ℂ) * ((C x.1 v).natAbs : ℂ) = (C x.1 v : ℂ) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℂ) (Int.sign_mul_natAbs (C x.1 v))
  have division : (rowDegree C x v : ℂ) / (root M r c v : ℂ) =
      ((r : ℂ) * ((C x.1 v).natAbs : ℂ)) / (root M r c x.1 : ℂ) :=
    (div_eq_div_iff hv hu).mpr hcast
  have hsum : (∑ y : Cell M r c v, asComplex (adjacency C) x ⟨v,y⟩) =
      (rowDegree C x v : ℂ) * ((C x.1 v).sign : ℂ) := by
    simp only [rowDegree, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul, ite_mul, one_mul, zero_mul, asComplex, Matrix.map_apply, adjacency,
      Int.cast_ite, Int.cast_zero]
  rw [← Finset.sum_mul, hsum, asComplex, Matrix.map_apply]
  calc
    _ = ((C x.1 v).sign : ℂ) * ((rowDegree C x v : ℂ) / (root M r c v : ℂ)) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [division, div_eq_mul_inv, ← hs]; ring

theorem intertwines [NeZero r] (hC : Skew C) (p : Parameters C M r c) :
    asComplex (adjacency C) * inclusion M r c = inclusion M r c * ((r : ℂ) • asComplex C) := by
  classical
  ext x v
  simp only [Matrix.mul_apply, Fintype.sum_sigma, inclusion, Matrix.smul_apply, smul_eq_mul,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single v]
  · simpa using arbitrary_row hC p x v
  · intro w _ hw
    simp [hw]
  · simp

end Lift

section SquareParameters

variable {W : Type*} {C : Matrix W W ℤ} {M : Set W}

def coefficient (C : Matrix W W ℤ) (M : Set W) (u : W) : ℕ :=
  if h : ∃ v ∈ M, C u v ≠ 0 then (C u h.choose).natAbs else 1

theorem coefficient_pos (u : W) : 0 < coefficient C M u := by
  unfold coefficient
  split
  · rename_i h
    exact Int.natAbs_pos.mpr h.choose_spec.2
  · decide

theorem coefficient_eq (hweight : ∀ u v w, v ∈ M → w ∈ M → C u v ≠ 0 → C u w ≠ 0 →
    (C u v).natAbs = (C u w).natAbs) {u v : W} (hv : v ∈ M) (he : C u v ≠ 0) :
    coefficient C M u = (C u v).natAbs := by
  unfold coefficient
  rw [dite_eq_left ⟨v,hv,he⟩]
  exact hweight _ _ _ (Exists.choose_spec (⟨v,hv,he⟩ : ∃ w ∈ M, C u w ≠ 0)).1 hv
    (Exists.choose_spec (⟨v,hv,he⟩ : ∃ w ∈ M, C u w ≠ 0)).2 he

variable [Fintype W]

def scale (C : Matrix W W ℤ) (M : Set W) : ℕ :=
  let weights := ∑ u, ∑ v, (C u v).natAbs
  let product := ∏ v, coefficient C M v
  (2 + weights) * (product * product)

theorem scale_ge_sum (C : Matrix W W ℤ) (M : Set W) :
    2 + (∑ u, ∑ v, (C u v).natAbs) ≤ scale C M := by
  apply Nat.le_mul_of_pos_right
  exact Nat.mul_pos (Finset.prod_pos (fun u _ => coefficient_pos u))
    (Finset.prod_pos (fun u _ => coefficient_pos u))

theorem scale_ge_two (C : Matrix W W ℤ) (M : Set W) : 2 ≤ scale C M :=
  (Nat.le_add_right _ _).trans (scale_ge_sum C M)

instance scaleNeZero (C : Matrix W W ℤ) (M : Set W) : NeZero (scale C M) :=
  ⟨by have := scale_ge_two C M; omega⟩

theorem scale_divisible (C : Matrix W W ℤ) (M : Set W) (u v : W) :
    coefficient C M u * coefficient C M v ∣ scale C M := by
  have h (w : W) : coefficient C M w ∣ ∏ z, coefficient C M z :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ w)
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (h u) (h v)) _

theorem scale_ge_weight (C : Matrix W W ℤ) (M : Set W) (u v : W) :
    (C u v).natAbs ≤ scale C M := by
  have h₁ : (C u v).natAbs ≤ ∑ v, (C u v).natAbs :=
    Finset.single_le_sum (f := fun z => (C u z).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have h₂ : (∑ v, (C u v).natAbs) ≤ ∑ w, ∑ v, (C w v).natAbs :=
    Finset.single_le_sum (f := fun w => ∑ v, (C w v).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  exact h₁.trans (h₂.trans ((Nat.le_add_left _ _).trans (scale_ge_sum C M)))

end SquareParameters

section WeightedSquare

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Matrix V V ℤ} {M : Set V}

theorem square_parameters (hB : Skew B) (M : Set V) :
    Parameters (square B) (markedDiagonal M) (scale (square B) (markedDiagonal M))
      (coefficient (square B) (markedDiagonal M)) where
  scale := scale_ge_two _ _
  positive := coefficient_pos
  independent := marked_independent hB M
  incident := by
    intro u v hv he
    apply coefficient_eq _ hv he
    rintro ⟨a,b⟩ ⟨p,p'⟩ ⟨q,q'⟩ ⟨hp : p = p', _⟩ ⟨hq : q = q', _⟩
    subst p'
    subst q'
    exact shared_mark_weight hB a b p q
  divisible := scale_divisible _ _
  weight_bound := scale_ge_weight _ _

omit [Fintype V] [DecidableEq V] in
def diagonalMark (M : Set V) (a : M) : markedDiagonal M :=
  ⟨(a.1,a.1), rfl, a.2⟩

omit [Fintype V] [DecidableEq V] in
theorem diagonalMark_surjective : Function.Surjective (diagonalMark M) := by
  rintro ⟨⟨a,b⟩, hab : a = b, ha⟩
  subst b
  exact ⟨⟨a,ha⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem diagonalMark_injective : Function.Injective (diagonalMark M) :=
  fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h)

abbrev VertexOf (B : Matrix V V ℤ) (M : Set V) :=
  Vertex (markedDiagonal M) (scale (square B) (markedDiagonal M))
    (coefficient (square B) (markedDiagonal M))

def liftAdjacency (B : Matrix V V ℤ) (M : Set V) : Matrix (VertexOf B M) (VertexOf B M) ℤ :=
  adjacency (square B)

def liftInclusion (B : Matrix V V ℤ) (M : Set V) : Matrix (VertexOf B M) (V × V) ℂ :=
  inclusion (markedDiagonal M) (scale (square B) (markedDiagonal M))
    (coefficient (square B) (markedDiagonal M))

def liftMark (B : Matrix V V ℤ) (M : Set V) (a : M) : VertexOf B M :=
  markedVertex _ _ _ (diagonalMark M a)

theorem liftMark_injective : Function.Injective (liftMark B M) :=
  (markedVertex_injective _ _ _).comp diagonalMark_injective

theorem liftAdjacency_connected (hB : Skew B) (hconn : (support B hB).Connected)
    (hM : M.Nonempty) :
    (support (liftAdjacency B M) (adjacency_skew (square_skew hB))).Connected := by
  apply adjacency_connected (square_skew hB) (square_parameters hB M)
  · rw [square_support hB]
    exact hconn.boxProd hconn
  · obtain ⟨a,ha⟩ := hM
    exact ⟨(a,a), rfl, ha⟩

theorem liftInclusion_orthonormal (hB : Skew B) :
    (liftInclusion B M)ᴴ * liftInclusion B M = 1 :=
  inclusion_orthonormal (square_parameters hB M)

theorem lift_intertwines (hB : Skew B) :
    asComplex (liftAdjacency B M) * liftInclusion B M =
      liftInclusion B M * ((scale (square B) (markedDiagonal M) : ℂ) • asComplex (square B)) :=
  intertwines (square_skew hB) (square_parameters hB M)

end WeightedSquare

open NormedSpace
open scoped Matrix.Norms.Operator

section Dynamics

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem walk_intertwines (A : Matrix V V ℂ) (B : Matrix W W ℂ) (Q : Matrix V W ℂ)
    (r : ℕ) (h : A * Q = Q * ((r : ℂ) • B)) (t : ℝ) :
    walk A t * Q = Q * walk B ((r : ℝ) * t) := by
  unfold walk
  apply exp_intertwines
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Matrix.smul_mul, h,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, mul_comm (t : ℂ)]

omit [Fintype V] in
theorem asComplex_square (A : Matrix V V ℤ) :
    asComplex (square A) = asComplex A ⊗ₖ (1 : Matrix V V ℂ) + 1 ⊗ₖ asComplex A := by
  ext x y
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [asComplex, square, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h₁, h₂]

theorem walk_square (A : Matrix V V ℤ) (t : ℝ) :
    walk (asComplex (square A)) t = walk (asComplex A) t ⊗ₖ walk (asComplex A) t := by
  unfold walk
  rw [asComplex_square, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_kronecker_sum]

omit [Fintype V] [DecidableEq V] in
theorem skew_adjoint {A : Matrix V V ℤ} (hA : Skew A) : (asComplex A)ᴴ = -asComplex A := by
  ext i j
  simp [asComplex, Matrix.conjTranspose_apply, hA i j]

theorem walk_unitary {A : Matrix V V ℤ} (hA : Skew A) (t : ℝ) :
    (walk (asComplex A) t)ᴴ * walk (asComplex A) t = 1 := by
  have adj : (((t : ℂ) • asComplex A) : Matrix V V ℂ)ᴴ = -((t : ℂ) • asComplex A) := by
    rw [Matrix.conjTranspose_smul, skew_adjoint hA]
    simp
  unfold walk
  rw [← Matrix.exp_conjTranspose, adj, ← Matrix.exp_add_of_commute _ _
    (Commute.refl ((t : ℂ) • asComplex A)).neg_left, neg_add_cancel, exp_zero]

private theorem column_norm {U : Matrix V V ℂ} (hU : Uᴴ * U = 1) (a : V) :
    ∑ x, ‖U x a‖ ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix V V ℂ => M a a) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hconj (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [mul_comm]
    simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' z
  simp_rw [hconj] at h
  exact_mod_cast h

theorem walk_entry_norm_le_one {A : Matrix V V ℤ} (hA : Skew A)
    (t : ℝ) (a b : V) : ‖walk (asComplex A) t b a‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun x => ‖walk (asComplex A) t x a‖ ^ 2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ b)
  rw [column_norm (walk_unitary hA t)] at h
  nlinarith [norm_nonneg (walk (asComplex A) t b a)]

end Dynamics

section SelectedWalk

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {C : Matrix W W ℤ} {M : Set W} {r : ℕ} {c : W → ℕ}

local instance : DecidableEq (Vertex M r c) := Classical.decEq _

omit [Fintype W] in
theorem inclusion_marked_column (a : M) (x : Vertex M r c) :
    inclusion M r c x a.val = if x = markedVertex M r c a then 1 else 0 := by
  by_cases hx : x.1 = a.val
  · have he : x = markedVertex M r c a := by
      obtain ⟨u,z⟩ := x
      change u = a.1 at hx
      subst u
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact (markedEquiv M r c a.2).injective (Subsingleton.elim _ _)
    simp [he, inclusion, markedVertex, root, a.2]
  · have he : x ≠ markedVertex M r c a := fun he => hx (congrArg Sigma.fst he)
    simp [inclusion, hx, he]

theorem lifted_column [NeZero r] (hC : Skew C) (p : Parameters C M r c) (a : M)
    (t : ℝ) (x : Vertex M r c) :
    walk (asComplex (adjacency C)) t x (markedVertex M r c a) =
      (root M r c x.1 : ℂ)⁻¹ * walk (asComplex C) ((r : ℝ) * t) x.1 a.val := by
  have h := walk_intertwines _ _ _ r (intertwines hC p) t
  have entry := congrArg (fun A : Matrix (Vertex M r c) W ℂ => A x a.val) h
  simp only [Matrix.mul_apply] at entry
  simp_rw [inclusion_marked_column a] at entry
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    inclusion, ite_mul, zero_mul, Finset.sum_ite_eq] using entry

end SelectedWalk

section WeightedDynamics

variable {V : Type} [Fintype V] [DecidableEq V] {B : Matrix V V ℤ} {M : Set V}

local instance : DecidableEq (VertexOf B M) := Classical.decEq _

theorem lift_marked_amplitude (hB : Skew B) (a b : M) (t : ℝ) :
    walk (asComplex (liftAdjacency B M)) t (liftMark B M b) (liftMark B M a) =
      walk (asComplex B) ((scale (square B) (markedDiagonal M) : ℝ) * t) b.val a.val ^ 2 := by
  let r := scale (square B) (markedDiagonal M)
  let c := coefficient (square B) (markedDiagonal M)
  let S := markedDiagonal M
  change walk (asComplex (adjacency (M := S) (r := r) (c := c) (square B))) t
    (markedVertex S r c (diagonalMark M b)) (markedVertex S r c (diagonalMark M a)) = _
  rw [lifted_column (square_skew hB) (square_parameters hB M), walk_square]
  simp [markedVertex, root, diagonalMark, S, markedDiagonal, b.2, Matrix.kroneckerMap_apply, pow_two]

theorem lift_off_mark_cap (hB : Skew B) (a : M) (t : ℝ) (x : VertexOf B M)
    (hx : x ∉ Set.range (liftMark B M)) :
    ‖walk (asComplex (liftAdjacency B M)) t x (liftMark B M a)‖ ≤
      (scale (square B) (markedDiagonal M) : ℝ)⁻¹ := by
  let r := scale (square B) (markedDiagonal M)
  let c := coefficient (square B) (markedDiagonal M)
  let S := markedDiagonal M
  have hn : x.1 ∉ S := by
    intro hm
    obtain ⟨z,hz⟩ := (mem_marked_range_iff S r c x).mpr hm
    obtain ⟨b,rfl⟩ := diagonalMark_surjective z
    exact hx ⟨b,hz⟩
  change ‖walk (asComplex (adjacency (M := S) (r := r) (c := c) (square B))) t
    x (markedVertex S r c (diagonalMark M a))‖ ≤ (r : ℝ)⁻¹
  rw [lifted_column (square_skew hB) (square_parameters hB M), norm_mul, norm_inv,
    Complex.norm_natCast, root, ite_eq_right hn]
  calc
    _ ≤ ((r * c x.1 : ℕ) : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (walk_entry_norm_le_one (square_skew hB) _ _ _) (by positivity)
    _ = ((r * c x.1 : ℕ) : ℝ)⁻¹ := mul_one _
    _ ≤ (r : ℝ)⁻¹ := by
      have hr : 0 < r := Nat.lt_of_lt_of_le (by decide) (scale_ge_two (square B) S)
      apply inv_anti₀ (by exact_mod_cast hr)
      exact_mod_cast Nat.le_mul_of_pos_right r (coefficient_pos (C := square B) (M := S) x.1)

/-- All modulus-one destinations from a marked source are marked. -/
theorem lift_transfer_iff (hB : Skew B) (a : M) (t : ℝ) (x : VertexOf B M) :
    ‖walk (asComplex (liftAdjacency B M)) t x (liftMark B M a)‖ = 1 ↔
      ∃ b : M, liftMark B M b = x ∧
        ‖walk (asComplex B) ((scale (square B) (markedDiagonal M) : ℝ) * t) b.val a.val‖ = 1 := by
  have marked_iff (b : M) :
      ‖walk (asComplex (liftAdjacency B M)) t (liftMark B M b) (liftMark B M a)‖ = 1 ↔
        ‖walk (asComplex B) ((scale (square B) (markedDiagonal M) : ℝ) * t) b.val a.val‖ = 1 := by
    rw [lift_marked_amplitude hB, norm_pow]
    simpa only [one_pow] using
      sq_eq_sq₀ (norm_nonneg (walk (asComplex B) _ b.val a.val)) (zero_le_one (α := ℝ))
  constructor
  · intro ht
    by_cases hx : x ∈ Set.range (liftMark B M)
    · obtain ⟨b,rfl⟩ := hx
      exact ⟨b,rfl,(marked_iff b).mp ht⟩
    · have hr : (1 : ℝ) < scale (square B) (markedDiagonal M) := by
        exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) (scale_ge_two (square B) (markedDiagonal M))
      have hcap := lift_off_mark_cap hB a t x hx
      rw [ht] at hcap
      exact ((not_le_of_gt (inv_lt_one_of_one_lt₀ hr)) hcap).elim
  · rintro ⟨b,rfl,hb⟩
    exact (marked_iff b).mpr hb

/-- Song's signed selection lift for integral skew adjacency. Between marked vertices
the new walk squares the old amplitude at scaled time. Every unit-modulus destination
from a marked source is accounted for by the original marked set. -/
public theorem weighted_selection {G : SimpleGraph V} (hConn : G.Connected)
    (hB : Bᵀ = -B) (hG : ∀ i j, G.Adj i j ↔ B i j ≠ 0) (hM : M.Nonempty) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (Y : Matrix W W ℂ) (hY : IsSigned Y) (mark : M ↪ W) (r : ℕ),
      (D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.support Y hY).Connected ∧ 2 ≤ r ∧
      (∀ (a b : M) (t : ℝ), walk Y t (mark b) (mark a) =
        walk (B.map (Int.castRingHom ℂ)) ((r : ℝ) * t) b.val a.val ^ 2) ∧
      (∀ (a : M) (t : ℝ) (v : W), Transfers Y (mark a) v t ↔
        ∃ b : M, mark b = v ∧
          Transfers (B.map (Int.castRingHom ℂ)) a.val b.val ((r : ℝ) * t)) := by
  classical
  have hskew : Skew B := fun u v => congrFun (congrFun hB u) v
  have hsupport : support B hskew = G := by
    ext i j
    exact (hG i j).symm
  let Y := liftAdjacency B M
  have hYskew : Skew Y := adjacency_skew (square_skew hskew)
  have hY : IsSigned (asComplex Y) := by
    constructor
    · intro v w
      change (Y w v : ℂ) = -(Y v w : ℂ)
      exact_mod_cast hYskew v w
    · intro v w
      change (Y v w : ℂ) = 0 ∨ (Y v w : ℂ) = 1 ∨ (Y v w : ℂ) = -1
      exact_mod_cast adjacency_signed (square B) v w
  have hGraph : D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization.support (asComplex Y) hY = support Y hYskew := by
    ext v w
    change (Y v w : ℂ) ≠ 0 ↔ Y v w ≠ 0
    exact_mod_cast (Iff.rfl : Y v w ≠ 0 ↔ Y v w ≠ 0)
  exact ⟨VertexOf B M, inferInstance, Classical.decEq _, asComplex Y, hY,
    ⟨liftMark B M, liftMark_injective⟩, scale (square B) (markedDiagonal M),
    hGraph.symm ▸ liftAdjacency_connected hskew (hsupport ▸ hConn) hM,
    scale_ge_two _ _, lift_marked_amplitude hskew, lift_transfer_iff hskew⟩

end WeightedDynamics

end

end D5.S3.Quantum.Dynamics.SongRealization.WeightedSelection
