/- GID: D5/S3/Combinatorics/Hypermatrix/HyperrookRecognition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hypermatrix/HyperrookRecognition
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Logic.Relation]
   utility: none
   digest: Recognize the simultaneous permutation orbit of two binary faces. -/

/-
result
proof_shape: content
escape_witness: The unique omitted front row gives one component under
  acyclicity. The component enumeration recovers a bijection of the original
  column labels. The signed transpose kernel is linearly equivalent to the
  functions on the actual row components.
admission_basis: open-problem-resolution (#35380, Proved)
Direct frozen dependencies:
- D5/S3/Combinatorics/Graph/LinearForests/DirectedForestCompletion
  sha256:adb1029d8581e341617a55f8ec299743f265ce29b80557c9fa89e00c193f98cd
- D5/S3/Combinatorics/Graph/LinearForests/DirectedForestPathOrder
  sha256:bf77cd8b966db22d542a0a49adabcecce29ed191bf139518c9465306173f3f75
-/

import D5.S3.Combinatorics.Graph.LinearForests.DirectedForestPathOrder
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition

open scoped BigOperators Matrix
open Relation
open D5.S3.Combinatorics.Graph.LinearForests.DirectedForestCompletion
open D5.S3.Combinatorics.Graph.LinearForests.DirectedForestPathOrder

variable {k : ℕ}

/-- The two binary slices in their original order. -/
abbrev BinaryFaces (k : ℕ) :=
  Matrix (Fin (k + 1)) (Fin k) Bool × Matrix (Fin (k + 1)) (Fin k) Bool

/-- Same row and column permutations on both standard slices. -/
private def InOrbit (T : BinaryFaces k) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (k + 1))) (τ : Equiv.Perm (Fin k)),
    (∀ r j, T.1 r j = decide (r = σ (τ.symm j).castSucc)) ∧
    (∀ r j, T.2 r j = decide (r = σ (τ.symm j).succ))

/-- Exactly one occupied entry in each column, at most one in each row. -/
def Occupied (A : Matrix (Fin (k + 1)) (Fin k) Bool) : Prop :=
  (∀ j, ∃! r, A r j = true) ∧
  ∀ r i j, A r i = true → A r j = true → i = j

/-- The arc from the front cell to the back cell in one and the same column. -/
def Edge (T : BinaryFaces k) (r s : Fin (k + 1)) : Prop :=
  ∃ j, T.1 r j = true ∧ T.2 s j = true

/-- Consecutive rows of a spanning path, with its ordering of the column labels. -/
def LabeledPath (T : BinaryFaces k) : Prop :=
  ∃ (rows : Fin (k + 1) ≃ Fin (k + 1)) (labels : Fin k ≃ Fin k),
    ∀ j, T.1 (rows j.castSucc) (labels j) = true ∧
      T.2 (rows j.succ) (labels j) = true

/-- Interpret occupied entries as one and unoccupied entries as zero. -/
def FaceMatrix (F : Type*) [Zero F] [One F]
    (A : Matrix (Fin (k + 1)) (Fin k) Bool) : Matrix (Fin (k + 1)) (Fin k) F :=
  fun r j => if A r j then 1 else 0

/-- The permutation matrix that sends the basis vector at `j` to the one at `σ j`. -/
def PermutationMatrix {n : ℕ} (F : Type*) [Zero F] [One F] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) F :=
  σ.symm.toPEquiv.toMatrix

/-- The two standard faces have their 1s in rows `j` and `j+1` respectively. -/
def StandardFaces (F : Type*) [Zero F] [One F] (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) F × Matrix (Fin (k + 1)) (Fin k) F :=
  (fun r j => if r = j.castSucc then 1 else 0,
    fun r j => if r = j.succ then 1 else 0)

/-- The matrix action on each of the two faces uses the same two permutations. -/
def MatrixOrbit (F : Type*) [Field F] (T : BinaryFaces k) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (k + 1))) (τ : Equiv.Perm (Fin k)),
    FaceMatrix F T.1 =
      PermutationMatrix F σ * (StandardFaces F k).1 * (PermutationMatrix F τ)ᵀ ∧
    FaceMatrix F T.2 =
      PermutationMatrix F σ * (StandardFaces F k).2 * (PermutationMatrix F τ)ᵀ

private theorem matrix_orbit_iff (F : Type*) [Field F] (T : BinaryFaces k) :
    MatrixOrbit F T ↔ InOrbit T := by
  have haction (σ : Equiv.Perm (Fin (k + 1))) (τ : Equiv.Perm (Fin k))
      (M : Matrix (Fin (k + 1)) (Fin k) F) :
      PermutationMatrix F σ * M * (PermutationMatrix F τ)ᵀ =
        M.submatrix σ.symm τ.symm := by
    rw [PermutationMatrix, PermutationMatrix, ← PEquiv.toMatrix_symm,
      ← Equiv.toPEquiv_symm, Equiv.symm_symm, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hface (A : Matrix (Fin (k + 1)) (Fin k) Bool) (f : Fin k → Fin (k + 1))
      (σ : Equiv.Perm (Fin (k + 1))) (τ : Equiv.Perm (Fin k)) :
      FaceMatrix F A =
        PermutationMatrix F σ * (Matrix.of fun r j => if r = f j then (1 : F) else 0) *
          (PermutationMatrix F τ)ᵀ ↔
        ∀ r j, A r j = decide (r = σ (f (τ.symm j))) := by
    rw [haction, ← Matrix.ext_iff]
    constructor <;> intro h r j <;> specialize h r j <;>
      by_cases hr : r = σ (f (τ.symm j)) <;> cases hA : A r j <;>
        simp_all [FaceMatrix, Matrix.submatrix_apply, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨σ, τ, hA, hB⟩
    exact ⟨σ, τ, (hface _ Fin.castSucc σ τ).1 hA, (hface _ Fin.succ σ τ).1 hB⟩
  · rintro ⟨σ, τ, hA, hB⟩
    exact ⟨σ, τ, (hface _ Fin.castSucc σ τ).2 hA, (hface _ Fin.succ σ τ).2 hB⟩

private theorem occupied_iff_embedding (A : Matrix (Fin (k + 1)) (Fin k) Bool) :
    Occupied A ↔ ∃ a : Fin k ↪ Fin (k + 1), ∀ r j, A r j = decide (r = a j) := by
  classical
  constructor
  · intro h
    choose a ha hua using h.1
    refine ⟨⟨a, fun i j hij => h.2 (a i) i j (ha i) (by simpa only [hij] using ha j)⟩, ?_⟩
    intro r j
    change A r j = decide (r = a j)
    by_cases hr : r = a j
    · simpa [hr] using ha j
    · rw [decide_eq_false_iff_not.mpr hr]
      exact Bool.eq_false_iff.mpr (fun h => hr (hua j r h))
  · rintro ⟨a, ha⟩
    constructor
    · intro j
      refine ⟨a j, by simp [ha], ?_⟩
      intro r hr
      simpa [ha] using hr
    · intro r i j hi hj
      have hi' : r = a i := by simpa [ha] using hi
      have hj' : r = a j := by simpa [ha] using hj
      exact a.injective (hi'.symm.trans hj')

private theorem orbit_iff_path (T : BinaryFaces k) :
    InOrbit T ↔ Occupied T.1 ∧ Occupied T.2 ∧ LabeledPath T := by
  classical
  constructor
  · rintro ⟨σ, τ, hA, hB⟩
    refine ⟨(occupied_iff_embedding _).2 ⟨⟨_, fun i j hij =>
        τ.symm.injective (Fin.castSucc_injective _ (σ.injective hij))⟩, hA⟩,
      (occupied_iff_embedding _).2 ⟨⟨_, fun i j hij =>
        τ.symm.injective (Fin.succ_injective _ (σ.injective hij))⟩, hB⟩,
      σ, τ, fun j => ?_⟩
    simp [hA, hB]
  · rintro ⟨hA, hB, rows, labels, hpath⟩
    obtain ⟨a, ha⟩ := (occupied_iff_embedding _).1 hA
    obtain ⟨b, hb⟩ := (occupied_iff_embedding _).1 hB
    refine ⟨rows, labels, ?_, ?_⟩
    · intro r j
      have h : rows (labels.symm j).castSucc = a j := by
        simpa [ha] using (hpath (labels.symm j)).1
      simpa [h] using ha r j
    · intro r j
      have h : rows (labels.symm j).succ = b j := by
        simpa [hb] using (hpath (labels.symm j)).2
      simpa [h] using hb r j

private theorem edge_iff {T : BinaryFaces k} {a b : Fin k ↪ Fin (k + 1)}
    (ha : ∀ r j, T.1 r j = decide (r = a j))
    (hb : ∀ r j, T.2 r j = decide (r = b j)) (r s : Fin (k + 1)) :
    Edge T r s ↔ ∃ j, r = a j ∧ s = b j := by
  simp [Edge, ha, hb]

private theorem unique_tail {T : BinaryFaces k} {a : Fin k ↪ Fin (k + 1)}
    (ha : ∀ r j, T.1 r j = decide (r = a j)) (hb : Occupied T.2) :
    Nat.card (Tail (Edge T)) = 1 := by
  classical
  have he (r : Fin (k + 1)) : (∃ s, Edge T r s) ↔ r ∈ Set.range a := by
    constructor
    · rintro ⟨s, j, hj, _⟩
      exact ⟨j, by simpa [ha, eq_comm] using hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨s, hs, _⟩ := hb.1 j
      exact ⟨s, j, by simp [ha], hs⟩
  let e : Tail (Edge T) ≃ ↥(Set.range a)ᶜ :=
    Equiv.subtypeEquivRight (fun r => not_congr (he r))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Fintype.card_range a]
  simp

private theorem edge_rightUnique (T : BinaryFaces k)
    (hA : Occupied T.1) (hB : Occupied T.2) : Relator.RightUnique (Edge T) := by
  intro r s t hrs hrt
  obtain ⟨i, hri, hsi⟩ := hrs
  obtain ⟨j, hrj, htj⟩ := hrt
  have hij := hA.2 r i j hri hrj
  subst j
  exact (hB.1 i).unique hsi htj

private theorem edge_leftUnique (T : BinaryFaces k)
    (hA : Occupied T.1) (hB : Occupied T.2) : Relator.LeftUnique (Edge T) := by
  intro r s t hrt hst
  obtain ⟨i, hri, hti⟩ := hrt
  obtain ⟨j, hsj, htj⟩ := hst
  have hij := hB.2 t i j hti htj
  subst j
  exact (hA.1 i).unique hri hsj

private theorem component_of_acyclic (T : BinaryFaces k)
    (hA : Occupied T.1) (hB : Occupied T.2) (hacyclic : ∀ r, ¬ TransGen (Edge T) r r) :
    Nat.card (Component (Edge T)) = 1 := by
  obtain ⟨a, ha⟩ := (occupied_iff_embedding _).1 hA
  obtain ⟨q, _, _, _, _, _⟩ :=
    full_cycle_completion_equiv (Edge T) (edge_rightUnique T hA hB) (edge_leftUnique T hA hB) hacyclic
  exact (Nat.card_congr q).trans (unique_tail ha hB)

private theorem path_of_acyclic (T : BinaryFaces k) (hA : Occupied T.1) (hB : Occupied T.2)
    (hacyclic : ∀ r, ¬ TransGen (Edge T) r r) : LabeledPath T := by
  classical
  have hout := edge_rightUnique T hA hB
  have hin := edge_leftUnique T hA hB
  have hcard := component_of_acyclic T hA hB hacyclic
  have : Subsingleton (Component (Edge T)) := (Nat.card_eq_one_iff_unique.mp hcard).1
  let C : Component (Edge T) := Quotient.mk _ (0 : Fin (k + 1))
  let e : ComponentFiber (Edge T) C ≃ Fin (k + 1) :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  have hc : Nat.card (ComponentFiber (Edge T) C) = k + 1 := Nat.card_eq_of_equiv_fin e
  obtain ⟨p, hp, _⟩ := component_path_order (Edge T) hout hin hacyclic C
  let idx : Fin (k + 1) ≃ Fin (Nat.card (ComponentFiber (Edge T) C)) := finCongr hc.symm
  let rows : Fin (k + 1) ≃ Fin (k + 1) := idx.trans (p.trans e)
  have he (j : Fin k) : Edge T (rows j.castSucc) (rows j.succ) := by
    apply (hp (idx j.castSucc) (idx j.succ)).2
    rfl
  choose label hl using he
  have hi : Function.Injective label := by
    intro i j hij
    apply Fin.castSucc_injective k
    apply rows.injective
    exact (hA.1 (label j)).unique (by simpa [hij] using (hl i).1) (hl j).1
  exact ⟨rows, Equiv.ofBijective label ⟨hi, Finite.injective_iff_surjective.mp hi⟩, hl⟩

private theorem acyclic_of_orbit (T : BinaryFaces k) (h : InOrbit T) :
    ∀ r, ¬ TransGen (Edge T) r r := by
  obtain ⟨σ, τ, hA, hB⟩ := h
  have hlt {r s : Fin (k + 1)} (hrs : Edge T r s) : σ.symm r < σ.symm s := by
    obtain ⟨j, hj, hj'⟩ := hrs
    have he : r = σ (τ.symm j).castSucc := by simpa [hA] using hj
    have he' : s = σ (τ.symm j).succ := by simpa [hB] using hj'
    rw [he, he', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Fin.castSucc_lt_succ
  have hmono {r s : Fin (k + 1)} (hrs : TransGen (Edge T) r s) : σ.symm r < σ.symm s := by
    induction hrs with
    | single h => exact hlt h
    | tail _ h ih => exact ih.trans (hlt h)
  exact fun r h => (lt_irrefl (σ.symm r)) (hmono h)

/-- The paper's simultaneous orbit is exactly the occupied, acyclic pair of faces,
equivalently the occupied pair whose labeled row arcs form a spanning directed path. -/
private theorem hyperrook_path_recognition (T : BinaryFaces k) :
    (InOrbit T ↔ Occupied T.1 ∧ Occupied T.2 ∧ ∀ r, ¬ TransGen (Edge T) r r) ∧
    (InOrbit T ↔ Occupied T.1 ∧ Occupied T.2 ∧ LabeledPath T) := by
  refine ⟨⟨fun h => ?_, ?_⟩, orbit_iff_path T⟩
  · obtain ⟨hA, hB, _⟩ := (orbit_iff_path T).1 h
    exact ⟨hA, hB, acyclic_of_orbit T h⟩
  · rintro ⟨hA, hB, hac⟩
    exact (orbit_iff_path T).2 ⟨hA, hB, path_of_acyclic T hA hB hac⟩

private theorem acyclic_of_single_component (T : BinaryFaces k)
    (hA : Occupied T.1) (hB : Occupied T.2) (hcard : Nat.card (Component (Edge T)) = 1) :
    ∀ r, ¬ TransGen (Edge T) r r := by
  intro r hr
  obtain ⟨s, hrs, hsr⟩ := TransGen.head'_iff.mp hr
  have hmove {x y} (hxy : Edge T x y) :
      ReflTransGen (Edge T) x r ↔ ReflTransGen (Edge T) y r := by
    refine ⟨fun hx => ?_, fun hy => ReflTransGen.head hxy hy⟩
    rcases hx.cases_head with heq | ⟨z, hxz, hzr⟩
    · subst x
      simpa [edge_rightUnique T hA hB hxy hrs] using hsr
    · simpa [edge_rightUnique T hA hB hxy hxz] using hzr
  obtain ⟨a, ha⟩ := (occupied_iff_embedding _).1 hA
  have htail : Nonempty (Tail (Edge T)) :=
    Finite.card_pos_iff.mp (by rw [unique_tail ha hB]; decide)
  obtain ⟨t⟩ := htail
  have : Subsingleton (Component (Edge T)) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have he : EqvGen (Edge T) r t.1 := Quotient.exact
    (Subsingleton.elim (Quotient.mk (EqvGen.setoid (Edge T)) r) (Quotient.mk _ t.1))
  have hcomponent {x y : Fin (k + 1)} (h : EqvGen (Edge T) x y) :
      ReflTransGen (Edge T) x r ↔ ReflTransGen (Edge T) y r := by
    induction h with
    | rel _ _ h => exact hmove h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases ((hcomponent he).mp .refl).cases_head with ht | ⟨z, htz, _⟩
  · exact t.2 ⟨s, ht.symm ▸ hrs⟩
  · exact t.2 ⟨z, htz⟩

private theorem difference_transpose_apply (F : Type*) [Field F] {T : BinaryFaces k}
    {a b : Fin k ↪ Fin (k + 1)}
    (ha : ∀ r j, T.1 r j = decide (r = a j))
    (hb : ∀ r j, T.2 r j = decide (r = b j)) (x : Fin (k + 1) → F) (j : Fin k) :
    (FaceMatrix F T.1 - FaceMatrix F T.2)ᵀ.mulVecLin x j = x (a j) - x (b j) := by
  rw [Matrix.mulVecLin_apply, Matrix.transpose_sub, Matrix.sub_mulVec]
  change (∑ r, (if T.1 r j then 1 else 0) * x r) -
    (∑ r, (if T.2 r j then 1 else 0) * x r) = _
  simp [ha, hb, ite_mul]

private noncomputable def componentKernel (F : Type*) [Field F] {T : BinaryFaces k}
    {a b : Fin k ↪ Fin (k + 1)}
    (ha : ∀ r j, T.1 r j = decide (r = a j))
    (hb : ∀ r j, T.2 r j = decide (r = b j)) :
    (FaceMatrix F T.1 - FaceMatrix F T.2)ᵀ.mulVecLin.ker ≃ₗ[F] (Component (Edge T) → F) := by
  let D := (FaceMatrix F T.1 - FaceMatrix F T.2)ᵀ.mulVecLin
  have hconstant (x : D.ker) (r s : Fin (k + 1)) (h : EqvGen (Edge T) r s) :
      x.1 r = x.1 s := by
    induction h with
    | rel r s h =>
      obtain ⟨j, rfl, rfl⟩ := (edge_iff ha hb r s).1 h
      have hz := congrFun (LinearMap.mem_ker.mp x.2) j
      have hz' : (FaceMatrix F T.1 - FaceMatrix F T.2)ᵀ.mulVecLin x.1 j = 0 := hz
      rw [difference_transpose_apply F ha hb] at hz'
      exact sub_eq_zero.mp hz'
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine
    { toFun := fun x => Quotient.lift x.1 (hconstant x)
      invFun := fun f => ⟨fun r => f (Quotient.mk _ r), ?_⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun f => funext (fun c => Quotient.inductionOn c (fun _ => rfl))
      map_add' := fun x y => funext (fun c => Quotient.inductionOn c (fun _ => rfl))
      map_smul' := fun c x => funext (fun d => Quotient.inductionOn d (fun _ => rfl)) }
  apply LinearMap.mem_ker.mpr
  ext j
  change (FaceMatrix F T.1 - FaceMatrix F T.2)ᵀ.mulVecLin _ j = 0
  rw [difference_transpose_apply F ha hb]
  apply sub_eq_zero.mpr
  exact congrArg f (Quotient.sound (.rel _ _ ((edge_iff ha hb _ _).2 ⟨j, rfl, rfl⟩)))

private theorem rank_iff_acyclic (F : Type*) [Field F] (T : BinaryFaces k)
    (hA : Occupied T.1) (hB : Occupied T.2) :
    (FaceMatrix F T.1 - FaceMatrix F T.2).rank = k ↔ ∀ r, ¬ TransGen (Edge T) r r := by
  classical
  obtain ⟨a, ha⟩ := (occupied_iff_embedding _).1 hA
  obtain ⟨b, hb⟩ := (occupied_iff_embedding _).1 hB
  let D := FaceMatrix F T.1 - FaceMatrix F T.2
  change D.rank = k ↔ _
  let _ : Fintype (Component (Edge T)) := Fintype.ofFinite _
  have hker := (componentKernel F ha hb).finrank_eq
  change Module.finrank F Dᵀ.mulVecLin.ker = Module.finrank F (Component (Edge T) → F) at hker
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card] at hker
  have h := LinearMap.finrank_range_add_finrank_ker Dᵀ.mulVecLin
  change Dᵀ.rank + Module.finrank F Dᵀ.mulVecLin.ker = _ at h
  rw [Matrix.rank_transpose, hker, Module.finrank_pi, Fintype.card_fin] at h
  exact ⟨fun hr => acyclic_of_single_component T hA hB (by omega),
    fun hc => by have := component_of_acyclic T hA hB hc; omega⟩

/-- The simultaneous permutation orbit is recognized by occupancy together with
acyclicity, a labeled spanning directed path, or full rank of the face difference. -/
theorem result (F : Type*) [Field F] (T : BinaryFaces k) :
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧ ∀ r, ¬ TransGen (Edge T) r r) ∧
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧ LabeledPath T) ∧
    (MatrixOrbit F T ↔ Occupied T.1 ∧ Occupied T.2 ∧
      (FaceMatrix F T.1 - FaceMatrix F T.2).rank = k) := by
  rw [matrix_orbit_iff F T]
  obtain ⟨hacyclic, hpath⟩ := hyperrook_path_recognition T
  refine ⟨hacyclic, hpath, ?_⟩
  constructor
  · intro h
    obtain ⟨hA, hB, hc⟩ := hacyclic.mp h
    exact ⟨hA, hB, (rank_iff_acyclic F T hA hB).mpr hc⟩
  · rintro ⟨hA, hB, hr⟩
    exact hacyclic.mpr ⟨hA, hB, (rank_iff_acyclic F T hA hB).mp hr⟩

end D5.S3.Combinatorics.Hypermatrix.HyperrookRecognition
