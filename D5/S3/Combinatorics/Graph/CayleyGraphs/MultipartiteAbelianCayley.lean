/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/MultipartiteAbelianCayley
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The least abelian Cayley host order of a complete multipartite graph. -/

import D5.S3.Combinatorics.Graph.Products.CayleyIndependence
import Mathlib.Data.ZMod.Basic

/-!
A solution to the induced abelian Cayley host question posed by Fokam Souop and Bitjoka in Remark 12.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley

open SimpleGraph

universe u

/-- The size of a largest part. -/
def maxPartSize {k : ℕ} (a : Fin k → ℕ) : ℕ := Finset.univ.sup a

private theorem host_lower_bound {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i)
    (m : Fin k) {A : Type u} [Fintype A] [AddCommGroup A] {S : Set A}
    (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S)
    (f : completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S) :
    k * a m ≤ Fintype.card A := by
  let pick (j : Fin k) : Σ i, Fin (a i) := ⟨j, ⟨0, ha j⟩⟩
  let largest (r : Fin (a m)) : Σ i, Fin (a i) := ⟨m, r⟩
  let sum (p : Fin k × Fin (a m)) : A := f (largest p.2) + f (pick p.1)
  have hinj : Function.Injective sum := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ h
    change f (largest r) + f (pick j) = f (largest r') + f (pick j') at h
    have hj : j = j' := by
      by_contra hne
      have hclique : (addCayley S).Adj (f (pick j)) (f (pick j')) :=
        f.map_adj_iff.mpr hne
      have hdiff : f (pick j') - f (pick j) = f (largest r) - f (largest r') := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (f (pick j'))]
        exact h.symm
      have hmem := (CayleySquare.cayley_adj_iff S hzero hneg _ _).mp hclique
      have hind := (CayleySquare.cayley_adj_iff S hzero hneg _ _).mpr (hdiff ▸ hmem)
      exact (f.map_adj_iff.mp hind) rfl
    subst j'
    have hr : largest r = largest r' := f.injective (add_right_cancel h)
    exact congrArg (Prod.mk j) (eq_of_heq (Sigma.mk.inj_iff.mp hr).2)
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective sum hinj

private theorem cyclic_embedding {k M : ℕ} {a : Fin k → ℕ} (hk : 0 < k)
    (hM : ∀ i, a i ≤ M) :
    ∃ S : Set (ZMod (k * M)), 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      Nonempty (completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S) := by
  let reduce : ZMod (k * M) →+* ZMod k := ZMod.castHom (dvd_mul_right k M) (ZMod k)
  let S : Set (ZMod (k * M)) := {x | reduce x ≠ 0}
  have hzero : 0 ∉ S := by simp [S]
  have hneg : ∀ s ∈ S, -s ∈ S := by simp [S]
  let code (x : Σ i, Fin (a i)) : ℕ := x.1.val + k * x.2.val
  let f (x : Σ i, Fin (a i)) : ZMod (k * M) := code x
  have code_lt (x : Σ i, Fin (a i)) : code x < k * M := by
    calc
      code x < k + k * x.2.val := Nat.add_lt_add_right x.1.isLt _
      _ = k * (x.2.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ k * M := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (x.2.isLt.trans_le (hM x.1)))
  have reduce_f (x : Σ i, Fin (a i)) : reduce (f x) = (x.1.val : ZMod k) := by
    simp [f, code]
  refine ⟨S, hzero, hneg, ⟨⟨⟨f, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨i, r⟩ ⟨j, s⟩ h
    have hcode : code ⟨i, r⟩ = code ⟨j, s⟩ := by
      simpa only [f, ZMod.val_natCast_of_lt (code_lt _)] using
        congrArg (ZMod.val (n := k * M)) h
    have hi : i = j := by
      apply Fin.ext
      simpa [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
        using congrArg (· % k) hcode
    subst j
    have hrs : r.val = s.val :=
      (Nat.mul_left_cancel_iff hk).mp (Nat.add_left_cancel hcode)
    rw [Fin.ext hrs]
  · intro x y
    rw [CayleySquare.cayley_adj_iff S hzero hneg]
    change reduce (f y - f x) ≠ 0 ↔ x.1 ≠ y.1
    rw [map_sub, reduce_f, reduce_f, sub_ne_zero]
    constructor
    · exact fun h hxy => h (congrArg (fun i : Fin k => (i.val : ZMod k)) hxy.symm)
    · intro h he
      apply h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt x.1.isLt, ZMod.val_natCast_of_lt y.1.isLt] using
        congrArg (ZMod.val (n := k)) he.symm

/-- A cyclic host attains the universal lower bound for all positive part sizes. -/
theorem result {k : ℕ} (a : Fin k → ℕ) (hk : 0 < k) (ha : ∀ i, 0 < a i) :
    Nat.card (ZMod (k * maxPartSize a)) = k * maxPartSize a ∧
    (∃ S : Set (ZMod (k * maxPartSize a)), 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧
      Nonempty (completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S)) ∧
    (∀ (A : Type u) [Fintype A] [AddCommGroup A] (S : Set A),
      0 ∉ S → (∀ s ∈ S, -s ∈ S) →
      (completeMultipartiteGraph (fun i => Fin (a i)) ↪g addCayley S) →
      k * maxPartSize a ≤ Fintype.card A) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup Finset.univ hne a
  have hM : 0 < maxPartSize a := by simpa only [maxPartSize, hm] using ha m
  have : NeZero (k * maxPartSize a) := ⟨(Nat.mul_pos hk hM).ne'⟩
  refine ⟨Nat.card_eq_fintype_card.trans (ZMod.card _), cyclic_embedding hk
    (fun i => Finset.le_sup (Finset.mem_univ i)), ?_⟩
  intro A _ _ S hzero hneg f
  rw [maxPartSize, hm]
  exact host_lower_bound ha m hzero hneg f

end D5.S3.Combinatorics.Graph.CayleyGraphs.MultipartiteAbelianCayley
