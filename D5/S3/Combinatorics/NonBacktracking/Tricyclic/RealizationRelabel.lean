/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subdivision isomorphisms from endpoint and length transport. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Realization
import Mathlib.Data.Fin.Rev
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Classification

/-! Relabeling edges acts on their disjoint interiors, with reversal of positions
when the chosen endpoint order is reversed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

variable {c d : Core} {x : Edge c → ℕ} {y : Edge d → ℕ}

/-- An endpoint and edge relabeling induces a bijection of branch and interior
vertices. Each flipped strand reverses its interior positions. -/
def relabeledVertices (τ : Branch c ≃ Branch d) (σ : Edge c ≃ Edge d)
    (hlen : ∀ e, y (σ e) = x e) (flip : Edge c → Bool) :
    RealizedVertex c x ≃ RealizedVertex d y :=
  Equiv.sumCongr τ (Equiv.sigmaCongr σ fun e =>
    (if flip e then Fin.revPerm else Equiv.refl _).trans
      (finCongr (congrArg (· - 1) (hlen e).symm)))

private theorem relabeled_point (hx : AdmissibleLengths c x)
    (τ : Branch c ≃ Branch d) (σ : Edge c ≃ Edge d)
    (hlen : ∀ e, y (σ e) = x e) (flip : Edge c → Bool)
    (hL : ∀ e, τ (leftBranch c e) =
      if flip e then rightBranch d (σ e) else leftBranch d (σ e))
    (hR : ∀ e, τ (rightBranch c e) =
      if flip e then leftBranch d (σ e) else rightBranch d (σ e))
    (e : Edge c) (k : ℕ) (hk : k ≤ x e) :
    relabeledVertices τ σ hlen flip (strandVertex c x e k) =
      strandVertex d y (σ e) (if flip e then x e - k else k) := by
  have hp := hx.1 e
  by_cases hflip : flip e = true
  · simp only [hflip, ite_true]
    by_cases h0 : k = 0
    · subst k
      simp [strandVertex, relabeledVertices, hL, hflip, hlen, show x e ≠ 0 by omega]
    by_cases hlast : k = x e
    · subst k
      simp [strandVertex, relabeledVertices, hR, hflip, show x e ≠ 0 by omega]
    have hi : k < x e := by omega
    have hi' : x e - k < y (σ e) := by rw [hlen]; omega
    have hn : x e - k ≠ 0 := by omega
    simp only [strandVertex, h0, hi, hn, hi', dite_false, dite_true]
    simp [relabeledVertices, Equiv.sigmaCongr, Equiv.sigmaCongrRight,
      Equiv.sigmaCongrLeft, hflip, Fin.rev, finCongr]
    omega
  · simp only [hflip]
    by_cases h0 : k = 0
    · subst k
      simp [strandVertex, relabeledVertices, hL, hflip]
    by_cases hi : k < x e
    · have hi' : k < y (σ e) := by rwa [hlen]
      simp [strandVertex, h0, hi, hi', relabeledVertices, Equiv.sigmaCongr,
        Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft, hflip, finCongr]
    · have hi' : ¬ k < y (σ e) := by rwa [hlen]
      simp [strandVertex, h0, hi, hi', relabeledVertices, hR, hflip]

/-- A branch and edge equivalence preserving lengths and the unordered endpoint
pairs induces an isomorphism of the finite simple subdivisions. -/
def realizationIso (hx : AdmissibleLengths c x) (hy : AdmissibleLengths d y)
    (τ : Branch c ≃ Branch d) (σ : Edge c ≃ Edge d)
    (hlen : ∀ e, y (σ e) = x e) (flip : Edge c → Bool)
    (hL : ∀ e, τ (leftBranch c e) =
      if flip e then rightBranch d (σ e) else leftBranch d (σ e))
    (hR : ∀ e, τ (rightBranch c e) =
      if flip e then leftBranch d (σ e) else rightBranch d (σ e)) :
    realization c x hx ≃g realization d y hy where
  toEquiv := relabeledVertices τ σ hlen flip
  map_rel_iff' := by
    let φ := relabeledVertices τ σ hlen flip
    have hpoint := relabeled_point hx τ σ hlen flip hL hR
    intro u v
    change (realization d y hy).Adj (φ u) (φ v) ↔ (realization c x hx).Adj u v
    constructor
    · rintro ⟨f, k, h⟩
      obtain ⟨e, rfl⟩ := σ.surjective f
      have hk : k.val < x e := by simpa [hlen] using k.isLt
      by_cases hflip : flip e = true
      · let l : Fin (x e) := ⟨x e - (k.val+1), by omega⟩
        have h₀ : φ (strandVertex c x e l.val) = strandVertex d y (σ e) (k.val+1) := by
          rw [hpoint e l.val (by exact l.isLt.le)]
          simp only [hflip, ite_true]
          congr 1
          dsimp [l]
          omega
        have h₁ : φ (strandVertex c x e (l.val+1)) = strandVertex d y (σ e) k.val := by
          rw [hpoint e (l.val+1) (by have := l.isLt; omega)]
          simp only [hflip, ite_true]
          congr 1
          dsimp [l]
          omega
        rcases h with h | h
        · exact ⟨e, l, Or.inr ⟨φ.injective (h.2.trans h₀.symm), φ.injective (h.1.trans h₁.symm)⟩⟩
        · exact ⟨e, l, Or.inl ⟨φ.injective (h.2.trans h₀.symm), φ.injective (h.1.trans h₁.symm)⟩⟩
      · let l : Fin (x e) := ⟨k.val, hk⟩
        have h₀ : φ (strandVertex c x e l.val) = strandVertex d y (σ e) k.val := by
          rw [hpoint e l.val l.isLt.le]
          simp [hflip, l]
        have h₁ : φ (strandVertex c x e (l.val+1)) =
            strandVertex d y (σ e) (k.val+1) := by
          rw [hpoint e (l.val+1) (by have := l.isLt; omega)]
          simp [hflip, l]
        rcases h with h | h
        · exact ⟨e, l, Or.inl ⟨φ.injective (h.1.trans h₀.symm), φ.injective (h.2.trans h₁.symm)⟩⟩
        · exact ⟨e, l, Or.inr ⟨φ.injective (h.1.trans h₀.symm), φ.injective (h.2.trans h₁.symm)⟩⟩
    · rintro ⟨e, k, h⟩
      have hk := k.isLt
      by_cases hflip : flip e = true
      · let l : Fin (y (σ e)) := ⟨x e - (k.val+1), by rw [hlen]; omega⟩
        have h₀ : φ (strandVertex c x e k.val) =
            strandVertex d y (σ e) (l.val+1) := by
          rw [hpoint e k.val hk.le]
          simp only [hflip, ite_true]
          congr 1
          dsimp [l]
          omega
        have h₁ : φ (strandVertex c x e (k.val+1)) =
            strandVertex d y (σ e) l.val := by
          rw [hpoint e (k.val+1) (by omega)]
          simp [hflip, l]
        rcases h with h | h
        · exact ⟨σ e, l, Or.inr ⟨(congrArg φ h.2).trans h₁, (congrArg φ h.1).trans h₀⟩⟩
        · exact ⟨σ e, l, Or.inl ⟨(congrArg φ h.2).trans h₁, (congrArg φ h.1).trans h₀⟩⟩
      · let l : Fin (y (σ e)) := ⟨k.val, by rwa [hlen]⟩
        have h₀ : φ (strandVertex c x e k.val) =
            strandVertex d y (σ e) l.val := by
          rw [hpoint e k.val hk.le]
          simp [hflip, l]
        have h₁ : φ (strandVertex c x e (k.val+1)) =
            strandVertex d y (σ e) (l.val+1) := by
          rw [hpoint e (k.val+1) (by omega)]
          simp [hflip, l]
        rcases h with h | h
        · exact ⟨σ e, l, Or.inl ⟨(congrArg φ h.1).trans h₀, (congrArg φ h.2).trans h₁⟩⟩
        · exact ⟨σ e, l, Or.inr ⟨(congrArg φ h.1).trans h₀, (congrArg φ h.2).trans h₁⟩⟩

/-- Parallel-edge relabeling preserves the simplicity conditions. -/
theorem relabel_admissible (hx : AdmissibleLengths c x) (σ : Equiv.Perm (Edge c))
    (hσ : ∀ e, ends c (σ e) = ends c e) : AdmissibleLengths c (x ∘ σ) := by
  refine ⟨fun e => hx.1 (σ e), fun e he => hx.2.1 (σ e) ?_,
    fun e f hef h1 h2 => σ.injective (hx.2.2 _ _ ?_ h1 h2)⟩
  · rw [hσ, he]
  · rw [hσ, hσ, hef]

/-- Moving a unit edge to the first slot of a parallel class preserves the graph. -/
def parallelRealizationIso (hx : AdmissibleLengths c x) (σ : Equiv.Perm (Edge c))
    (hσ : ∀ e, ends c (σ e) = ends c e) :
    realization c (x ∘ σ) (relabel_admissible hx σ hσ) ≃g realization c x hx :=
  realizationIso (relabel_admissible hx σ hσ) hx (Equiv.refl _) σ
    (fun _ => rfl) (fun _ => false)
    (fun e => Subtype.ext (congrArg Prod.fst (hσ e).symm))
    (fun e => Subtype.ext (congrArg Prod.snd (hσ e).symm))

/-- The normalized length tuple of a simple subdivision has an isomorphic graph
and retains the certified total and numerator. -/
theorem normalize_realization (hx : AdmissibleLengths c x) :
    ∃ σ : Equiv.Perm (Edge c), ∃ hσ : ∀ e, ends c (σ e) = ends c e,
      (∀ e, base c e ≤ x (σ e)) ∧
      total c (x ∘ σ) = total c x ∧ lengthValue c (x ∘ σ) = lengthValue c x ∧
      Nonempty (realization c (x ∘ σ) (relabel_admissible hx σ hσ) ≃g realization c x hx) := by
  obtain ⟨σ, hσ, hbase, ht, hv⟩ := normalize_lengths c x hx
  exact ⟨σ, hσ, hbase, ht, hv, ⟨parallelRealizationIso hx σ hσ⟩⟩


private theorem fiber_card_ofFn {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (v : α) :
    Fintype.card {i : Fin n // f i = v} = (List.ofFn f).count v := by
  classical
  rw [Fintype.card_subtype, ← Multiset.coe_count, ← Fin.univ_val_map,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  unfold Finset.card
  rw [Finset.filter_val]
  congr 1
  ext i
  simp [eq_comm]

/-- A multiset equality of endpoint lists can be lifted to a bijection of edge
indices, so every occurrence of a parallel edge retains its own label. -/
theorem endpoint_index_equiv {α : Type*} [DecidableEq α] {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Fin m ≃ Fin n, ∀ e, g (σ e) = f e := by
  classical
  let E (v : α) : {i : Fin m // f i = v} ≃ {j : Fin n // g j = v} :=
    Fintype.equivOfCardEq (by rw [fiber_card_ofFn, fiber_card_ofFn, h.count_eq v])
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

/-- The finite classification can return an actual edge-index equivalence in
addition to the vertex permutation, with canonically ordered endpoint labels. -/
theorem classified_edge_equiv (v : Fin 4) {n : ℕ} (es : Fin n → Fin 4 × Fin 4)
    (hordered : ∀ e, (es e).1 ≤ (es e).2) (hm : n = v.val + 3)
    (h : coreConditions v (List.ofFn es) = true) :
    ∃ c : Core, ∃ τ : Equiv.Perm (Fin 4), ∃ σ : Edge c ≃ Fin n,
      ∀ e, es (σ e) = relabelEdge τ (ends c e) := by
  obtain ⟨c, τ, hc⟩ := classified_endpoints v (List.ofFn es)
    (by intro p hp; obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hp; exact hordered e)
    (by simpa using hm) h
  have hlist : (endpoints c).toList = List.ofFn (ends c) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [ends]
  rw [hlist, List.map_ofFn] at hc
  obtain ⟨σ, hσ⟩ := endpoint_index_equiv (relabelEdge τ ∘ ends c) es hc
  exact ⟨c, τ, σ, hσ⟩

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
