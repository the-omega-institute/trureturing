/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/PatternIso
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Identifies concentrated attachments with the canonical pattern graph. -/

import Mathlib.Basic.Logic.Lemmas
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentGrow

open SimpleGraph Finset
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (Layer old extendPath tip leafSites pathAndLeaves attachLeaves Pattern)
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath (perm_indices)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

private noncomputable def leafIndex {I T : Type*} [Fintype I] (a : I → ℕ)
    (site : I → T) (q : ℕ) (endSite : T) :
    {e : (Σ i, Fin (a i)) ⊕ Fin q ≃ Fin
      (((∑ i, Multiset.replicate (a i) (site i)) + Multiset.replicate q endSite).toList.length) //
        ∀ l, (((∑ i, Multiset.replicate (a i) (site i)) +
          Multiset.replicate q endSite).toList).get (Fin.rev (e l)) =
            l.elim (fun i => site i.1) (fun _ => endSite)} := by
  classical
  let A := (Σ i, Fin (a i)) ⊕ Fin q
  let f : A → T := fun l => l.elim (fun i => site i.1) (fun _ => endSite)
  let c := Fintype.equivFin A
  let rs := List.ofFn (fun j => f (c.symm j))
  let ts := ((∑ i, Multiset.replicate (a i) (site i)) + Multiset.replicate q endSite).toList
  have h : (rs : Multiset T) = ts := by
    have hs : (rs : Multiset T) = (univ : Finset A).val.map f := by
      rw [← Multiset.map_univ_val_equiv c.symm, Multiset.map_map, Fin.univ_val_map]
      rfl
    rw [hs]
    dsimp only [ts]
    rw [Multiset.coe_toList]
    have hf : (∑ l : A, ({f l} : Multiset T)) = (univ : Finset A).val.map f := by
      rw [Finset.sum_eq_multiset_sum]
      rw [show (univ : Finset A).val.map (fun l => ({f l} : Multiset T)) =
        ((univ : Finset A).val.map f).map (fun t => ({t} : Multiset T)) from
          (Multiset.map_map _ _ _).symm]
      exact Multiset.sum_map_singleton _
    rw [← hf]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [f, Finset.sum_const, Multiset.nsmul_singleton]
  obtain ⟨e, he⟩ := Classical.indefiniteDescription _ (perm_indices (Multiset.coe_eq_coe.mp h))
  let d : Fin (Fintype.card A) ≃ Fin rs.length := finCongr (by simp [rs])
  refine ⟨c.trans (d.trans (e.trans Fin.revPerm)), fun l => ?_⟩
  change ts.get (Fin.rev (Fin.rev (e (d (c l))))) = f l
  rw [Fin.rev_rev, he]
  simp [rs, d]

private def oneSpine {m X : ℕ} :
    (Σ i : Fin (m + 3), Fin ((Fin.cases X (fun _ => 0) i) + 1)) ≃
      Fin (m + 3) ⊕ Fin X where
  toFun := fun ⟨i, k⟩ =>
    Fin.cases (motive := fun i => Fin (Fin.cases X (fun _ => 0) i + 1) → _)
      (Fin.cases (.inl 0) Sum.inr) (fun j _ => .inl j.succ) i k
  invFun := fun
    | .inl i => ⟨i, 0⟩
    | .inr k => ⟨0, k.succ⟩
  left_inv := by
    rintro ⟨i, k⟩
    revert k
    refine Fin.cases ?_ ?_ i
    · intro k
      exact Fin.cases rfl (fun _ => rfl) k
    · intro j k
      change Fin 1 at k
      have h : k = 0 := Subsingleton.elim _ _
      subst k
      rfl
  right_inv := by
    rintro (i | k)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl

private def oneLeaves {m : ℕ} (a : Fin (m + 3) → ℕ) (Q : ℕ) :
    (Σ i : Fin (m + 3), Fin (a i) ⊕ Fin (Fin.cases Q (fun _ => 0) i)) ≃
      (Σ i, Fin (a i)) ⊕ Fin Q :=
  (Equiv.sigmaSumDistrib _ _).trans ((Equiv.refl _).sumCongr {
    toFun := fun ⟨i, k⟩ =>
      Fin.cases (motive := fun i => Fin (Fin.cases Q (fun _ => 0) i) → Fin Q)
        id (fun _ => Fin.elim0) i k
    invFun := fun k => ⟨0, k⟩
    left_inv := by rintro ⟨i, k⟩; exact Fin.cases (fun _ => rfl) (fun _ k => k.elim0) i k
    right_inv := fun _ => rfl })

private theorem cycleBundles_adj_iff {I : Type*} (C : SimpleGraph I) (x p q : I → ℕ)
    (i j : I) (s : BundleVertex (x i) (p i) (q i)) (t : BundleVertex (x j) (p j) (q j)) :
    (cycleBundles C x p q).Adj ⟨i, s⟩ ⟨j, t⟩ ↔
      (∃ h : i = j, (bundleGraph (x j) (p j) (q j)).Adj (h ▸ s) t) ∨
        (s = .inl 0 ∧ t = .inl 0 ∧ C.Adj i j) := by
  constructor
  · rintro (⟨k, u, v, hs, ht, h⟩ | h)
    · cases hs
      cases ht
      exact Or.inl ⟨rfl, h⟩
    · exact Or.inr h
  · rintro (⟨h, hadj⟩ | h)
    · subst j
      exact Or.inl ⟨i, s, t, rfl, rfl, hadj⟩
    · exact Or.inr h

/-- A single cut path with arbitrary leaf bundles in the cycle coordinate system. -/
noncomputable def onePathIso {m X Q : ℕ} (a : Fin (m + 3) → ℕ) :
    cycleBundles (cycleGraph (m + 3)) (Fin.cases X (fun _ => 0)) a
      (Fin.cases Q (fun _ => 0)) ≃g pathAndLeaves (cycleGraph (m + 3)) 0 X a Q := by
  let I := Fin (m + 3)
  let x : I → ℕ := Fin.cases X (fun _ => 0)
  let q : I → ℕ := Fin.cases Q (fun _ => 0)
  let C := cycleGraph (m + 3)
  let rs := leafSites (0 : I) X a Q
  let S : (Σ i : I, Fin (x i + 1)) ≃ Layer I X :=
    oneSpine.trans (layerEquiv I X)
  let l := leafIndex a (old X) Q (tip (0 : I) X)
  let L : (Σ i : I, Fin (a i) ⊕ Fin (q i)) ≃ Fin rs.length :=
    (oneLeaves a Q).trans l.val
  let e := (Equiv.sigmaSumDistrib _ _).trans
    ((S.sumCongr L).trans (layerEquiv (Layer I X) rs.length))
  have hs (i : I) (k : Fin (x i + 1)) :
      e (⟨i, .inl k⟩ : CycleBundleVertex x a q) = old rs.length (S ⟨i, k⟩) :=
    layerEquiv_old _ _
  have hl (i : I) (k : Fin (a i) ⊕ Fin (q i)) :
      e (⟨i, .inr k⟩ : CycleBundleVertex x a q) = fresh (L ⟨i, k⟩) := rfl
  have hzero (i : I) : S ⟨i, 0⟩ = old X i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> exact layerEquiv_old _ _
  have hsucc (k : Fin X) : S ⟨0, k.succ⟩ = fresh k := rfl
  have htip : S ⟨0, Fin.last X⟩ = tip (0 : I) X := by
    cases X with
    | zero => rfl
    | succ n => exact fresh_last n
  have hsite (i : I) (k : Fin (a i) ⊕ Fin (q i)) :
      rs.get (Fin.rev (L ⟨i, k⟩)) = S ⟨i, bundleSite k⟩ := by
    rcases k with k | k
    · exact (l.property (.inl ⟨i, k⟩)).trans (hzero i).symm
    · revert k
      refine Fin.cases (fun k => ?_) (fun _ k => k.elim0) i
      exact (l.property (.inr k)).trans htip.symm
  have hspine (i j : I) (s : Fin (x i + 1)) (t : Fin (x j + 1)) :
      (extendPath C 0 X).Adj (S ⟨i, s⟩) (S ⟨j, t⟩) ↔
        (i = j ∧ (s.val + 1 = t.val ∨ t.val + 1 = s.val)) ∨
          (s = 0 ∧ t = 0 ∧ C.Adj i j) := by
    have core (i j : I) :
        (extendPath C 0 X).Adj (S ⟨i, 0⟩) (S ⟨j, 0⟩) ↔
          (i = j ∧ (0 + 1 = (0 : ℕ) ∨ 0 + 1 = (0 : ℕ))) ∨
            ((0 : Fin (x i + 1)) = 0 ∧ (0 : Fin (x j + 1)) = 0 ∧ C.Adj i j) := by
      rw [hzero, hzero, extendPath_adj_old]
      simp
    have cross (j : I) (s : Fin X) :
        (extendPath C 0 X).Adj (S ⟨0, s.succ⟩) (S ⟨j, 0⟩) ↔
          ((0 : I) = j ∧ (s.val + 1 + 1 = 0 ∨ 0 + 1 = s.val + 1)) ∨
            (s.succ = 0 ∧ (0 : Fin (x j + 1)) = 0 ∧ C.Adj 0 j) := by
      rw [hsucc, hzero, extendPath_adj_fresh_old]
      simp [eq_comm (a := j) (b := 0), and_comm]
    have cross' (i : I) (t : Fin X) :
        (extendPath C 0 X).Adj (S ⟨i, 0⟩) (S ⟨0, t.succ⟩) ↔
          (i = 0 ∧ (0 + 1 = t.val + 1 ∨ t.val + 1 + 1 = 0)) ∨
            ((0 : Fin (x i + 1)) = 0 ∧ t.succ = 0 ∧ C.Adj i 0) := by
      rw [adj_comm, cross]
      simp [eq_comm (a := (0 : I)) (b := i)]
    revert s t
    refine Fin.cases (fun s => ?_) (fun i s => ?_) i
    · refine Fin.cases (fun t => ?_) (fun j t => ?_) j
      · change Fin (X + 1) at s t
        refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
        · exact core 0 0
        · exact cross' 0 t
        · exact cross 0 s
        · rw [hsucc s, hsucc t, extendPath_adj_fresh_fresh]
          change (s.val + 1 = t.val ∨ t.val + 1 = s.val) ↔
            ((0 : I) = 0 ∧ (s.val + 1 + 1 = t.val + 1 ∨ t.val + 1 + 1 = s.val + 1)) ∨
              (s.succ = 0 ∧ t.succ = 0 ∧ C.Adj 0 0)
          simp
      · change Fin 1 at t
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        exact Fin.cases (core 0 j.succ) (cross j.succ) s
    · change Fin 1 at s
      have hi : s = 0 := Subsingleton.elim _ _
      subst s
      refine Fin.cases ?_ (fun j t => ?_) j
      · exact Fin.cases (core i.succ 0) (cross' i.succ)
      · change Fin 1 at t
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        exact core i.succ j.succ
  change _ ≃g attachLeaves (extendPath C 0 X) rs
  refine ⟨e, ?_⟩
  rintro ⟨i, s | s⟩ ⟨j, t | t⟩ <;> rw [cycleBundles_adj_iff]
  · rw [hs, hs, attachLeaves_adj_old]
    rw [hspine]
    apply or_congr
    · constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, pathGraph_adj.mpr h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, pathGraph_adj.mp h⟩
    · simp [C]
  · rw [hs, hl, adj_comm, attachLeaves_adj_fresh_old, hsite]
    simp only [Sum.inr_ne_inl, false_and, and_false, or_false]
    constructor
    · intro h
      have he := S.injective h
      obtain ⟨hij, hk⟩ := Sigma.mk.inj_iff.mp he
      subst j
      exact ⟨rfl, eq_of_heq hk⟩
    · rintro ⟨rfl, h⟩
      exact congrArg (fun k => S ⟨i, k⟩) h
  · rw [hl, hs, attachLeaves_adj_fresh_old, hsite]
    simp only [Sum.inr_ne_inl, false_and, or_false]
    constructor
    · intro h
      have he := S.injective h
      obtain ⟨hji, hk⟩ := Sigma.mk.inj_iff.mp he
      subst j
      exact ⟨rfl, eq_of_heq hk⟩
    · rintro ⟨rfl, h⟩
      exact congrArg (fun k => S ⟨i, k⟩) h.symm
  · rw [hl, hl, iff_false_intro (attachLeaves_not_adj_fresh_fresh _ _ _ _)]
    simp only [Sum.inr_ne_inl, false_and, or_false, false_iff]
    rintro ⟨rfl, h⟩
    exact h

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

/-- Reindex the cycle and each rooted fiber together. -/
private def cycleBundlesCongr {I J : Type*} {C : SimpleGraph I} {D : SimpleGraph J}
    {x p q : I → ℕ} {y a b : J → ℕ} (e : C ≃g D)
    (f : ∀ i, bundleGraph (x i) (p i) (q i) ≃g bundleGraph (y (e i)) (a (e i)) (b (e i)))
    (hf : ∀ i, f i (.inl 0) = .inl 0) :
    cycleBundles C x p q ≃g cycleBundles D y a b := by
  let g : CycleBundleVertex x p q ≃ CycleBundleVertex y a b :=
    Equiv.sigmaCongr e.toEquiv (fun i => (f i).toEquiv)
  refine ⟨g, ?_⟩
  intro v w
  constructor
  · rintro (⟨k, s, t, hs, ht, h⟩ | ⟨hs, ht, h⟩)
    · obtain ⟨i, rfl⟩ := e.surjective k
      have hs' : g ⟨i, (f i).symm s⟩ = ⟨e i, s⟩ := by
        change (⟨e i, f i ((f i).symm s)⟩ : CycleBundleVertex y a b) = _
        simp
      have ht' : g ⟨i, (f i).symm t⟩ = ⟨e i, t⟩ := by
        change (⟨e i, f i ((f i).symm t)⟩ : CycleBundleVertex y a b) = _
        simp
      exact Or.inl ⟨i, _, _, g.injective (hs.trans hs'.symm),
        g.injective (ht.trans ht'.symm), (f i).symm.map_rel_iff.mpr h⟩
    · exact Or.inr ⟨(f v.1).injective (hs.trans (hf v.1).symm),
        (f w.1).injective (ht.trans (hf w.1).symm), e.map_rel_iff.mp h⟩
  · rintro (⟨i, s, t, rfl, rfl, h⟩ | ⟨hs, ht, h⟩)
    · exact Or.inl ⟨e i, f i s, f i t, rfl, rfl, (f i).map_rel_iff.mpr h⟩
    · exact Or.inr ⟨(congrArg (f v.1) hs).trans (hf v.1),
        (congrArg (f w.1) ht).trans (hf w.1), e.map_rel_iff.mpr h⟩

private def cycleRotate {m : ℕ} (r : Fin (m + 3)) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) := by
  refine ⟨Equiv.addRight r, ?_⟩
  intro i j
  change (cycleGraph (m + 3)).Adj (i + r) (j + r) ↔ _
  simp [cycleGraph_adj]

@[simp] private theorem cycleRotate_zero {m : ℕ} (r : Fin (m + 3)) :
    cycleRotate r 0 = r := zero_add r

private def mergeRootLeaves (p q : ℕ) :
    bundleGraph 0 p q ≃g bundleGraph 0 (p + q) 0 := by
  refine ⟨(Equiv.refl (Fin 1)).sumCongr (finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm), ?_⟩
  rintro (s | s) (t | t)
  · rfl
  · change Fin 1 at s
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    cases t with
    | inl t => exact iff_of_true rfl rfl
    | inr t => exact iff_of_true rfl rfl
  · change Fin 1 at t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    cases s with
    | inl s => exact iff_of_true rfl rfl
    | inr s => exact iff_of_true rfl rfl
  · rfl

private def normalizeBundle {X P Q : ℕ} (h : X = 0) :
    {e : bundleGraph X P Q ≃g bundleGraph 0 (P + Q) 0 // e (.inl 0) = .inl 0} := by
  subst X
  exact ⟨mergeRootLeaves P Q, rfl⟩

/-- Put the distinguished attachment at zero and merge the leaf bundles
at every other root. The result keeps the entire adjacency relation. -/
theorem concentrated_pattern_iso {m : ℕ} (x p q : Fin (m + 3) → ℕ)
    (r : Fin (m + 3)) (hx : ∀ i, i ≠ r → x i = 0) :
    ∃ P : Pattern m, P.endLeaves = q r ∧
      Nonempty (cycleBundles (cycleGraph (m + 3)) x p q ≃g
        pathAndLeaves (cycleGraph (m + 3)) 0 (x r) P.atRoot P.endLeaves) := by
  let ρ := cycleRotate r
  let P : Pattern m := ⟨p r, q r, fun i => p (ρ i.succ) + q (ρ i.succ)⟩
  let y : Fin (m + 3) → ℕ := Fin.cases (x r) (fun _ : Fin (m + 2) => 0)
  let b : Fin (m + 3) → ℕ := Fin.cases (q r) (fun _ : Fin (m + 2) => 0)
  have hn (i : Fin (m + 2)) : x (ρ i.succ) = 0 := by
    apply hx
    intro he
    exact Fin.succ_ne_zero i (ρ.injective (he.trans (cycleRotate_zero r).symm))
  let f (i : Fin (m + 3)) :
      {e : bundleGraph (y i) (P.atRoot i) (b i) ≃g
          bundleGraph (x (ρ i)) (p (ρ i)) (q (ρ i)) // e (.inl 0) = .inl 0} := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change {e : bundleGraph (x r) (p r) (q r) ≃g
          bundleGraph (x (ρ 0)) (p (ρ 0)) (q (ρ 0)) // e (.inl 0) = .inl 0}
      rw [show ρ 0 = r from cycleRotate_zero r]
      exact ⟨⟨Equiv.refl _, Iff.rfl⟩, rfl⟩
    · let e := normalizeBundle (P := p (ρ j.succ)) (Q := q (ρ j.succ)) (hn j)
      exact ⟨e.val.symm, e.val.symm_apply_eq.mpr e.property.symm⟩
  let g := cycleBundlesCongr ρ (fun i => (f i).val) (fun i => (f i).property)
  exact ⟨P, rfl, ⟨g.symm.trans (onePathIso P.atRoot)⟩⟩

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
