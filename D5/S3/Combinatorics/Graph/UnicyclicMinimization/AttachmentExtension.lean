/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentExtension
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Identifies a list of cycle attachments under incremental construction. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentCoordinates
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PathBundle

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (Layer old old_injective extendPath attachLeaves tip leafSites)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

private def consEquiv {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) :=
  ((finSuccEquiv n).trans (e.optionCongr)).trans (finSuccEquiv m).symm

theorem perm_indices {A : Type*} {s t : List A} (h : s.Perm t) :
    ∃ e : Fin s.length ≃ Fin t.length, ∀ i, t.get (e i) = s.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨consEquiv e, fun i => Fin.cases (by simp [consEquiv])
      (fun j => by simpa [consEquiv] using he j) i⟩
  | swap a b l =>
    classical
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    refine Fin.cases (by simp [show (0 : Fin (l.length + 1)).succ = 1 from rfl])
      (fun k => ?_) j
    have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    rfl
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := ih'
    exact ⟨e.trans f, fun i => (hf (e i)).trans (he i)⟩

abbrev AddedVertex (x p q : ℕ) := Fin x ⊕ (Fin p ⊕ Fin q)

/-- An attachment vertex in a graph that already contains the root. -/
def place {V : Type*} (r : V) {x p q : ℕ} :
    BundleVertex x p q → V ⊕ AddedVertex x p q
  | .inl i => Fin.cases (.inl r) (fun j => .inr (.inl j)) i
  | .inr l => .inr (.inr l)

@[simp] theorem place_root {V : Type*} (r : V) {x p q : ℕ} :
    place (x := x) (p := p) (q := q) r (.inl 0) = .inl r := rfl

theorem place_injective {V : Type*} (r : V) {x p q : ℕ} :
    Function.Injective (place (x := x) (p := p) (q := q) r) := by
  rintro (i | i) (j | j)
  · exact Fin.cases (Fin.cases (by simp [place]) (fun _ => by simp [place]) j)
      (fun i' => Fin.cases (by simp [place]) (fun _ => by simp [place]) j) i
  · exact Fin.cases (by simp [place]) (fun _ => by simp [place]) i
  · exact Fin.cases (by simp [place]) (fun _ => by simp [place]) j
  · simp [place]

/-- Keep every old edge and add the edges of the attachment at `r`. -/
def extendAt {V : Type*} (G : SimpleGraph V) (r : V) (x p q : ℕ) :
    SimpleGraph (V ⊕ AddedVertex x p q) :=
  G.map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ _) ⊔
    (bundleGraph x p q).map (⟨place r, place_injective r⟩ : BundleVertex x p q ↪ _)

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def leafIndices (r : V) (x p q : ℕ) :
    {e : Fin p ⊕ Fin q ≃ Fin (leafSites r x (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves r p) q).length //
      ∀ i, (leafSites r x (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves r p) q).get (Fin.rev (e i)) =
        i.elim (fun _ => old x r) (fun _ => tip r x)} := by
  classical
  let rs := List.replicate p (old x r) ++ List.replicate q (tip r x)
  have perm : rs.Perm (leafSites r x (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves r p) q) := by
    apply Multiset.coe_eq_coe.mp
    rw [D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.leafSites, Multiset.coe_toList, ← Multiset.coe_add,
      Multiset.coe_replicate, Multiset.coe_replicate]
    congr 1
    rw [Finset.sum_eq_single r]
    · simp [D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves]
    · intro b _ hb
      simp [D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves, hb]
    · simp [D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves]
  obtain ⟨e, he⟩ := Classical.indefiniteDescription _ (perm_indices perm)
  let f : Fin p ⊕ Fin q ≃ Fin rs.length :=
    finSumFinEquiv.trans (finCongr (by simp [rs]))
  refine ⟨f.trans (e.trans Fin.revPerm), fun i => ?_⟩
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, he]
  rcases i with i | i
  · change rs[(f (.inl i)).val] = old x r
    rw [List.getElem_append_left (by simp [f])]
    simp
  · simp [f, rs, List.getElem_append_right]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem place_eq_old (r v : V) {x p q : ℕ} (s : BundleVertex x p q) :
    place r s = .inl v ↔ s = .inl 0 ∧ r = v := by
  rcases s with i | l
  · exact Fin.cases (by simp) (fun _ => by simp [place]) i
  · simp [place]

omit [Fintype V] [DecidableEq V] in
theorem extendAt_old (G : SimpleGraph V) (r v w : V) (x p q : ℕ) :
    (extendAt G r x p q).Adj (.inl v) (.inl w) ↔ G.Adj v w := by
  rw [extendAt, sup_adj, map_adj, map_adj]
  constructor
  · rintro (⟨a, b, h, ha, hb⟩ | ⟨a, b, h, ha, hb⟩)
    · exact Sum.inl.inj ha ▸ Sum.inl.inj hb ▸ h
    · exact (h.ne (((place_eq_old r v a).mp ha).1.trans ((place_eq_old r w b).mp hb).1.symm)).elim
  · exact fun h => Or.inl ⟨v, w, h, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem extendAt_new (G : SimpleGraph V) (r : V) (x p q : ℕ)
    (s t : BundleVertex x p q) (ht : t ≠ .inl 0) :
    (extendAt G r x p q).Adj (place r s) (place r t) ↔ (bundleGraph x p q).Adj s t := by
  rw [extendAt, sup_adj, map_adj, map_adj]
  constructor
  · rintro (⟨v, w, _, _, hw⟩ | ⟨a, b, h, hs, ht'⟩)
    · exact (ht ((place_eq_old r w t).mp hw.symm).1).elim
    · exact place_injective r hs ▸ place_injective r ht' ▸ h
  · exact fun h => Or.inr ⟨s, t, h, rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem extendAt_other (G : SimpleGraph V) (r v : V) (hvr : r ≠ v)
    (x p q : ℕ) (s : AddedVertex x p q) :
    ¬ (extendAt G r x p q).Adj (.inl v) (.inr s) := by
  rw [extendAt, sup_adj, map_adj, map_adj]
  rintro (⟨a, b, _, _, hb⟩ | ⟨a, b, _, ha, _⟩)
  · cases hb
  · exact hvr ((place_eq_old r v a).mp ha).2

/-- Reindex one iteratively constructed bundle by the spine and the two
endpoint leaf sets. Old vertices retain their identity under the isomorphism. -/
noncomputable def extendAt_iso_bundle (G : SimpleGraph V) (r : V) (x p q : ℕ) :
    {e : extendAt G r x p q ≃g D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.bundle G r x p q //
      ∀ v, e (.inl v) = D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.bundleOld r x p q v} := by
  let rs := leafSites r x (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.rootLeaves r p) q
  let el := leafIndices r x p q
  let e : V ⊕ AddedVertex x p q ≃ D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.BundleVertex r x p q :=
    (Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr (layerEquiv V x) el.val).trans (layerEquiv (Layer V x) rs.length))
  let f : Fin (x + 1) → Layer V x := Fin.cases (old x r) fresh
  have eOld (v : V) : e (.inl v) = old rs.length (old x v) := by
    simp [e]
  have eSpine (i : Fin (x + 1)) : e (place r (.inl i)) = old rs.length (f i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact eOld r
    · exact layerEquiv_old rs.length (fresh j)
  have eLeaf (l : Fin p ⊕ Fin q) :
      e (place r (.inr l)) = fresh (el.val l) := rfl
  have fInjective : Function.Injective f := by
    intro i j h
    have he := e.injective ((eSpine i).trans ((congrArg (old rs.length) h).trans (eSpine j).symm))
    exact Sum.inl.inj (place_injective r he)
  have fTip : f (Fin.last x) = tip r x := by
    cases x with
    | zero => rfl
    | succ n =>
      have he : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
      rw [he]
      exact (fresh_last n)
  have fSite (l : Fin p ⊕ Fin q) :
      rs.get (Fin.rev (el.val l)) = f (bundleSite l) := by
    rcases l with l | l
    · exact el.property (.inl l)
    · exact (el.property (.inr l)).trans fTip.symm
  have fAdj (i j : Fin (x + 1)) :
      (extendPath G r x).Adj (f i) (f j) ↔ (pathGraph (x + 1)).Adj i j := by
    rw [pathGraph_adj]
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (extendPath G r x).Adj (old x r) (old x r) ↔ 0 + 1 = (0 : ℕ) ∨ 0 + 1 = (0 : ℕ)
        simp
      · change (extendPath G r x).Adj (old x r) (fresh j) ↔
          0 + 1 = j.val + 1 ∨ j.val + 1 + 1 = 0
        rw [adj_comm, extendPath_adj_fresh_old]
        simp only [and_true]
        omega
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (extendPath G r x).Adj (fresh i) (old x r) ↔
          i.val + 1 + 1 = 0 ∨ 0 + 1 = i.val + 1
        rw [extendPath_adj_fresh_old]
        simp only [and_true]
        omega
      · change (extendPath G r x).Adj (fresh i) (fresh j) ↔
          i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1
        rw [extendPath_adj_fresh_fresh]
        omega
  let B := D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.bundle G r x p q
  have localAdj (s t : BundleVertex x p q) :
      B.Adj (e (place r s)) (e (place r t)) ↔ (bundleGraph x p q).Adj s t := by
    rcases s with i | l <;> rcases t with j | k
    · rw [eSpine, eSpine]
      exact (attachLeaves_adj_old _ _ _ _).trans (fAdj i j)
    · rw [eSpine, eLeaf, adj_comm]
      exact (attachLeaves_adj_fresh_old _ _ _ _).trans (by
        rw [fSite k, fInjective.eq_iff]
        rfl)
    · rw [eLeaf, eSpine]
      exact (attachLeaves_adj_fresh_old _ _ _ _).trans (by
        rw [fSite l, fInjective.eq_iff]
        rfl)
    · rw [eLeaf, eLeaf]
      exact iff_false_intro (attachLeaves_not_adj_fresh_fresh _ _ _ _)
  have otherAdj (v : V) (hvr : r ≠ v) (s : AddedVertex x p q) :
      ¬ B.Adj (e (.inl v)) (e (.inr s)) := by
    rcases s with j | l
    · have he : e (.inr (.inl j)) = old rs.length (fresh j) := eSpine j.succ
      rw [eOld, he, adj_comm]
      show ¬ (attachLeaves (extendPath G r x) rs).Adj (old rs.length (fresh j))
        (old rs.length (old x v))
      rw [attachLeaves_adj_old, extendPath_adj_fresh_old]
      exact fun h => hvr h.2.symm
    · rw [eOld, show e (.inr (.inr l)) = fresh (el.val l) from eLeaf l, adj_comm]
      show ¬ (attachLeaves (extendPath G r x) rs).Adj (fresh (el.val l)) (old rs.length (old x v))
      rw [attachLeaves_adj_fresh_old, fSite]
      rcases l with l | l
      · exact fun h => hvr ((old_injective x) h).symm
      · change ¬ old x v = f (Fin.last x)
        rw [fTip]
        cases x with
        | zero => exact fun h => hvr h.symm
        | succ n => change ¬ some (old n v) = none; simp
  have fromNew (s : AddedVertex x p q) :
      ∃ t : BundleVertex x p q, place r t = .inr s ∧ t ≠ .inl 0 := by
    rcases s with i | l
    · exact ⟨.inl i.succ, rfl, fun h => Fin.succ_ne_zero i (Sum.inl.inj h)⟩
    · exact ⟨.inr l, rfl, by simp⟩
  refine ⟨⟨e, ?_⟩, eOld⟩
  have cross (v : V) (t : AddedVertex x p q) :
      B.Adj (e (.inl v)) (e (.inr t)) ↔ (extendAt G r x p q).Adj (.inl v) (.inr t) := by
    by_cases hv : r = v
    · subst v
      obtain ⟨j, hj, hne⟩ := fromNew t
      rw [← hj, ← place_root r, extendAt_new G r x p q _ _ hne]
      exact localAdj (.inl 0) j
    · exact (iff_false_intro (otherAdj v hv t)).trans
        (iff_false_intro (extendAt_other G r v hv x p q t)).symm
  rintro (v | s) (w | t)
  · rw [extendAt_old, eOld, eOld]
    exact (attachLeaves_adj_old _ _ _ _).trans (extendPath_adj_old _ _ _ _ _)
  · exact cross v t
  · exact (B.adj_comm _ _).trans ((cross w s).trans ((extendAt G r x p q).adj_comm _ _))
  · obtain ⟨i, hi, _⟩ := fromNew s
    obtain ⟨j, hj, hne⟩ := fromNew t
    rw [← hi, ← hj, extendAt_new G r x p q _ _ hne]
    exact localAdj i j

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
