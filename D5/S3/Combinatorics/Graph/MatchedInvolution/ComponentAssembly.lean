/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/ComponentAssembly
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: Disjoint unions of connected graphs have component indices and edge sets represented by dependent sums. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.ConnectedTypes
import Batteries.Tactic.OpenPrivate

namespace AndresRezan
open SimpleGraph
open scoped BigOperators
open private familyGraph from D5.S3.Combinatorics.Graph.MatchedInvolution.MatchedInvolutions

variable {ι κ : Type} {A : ι → Type} {B : κ → Type}
  {K : ∀ i, SimpleGraph (A i)} {L : ∀ j, SimpleGraph (B j)}

def familyEmbedding (K : ∀ i, SimpleGraph (A i)) (i : ι) :
    K i ↪g familyGraph K where
  toFun := Sigma.mk i
  inj' := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  map_rel_iff' := by
    intro a b
    change (∃ h : i = i, (K i).Adj (h ▸ a) b) ↔ (K i).Adj a b
    simp

theorem family_reachable_index {x y : Σ i, A i}
    (h : (familyGraph K).Reachable x y) : x.1 = y.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons ha _ ih => exact ha.choose.trans ih

def familyComponentIndex (K : ∀ i, SimpleGraph (A i)) :
    (familyGraph K).ConnectedComponent → ι :=
  Quot.lift Sigma.fst (fun _ _ h ↦ family_reachable_index h)

noncomputable def familyComponentEquiv (h : ∀ i, (K i).Connected) :
    (familyGraph K).ConnectedComponent ≃ ι := by
  classical
  let pick (i : ι) : A i := Classical.choice (h i).nonempty
  refine ⟨familyComponentIndex K, fun i ↦ (familyGraph K).connectedComponentMk ⟨i, pick i⟩,
    ?_, fun _ ↦ rfl⟩
  intro c
  induction c using ConnectedComponent.ind with
  | _ x =>
    obtain ⟨i, x⟩ := x
    apply ConnectedComponent.sound
    exact Reachable.map (familyEmbedding K i).toHom ((h i).preconnected (pick i) x)

private theorem sigma_cast {i j : ι} (h : i = j) (x : A i) :
    Sigma.mk j (h ▸ x) = Sigma.mk i x := by
  subst j
  rfl

noncomputable def familyComponentIso (h : ∀ i, (K i).Connected)
    (c : (familyGraph K).ConnectedComponent) :
    c.toSimpleGraph ≃g K (familyComponentEquiv h c) where
  toFun x := by
    have hx : x.val.1 = familyComponentEquiv h c := by
      change familyComponentIndex K ((familyGraph K).connectedComponentMk x.val) =
        familyComponentIndex K c
      rw [x.property]
    exact hx ▸ x.val.2
  invFun x :=
    ⟨⟨familyComponentEquiv h c, x⟩, by
      apply (familyComponentEquiv h).injective
      rfl⟩
  left_inv := by
    rintro ⟨⟨i, x⟩, hx⟩
    have he : i = familyComponentEquiv h c := congrArg (familyComponentEquiv h) hx
    exact Subtype.ext (sigma_cast he x)
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩
    have he : i = familyComponentEquiv h c := congrArg (familyComponentEquiv h) hx
    have hf : j = familyComponentEquiv h c := congrArg (familyComponentEquiv h) hy
    change (K _).Adj (he ▸ x) (hf ▸ y) ↔ ∃ eq : i = j, (K j).Adj (eq ▸ x) y
    generalize familyComponentEquiv h c = k at he hf ⊢
    subst i
    subst j
    simp

def familyIso (e : ι ≃ κ) (f : ∀ i, K i ≃g L (e i)) : familyGraph K ≃g familyGraph L :=
  ⟨Equiv.sigmaCongr e fun i ↦ (f i).toEquiv, by
    rintro ⟨i, x⟩ ⟨j, y⟩
    change (∃ h : e i = e j, (L (e j)).Adj (h ▸ f i x) (f j y)) ↔
      ∃ h : i = j, (K j).Adj (h ▸ x) y
    constructor
    · rintro ⟨h, hadj⟩
      have eq := e.injective h
      subst j
      exact ⟨rfl, (f i).map_adj_iff.mp hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, (f i).map_adj_iff.mpr hadj⟩⟩

private theorem familyEdgeIndex (i : ι) (x : (K i).edgeSet) :
    Sym2.map Sigma.fst ((familyEmbedding K i).mapEdgeSet x).val = s(i, i) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.inductionOn
  rfl

noncomputable def familyEdgeEquiv (K : ∀ i, SimpleGraph (A i)) :
    (Σ i, (K i).edgeSet) ≃ (familyGraph K).edgeSet := by
  classical
  refine Equiv.ofBijective (fun x ↦ (familyEmbedding K x.1).mapEdgeSet x.2) ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have he := congrArg (fun z : (familyGraph K).edgeSet ↦ Sym2.map Sigma.fst z.val) h
    rw [familyEdgeIndex, familyEdgeIndex] at he
    have hij : i = j := Sym2.mem_iff.mp ((he ▸ Sym2.mem_mk_left i i) : i ∈ s(j, j)) |>.elim id id
    subst j
    exact congrArg (Sigma.mk i) ((familyEmbedding K i).mapEdgeSet.injective h)
  · rintro ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨i, v⟩ := v
      obtain ⟨j, w⟩ := w
      change ∃ h : i = j, (K j).Adj (h ▸ v) w at hx
      obtain ⟨rfl, hadj⟩ := hx
      exact ⟨⟨i, ⟨s(v,w), hadj⟩⟩, rfl⟩


end AndresRezan
