/- GID: D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/ColorSurvival/Realization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: Reciprocal integer stub data have a simple regular realization with prescribed neighbor counts. -/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-! The integer profile realization in Gray–Johnson Question 15. -/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace GrayJohnson15

section CyclicLift

variable {E L R : Type*} {d : ℕ}

/-- The left and right copies are disjoint, including when the original endpoints coincide. -/
abbrev LiftVertex (L R : Type*) (d : ℕ) := (L × ZMod d) ⊕ (R × ZMod d)

/-- Lift each edge by its cyclic offset. The left and right endpoints identify the parallel
family, so offsets only have to distinguish edges within that family. -/
def cyclicLift (left : E → L) (right : E → R) (offset : E → ZMod d) :
    SimpleGraph (LiftVertex L R d) where
  Adj
    | .inl (u, i), .inr (v, j) => ∃ e, left e = u ∧ right e = v ∧ j = i + offset e
    | .inr (v, j), .inl (u, i) => ∃ e, left e = u ∧ right e = v ∧ j = i + offset e
    | _, _ => False
  symm := by
    constructor
    rintro (⟨u, i⟩ | ⟨v, j⟩) (⟨u', i'⟩ | ⟨v', j'⟩) h <;> exact h
  loopless := by
    constructor
    rintro (⟨u, i⟩ | ⟨v, j⟩) h <;> exact h

variable (left : E → L) (right : E → R) (offset : E → ZMod d)

private def leftNeighbor (u : L) (i : ZMod d) (e : {e // left e = u}) :
    (cyclicLift left right offset).neighborSet (.inl (u, i)) :=
  ⟨.inr (right e, i + offset e), e, e.property, rfl, rfl⟩

private def rightNeighbor (v : R) (j : ZMod d) (e : {e // right e = v}) :
    (cyclicLift left right offset).neighborSet (.inr (v, j)) :=
  ⟨.inl (left e, j - offset e), e, rfl, e.property, (sub_add_cancel j _).symm⟩

variable (hinj : ∀ e f, left e = left f → right e = right f → offset e = offset f → e = f)

/-- At each left vertex the original incident edges index the distinct lifted neighbors. -/
def leftNeighborEquiv (u : L) (i : ZMod d) :
    {e // left e = u} ≃ (cyclicLift left right offset).neighborSet (.inl (u, i)) :=
  Equiv.ofBijective (leftNeighbor left right offset u i) ⟨by
    intro e f h
    have hpair : (right e, i + offset e) = (right f, i + offset f) :=
      Sum.inr.inj (congrArg Subtype.val h)
    exact Subtype.ext (hinj e f (e.property.trans f.property.symm)
      (congrArg Prod.fst hpair) (add_left_cancel (congrArg Prod.snd hpair)))
  , by
    rintro ⟨⟨x, k⟩ | ⟨v, j⟩, h⟩
    · exact False.elim h
    · change ∃ e, left e = u ∧ right e = v ∧ j = i + offset e at h
      obtain ⟨e, hu, hv, hj⟩ := h
      exact ⟨⟨e, hu⟩, Subtype.ext (by dsimp [leftNeighbor]; rw [hv, hj])⟩⟩

/-- At each right vertex the inverse cyclic shifts index the distinct lifted neighbors. -/
def rightNeighborEquiv (v : R) (j : ZMod d) :
    {e // right e = v} ≃ (cyclicLift left right offset).neighborSet (.inr (v, j)) :=
  Equiv.ofBijective (rightNeighbor left right offset v j) ⟨by
    intro e f h
    have hpair : (left e, j - offset e) = (left f, j - offset f) :=
      Sum.inl.inj (congrArg Subtype.val h)
    exact Subtype.ext (hinj e f (congrArg Prod.fst hpair)
      (e.property.trans f.property.symm) (sub_right_inj.mp (congrArg Prod.snd hpair)))
  , by
    rintro ⟨⟨u, i⟩ | ⟨x, k⟩, h⟩
    · change ∃ e, left e = u ∧ right e = v ∧ j = i + offset e at h
      obtain ⟨e, hu, hv, hj⟩ := h
      exact ⟨⟨e, hv⟩, Subtype.ext (by dsimp [rightNeighbor]; rw [hu, hj, add_sub_cancel_right])⟩
    · exact False.elim h⟩

variable [Fintype E]

/-- The parallel edges between a fixed pair of endpoints. -/
abbrev Parallel (left : E → L) (right : E → R) (u : L) (v : R) :=
  {e // (left e, right e) = (u, v)}

/-- Number the parallel edges in each family by the entire interval from zero up to its size. -/
def parallelOffset (e : E) : ZMod d :=
  ((Fintype.equivFin (Parallel left right (left e) (right e)) ⟨e, rfl⟩).val : ℕ)

theorem parallelOffset_injective
    (hbound : ∀ u v, Nat.card (Parallel left right u v) ≤ d)
    (e f : E) (hl : left e = left f) (hr : right e = right f)
    (hoffset : parallelOffset (d := d) left right e = parallelOffset left right f) : e = f := by
  let family := Parallel left right (left e) (right e)
  let num := Fintype.equivFin family
  let e' : family := ⟨e, rfl⟩
  let f' : family := ⟨f, Prod.ext hl.symm hr.symm⟩
  have offset_at (u : L) (v : R) (x : Parallel left right u v) :
      parallelOffset (d := d) left right x =
        ((Fintype.equivFin (Parallel left right u v) x).val : ℕ) := by
    obtain ⟨x, h⟩ := x
    change (left x, right x) = (u, v) at h
    obtain ⟨hu, hv⟩ := Prod.mk.inj h
    subst u
    subst v
    rfl
  have he := offset_at (left e) (right e) e'
  have hf := offset_at (left e) (right e) f'
  have hsize : Fintype.card family ≤ d := by
    rw [← Nat.card_eq_fintype_card]
    exact hbound (left e) (right e)
  have helt := (num e').isLt.trans_le hsize
  have hflt := (num f').isLt.trans_le hsize
  have hcodes := congrArg ZMod.val (he.symm.trans (hoffset.trans hf))
  rw [ZMod.val_natCast_of_lt helt, ZMod.val_natCast_of_lt hflt] at hcodes
  exact congrArg Subtype.val (num.injective (Fin.ext hcodes))

end CyclicLift

section Profiles

variable {P A : Type*} [Fintype P] [Fintype A]
variable (base : P → A) (count : P → ℕ) (need : P → A → ℕ)

/-- One side of the graph before lifting. -/
abbrev ProfileVertex {P : Type*} (count : P → ℕ) := Σ p, Fin (count p)

private abbrev Stub (count : P → ℕ) (need : P → A → ℕ) :=
  Σ v : ProfileVertex count, Σ b : A, Fin (need v.1 b)

private def stubKey (s : Stub count need) : A × A := (base s.1.1, s.2.1)

private abbrev Bucket (ab : A × A) :=
  {s : Stub count need // stubKey base count need s = ab}

/-- The total outgoing stub count of type `a → b` on one side. -/
def stubTotal (a b : A) : ℕ :=
  ∑ p : {p : P // base p = a}, count p.1 * need p.1 b

private def bucketEquiv (a b : A) :
    Bucket base count need (a, b) ≃
      Σ p : {p : P // base p = a}, Fin (count p.1) × Fin (need p.1 b) where
  toFun s :=
    let p := s.1.1.1
    let ha : base p = a := congrArg Prod.fst s.property
    let hb : s.1.2.1 = b := congrArg Prod.snd s.property
    ⟨⟨p, ha⟩, s.1.1.2, Fin.cast (congrArg (need p) hb) s.1.2.2⟩
  invFun s := ⟨⟨⟨s.1.1, s.2.1⟩, ⟨b, s.2.2⟩⟩, Prod.ext s.1.2 rfl⟩
  left_inv := by
    rintro ⟨⟨⟨p, v⟩, ⟨b', i⟩⟩, h⟩
    have hb : b' = b := congrArg Prod.snd h
    subst b'
    rfl
  right_inv := by
    rintro ⟨⟨p, hp⟩, v, i⟩
    rfl

private theorem card_bucket (a b : A) :
    Fintype.card (Bucket base count need (a, b)) = stubTotal base count need a b := by
  rw [Fintype.card_congr (bucketEquiv base count need a b)]
  simp [stubTotal]

variable (balance : ∀ a b, stubTotal base count need a b = stubTotal base count need b a)

private def matchBucket (ab : A × A) :
    Bucket base count need ab ≃ Bucket base count need ab.swap :=
  Fintype.equivOfCardEq (by
    obtain ⟨a, b⟩ := ab
    simp only [Prod.swap, card_bucket]
    exact balance a b)

/-- Match left `a → b` stubs to right `b → a` stubs, including when `a = b`. -/
private def pairing : Stub count need ≃ Stub count need :=
  (Equiv.sigmaFiberEquiv (stubKey base count need)).symm.trans
    ((Equiv.sigmaCongr (Equiv.prodComm A A) (matchBucket base count need balance)).trans
      (Equiv.sigmaFiberEquiv (stubKey base count need)))

private theorem pairing_key (s : Stub count need) :
    stubKey base count need (pairing base count need balance s) =
      (stubKey base count need s).swap :=
  (matchBucket base count need balance (stubKey base count need s) ⟨s, rfl⟩).property

private def stubAtVertex (v : ProfileVertex count) :
    {s : Stub count need // s.1 = v} ≃ Σ b : A, Fin (need v.1 b) where
  toFun s := s.property ▸ s.1.2
  invFun s := ⟨⟨v, s⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨w, s⟩, h⟩
    cases h
    rfl
  right_inv _ := rfl

private abbrev leftEndpoint (s : Stub count need) : ProfileVertex count := s.1

private abbrev rightEndpoint (s : Stub count need) : ProfileVertex count :=
  (pairing base count need balance s).1

private theorem parallel_bound {d : ℕ}
    (degree : ∀ p, ∑ b, need p b = d) (u v : ProfileVertex count) :
    Nat.card
        (Parallel (leftEndpoint count need) (rightEndpoint base count need balance) u v) ≤ d := by
  rw [Nat.card_eq_fintype_card]
  let forget : Parallel (leftEndpoint count need) (rightEndpoint base count need balance) u v ↪
      {s : Stub count need // s.1 = u} :=
    ⟨fun s => ⟨s.1, congrArg Prod.fst s.property⟩,
      fun _ _ h => Subtype.ext
        (congrArg (fun x : {s : Stub count need // s.1 = u} => x.1) h)⟩
  calc
    _ ≤ Fintype.card {s : Stub count need // s.1 = u} := Fintype.card_le_of_embedding forget
    _ = d := by
      rw [Fintype.card_congr (stubAtVertex count need u)]
      simpa using degree u.1

/-- The actual finite vertex type has two disjoint copies of every cyclic sheet. -/
abbrev RealizationVertex {P : Type*} (count : P → ℕ) (d : ℕ) :=
  LiftVertex (ProfileVertex count) (ProfileVertex count) d

/-- Each lift vertex retains the original profile. -/
def profileOf {d : ℕ} : RealizationVertex count d → P :=
  Sum.elim (fun v => v.1.1) (fun v => v.1.1)

/-- The simple graph built from the matched stubs and cyclic offsets. -/
def realizationGraph (d : ℕ) : SimpleGraph (RealizationVertex count d) :=
  cyclicLift (leftEndpoint count need) (rightEndpoint base count need balance)
    (parallelOffset (leftEndpoint count need) (rightEndpoint base count need balance))

private def leftStubNeighbors {d : ℕ} (degree : ∀ p, ∑ b, need p b = d)
    (u : ProfileVertex count) (i : ZMod d) :
    (Σ b : A, Fin (need u.1 b)) ≃
      (realizationGraph base count need balance d).neighborSet (.inl (u, i)) :=
  (stubAtVertex count need u).symm.trans
    (leftNeighborEquiv (leftEndpoint count need) (rightEndpoint base count need balance)
      (parallelOffset (leftEndpoint count need) (rightEndpoint base count need balance))
      (parallelOffset_injective _ _ (parallel_bound base count need balance degree)) u i)

private def rightStubNeighbors {d : ℕ} (degree : ∀ p, ∑ b, need p b = d)
    (v : ProfileVertex count) (j : ZMod d) :
    (Σ b : A, Fin (need v.1 b)) ≃
      (realizationGraph base count need balance d).neighborSet (.inr (v, j)) :=
  (stubAtVertex count need v).symm.trans
    ((Equiv.subtypeEquiv (pairing base count need balance).symm
      (fun s => by simp [rightEndpoint])).trans
      (rightNeighborEquiv (leftEndpoint count need) (rightEndpoint base count need balance)
        (parallelOffset (leftEndpoint count need) (rightEndpoint base count need balance))
        (parallelOffset_injective _ _ (parallel_bound base count need balance degree)) v j))

private theorem leftStubNeighbors_type {d : ℕ} (degree : ∀ p, ∑ b, need p b = d)
    (u : ProfileVertex count) (i : ZMod d) (s : Σ b : A, Fin (need u.1 b)) :
    base (profileOf count (leftStubNeighbors base count need balance degree u i s).1) = s.1 := by
  change (stubKey base count need (pairing base count need balance ⟨u, s⟩)).1 = s.1
  exact congrArg Prod.fst (pairing_key base count need balance ⟨u, s⟩)

private theorem rightStubNeighbors_type {d : ℕ} (degree : ∀ p, ∑ b, need p b = d)
    (v : ProfileVertex count) (j : ZMod d) (s : Σ b : A, Fin (need v.1 b)) :
    base (profileOf count (rightStubNeighbors base count need balance degree v j s).1) = s.1 := by
  change (stubKey base count need ((pairing base count need balance).symm ⟨v, s⟩)).1 = s.1
  have h := pairing_key base count need balance ((pairing base count need balance).symm ⟨v, s⟩)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

end Profiles

section Profiles

variable {P A : Type*} [Fintype P] [Fintype A]
variable (base : P → A) (count : P → ℕ) (need : P → A → ℕ)
variable (balance : ∀ a b, stubTotal base count need a b = stubTotal base count need b a)
variable {d : ℕ} [NeZero d]

private theorem realization_regular (degree : ∀ p, ∑ b, need p b = d) :
    (realizationGraph base count need balance d).IsRegularOfDegree d := by
  intro v
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Set.toFinset_card]
  obtain ⟨u, i⟩ | ⟨v, j⟩ := v
  · rw [← Fintype.card_congr (leftStubNeighbors base count need balance degree u i)]
    simpa using degree u.1
  · rw [← Fintype.card_congr (rightStubNeighbors base count need balance degree v j)]
    simpa using degree v.1

omit [Fintype A] in
private theorem card_neighbors_type {V : Type*} [Fintype V] (G : SimpleGraph V)
    (label : V → A) (v : V) (b : A) (n : A → ℕ)
    (e : (Σ a, Fin (n a)) ≃ G.neighborSet v) (he : ∀ s, label (e s).1 = s.1) :
    ((G.neighborFinset v).filter fun w => label w = b).card = n b := by
  let restricted := e.subtypeEquiv (p := fun s => s.1 = b)
    (q := fun w => label w.1 = b) (fun s => by rw [he s])
  let flatten := Equiv.subtypeSubtypeEquivSubtypeInter (fun w => G.Adj v w)
    (fun w => label w = b)
  let indices : {s : (Σ a, Fin (n a)) // s.1 = b} ≃ Fin (n b) :=
    { toFun := fun s => Fin.cast (congrArg n s.property) s.1.2
      invFun := fun i => ⟨⟨b, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨a, i⟩, h⟩; change a = b at h; subst a; rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card {w : V // G.Adj v w ∧ label w = b} := by
      rw [Fintype.card_subtype, SimpleGraph.neighborFinset_eq_filter, Finset.filter_filter]
    _ = Fintype.card (Fin (n b)) :=
      Fintype.card_congr (flatten.symm.trans (restricted.symm.trans indices))
    _ = n b := Fintype.card_fin _

private theorem realization_neighbor_count (degree : ∀ p, ∑ b, need p b = d)
    (v : RealizationVertex count d) (b : A) :
    (((realizationGraph base count need balance d).neighborFinset v).filter
      fun w => base (profileOf count w) = b).card = need (profileOf count v) b := by
  obtain ⟨u, i⟩ | ⟨v, j⟩ := v
  · exact card_neighbors_type _ _ _ _ _ (leftStubNeighbors base count need balance degree u i)
      (leftStubNeighbors_type base count need balance degree u i)
  · exact card_neighbors_type _ _ _ _ _ (rightStubNeighbors base count need balance degree v j)
      (rightStubNeighbors_type base count need balance degree v j)

private def oneSideProfileFiber (q : P → Prop) :
    {x : ProfileVertex count × ZMod d // q x.1.1} ≃
      (Σ p : {p : P // q p}, Fin (count p.1)) × ZMod d where
  toFun x := (⟨⟨x.1.1.1, x.2⟩, x.1.1.2⟩, x.1.2)
  invFun x := ⟨(⟨x.1.1.1, x.1.2⟩, x.2), x.1.1.2⟩
  left_inv := by rintro ⟨⟨⟨p, j⟩, i⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨⟨p, h⟩, j⟩, i⟩; rfl

/-- Both sides and all cyclic sheets contribute the same profile distribution. -/
private theorem realization_card_profiles (q : P → Prop) :
    Fintype.card {v : RealizationVertex count d // q (profileOf count v)} =
      2 * d * ∑ p : {p : P // q p}, count p.1 := by
  rw [Fintype.card_congr
    (Equiv.subtypeSum.trans (Equiv.sumCongr
      (oneSideProfileFiber count q) (oneSideProfileFiber count q)))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, ZMod.card]
  rw [← two_mul]
  ac_rfl

/-- Integer profiles with nonzero total mass, common degree and balanced two-way demands
are realized by a nonempty finite simple graph with the exact prescribed local
counts and a uniform multiplication of every profile count. -/
theorem integer_profile_realization
    (balanced : ∀ a b, stubTotal base count need a b = stubTotal base count need b a)
    (degree : ∀ p, ∑ b, need p b = d)
    (nonempty : ∃ p, 0 < count p) :
    ∃ (G : SimpleGraph (RealizationVertex count d)) (profile : RealizationVertex count d → P),
      Nonempty (RealizationVertex count d) ∧
      G.IsRegularOfDegree d ∧
      (∀ v b, ((G.neighborFinset v).filter fun w => base (profile w) = b).card =
        need (profile v) b) ∧
      (∀ q : P → Prop, Fintype.card {v // q (profile v)} =
        2 * d * ∑ p : {p : P // q p}, count p.1) := by
  obtain ⟨p, hp⟩ := nonempty
  refine ⟨realizationGraph base count need balanced d, profileOf count, ?_,
    realization_regular base count need balanced degree,
    realization_neighbor_count base count need balanced degree, realization_card_profiles count⟩
  exact ⟨.inl (⟨p, ⟨0, hp⟩⟩, 0)⟩

end Profiles

end GrayJohnson15
