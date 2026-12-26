/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalActions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/ExtremalActions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The permutation groups (A x F_2^r) : 2 and Dih(A) x F_2^s, compared and recognised. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility

/-!
# Two families of permutation groups

Let `A` be an abelian group.  The group of type A consists of the permutations
`(u,e) ↦ (a ± u, b + e)` of `A × F_2^r`.  The group of type B consists of the permutations of
`A × F_2^(s+1)` that add a vector `b` to the second component and send `u` to `a + u` or to `a - u`
according to the first coordinate of `b`.  Type B is the group `Dih(A) × F_2^s` acting on itself by
multiplication.

An action of type A and an action of type B are isomorphic only if both consist of the translations
of an elementary abelian `2`-group.  For odd `|A|` this happens only if `|A| = 1`.

The last theorem of the file recognises these actions.  A transitive permutation group `Γ` of degree
`2^r m`, `m` odd, is given with an abelian subgroup `M` of order `m` that contains all squares and
on which every element acts trivially or by inversion.  If the centraliser `C` of `M` has no element
other than `1` with a fixed point, then `C` is the product of `M` and an elementary abelian
`2`-group.  If `C` is transitive, the group is of type A, and otherwise `C` has index two and the
group is of type B.
-/

set_option autoImplicit false

open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions

open TranslationMatrices FullVisibility

open private zmod2_cases from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

open private exists_equiv_F2 from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility

section Types

variable (A : Type*) [AddCommGroup A] (r : ℕ)

/-- **Type A**: the permutations `(u, e) ↦ (a ± u, b + e)` of `A × F_2^r`, that is, the group
`(A × (ℤ/2)^r) ⋊ ⟨(u,e) ↦ (-u,e)⟩` in its natural action. -/
def typeA : Subgroup (Equiv.Perm (A × (Fin r → ZMod 2))) where
  carrier := {σ | ∃ (a : A) (b : Fin r → ZMod 2),
    (∀ p, σ p = (a + p.1, b + p.2)) ∨ (∀ p, σ p = (a - p.1, b + p.2))}
  mul_mem' := by
    rintro σ τ ⟨a, b, h | h⟩ ⟨a', b', h' | h'⟩
    · exact ⟨a + a', b + b', Or.inl fun p => by
        rw [Equiv.Perm.mul_apply, h', h]; simp [add_assoc]⟩
    · exact ⟨a + a', b + b', Or.inr fun p => by
        rw [Equiv.Perm.mul_apply, h', h]; simp [add_assoc, add_sub_assoc]⟩
    · exact ⟨a - a', b + b', Or.inr fun p => by
        rw [Equiv.Perm.mul_apply, h', h]; simp [add_assoc, sub_sub]⟩
    · exact ⟨a - a', b + b', Or.inl fun p => by
        rw [Equiv.Perm.mul_apply, h', h]; simp [add_assoc, sub_sub_eq_add_sub, sub_add_eq_add_sub]⟩
  one_mem' := ⟨0, 0, Or.inl fun p => by simp⟩
  inv_mem' := by
    rintro σ ⟨a, b, h | h⟩
    · refine ⟨-a, -b, Or.inl fun p => ?_⟩
      change σ.symm p = _
      rw [Equiv.symm_apply_eq, h]; simp
    · refine ⟨a, -b, Or.inr fun p => ?_⟩
      change σ.symm p = _
      rw [Equiv.symm_apply_eq, h]; simp

/-- **Type B**: the permutations `(u, e) ↦ (a + (-1)^{b₀} u, b + e)` of `A × F_2^(r+1)`, that is,
the group `Dih(A) × (ℤ/2)^r` acting regularly on itself (`typeB_regular_dihedral`). -/
def typeB : Subgroup (Equiv.Perm (A × (Fin (r + 1) → ZMod 2))) where
  carrier := {σ | ∃ (a : A) (b : Fin (r + 1) → ZMod 2),
    ∀ p, σ p = (if b 0 = 0 then a + p.1 else a - p.1, b + p.2)}
  mul_mem' := by
    rintro σ τ ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨if b 0 = 0 then a + a' else a - a', b + b', fun p => ?_⟩
    rw [Equiv.Perm.mul_apply, h', h]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_cases (b 0) with c | c <;> rcases zmod2_cases (b' 0) with d | d <;>
      simp [c, d, h11, add_assoc, add_sub_assoc, sub_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  one_mem' := ⟨0, 0, fun p => by simp⟩
  inv_mem' := by
    rintro σ ⟨a, b, h⟩
    refine ⟨if b 0 = 0 then -a else a, b, fun p => ?_⟩
    change σ.symm p = _
    rw [Equiv.symm_apply_eq, h]
    have h1 : b + (b + p.2) = p.2 := by rw [← add_assoc, ZModModule.add_self, zero_add]
    rcases zmod2_cases (b 0) with c | c <;> simp [c, h1]

/-- Two permutation groups are permutation-isomorphic if a bijection of the underlying sets carries
one onto the other. -/
def PermIso {X Y : Type*} (Γ : Subgroup (Equiv.Perm X)) (Δ : Subgroup (Equiv.Perm Y)) : Prop :=
  ∃ e : X ≃ Y, ∀ σ : Equiv.Perm X, σ ∈ Γ ↔ e.permCongr σ ∈ Δ

end Types

section Dihedral

variable (A : Type*) [AddCommGroup A]

/-- `ℤ/2` acting on the abelian group `A` by inversion. -/
def inversionHom : Multiplicative (ZMod 2) →* MulAut (Multiplicative A) where
  toFun ε := if ε.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative A)
  map_one' := rfl
  map_mul' := by
    intro a b
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases zmod2_cases a.toAdd with h | h <;> rcases zmod2_cases b.toAdd with h' | h' <;>
      ext x <;> simp [h, h', h11]

/-- The generalised dihedral group `Dih(A) = A ⋊ ℤ/2`, with `ℤ/2` acting by inversion. -/
abbrev Dih : Type _ := Multiplicative A ⋊[inversionHom A] Multiplicative (ZMod 2)

end Dihedral

section Comparison

variable {A : Type*} [AddCommGroup A]

/-- The element `(u, e) ↦ (a + (-1)^{b₀} u, b + e)` of `typeB`. -/
private def typeBElt {s : ℕ} (a : A) (b : Fin (s + 1) → ZMod 2) :
    Equiv.Perm (A × (Fin (s + 1) → ZMod 2)) where
  toFun p := (if b 0 = 0 then a + p.1 else a - p.1, b + p.2)
  invFun p := (if b 0 = 0 then p.1 - a else a - p.1, b + p.2)
  left_inv p := by
    have h1 : b + (b + p.2) = p.2 := by rw [← add_assoc, ZModModule.add_self, zero_add]
    by_cases h : b 0 = 0 <;> simp [h, h1]
  right_inv p := by
    have h1 : b + (b + p.2) = p.2 := by rw [← add_assoc, ZModModule.add_self, zero_add]
    by_cases h : b 0 = 0 <;> simp [h, h1]

private theorem typeBElt_mem {s : ℕ} (a : A) (b : Fin (s + 1) → ZMod 2)
    : typeBElt a b ∈ typeB A s :=
  ⟨a, b, fun _ => rfl⟩

/-- `typeB A s` acts regularly. -/
private theorem typeB_regular {s : ℕ} (p q : A × (Fin (s + 1) → ZMod 2)) :
    ∃! σ, σ ∈ typeB A s ∧ σ p = q := by
  refine ⟨typeBElt (if (q.2 + p.2) 0 = 0 then q.1 - p.1 else q.1 + p.1) (q.2 + p.2),
    ⟨typeBElt_mem _ _, ?_⟩, ?_⟩
  · change (_, _) = q
    have h1 : q.2 + p.2 + p.2 = q.2 := by rw [add_assoc, ZModModule.add_self, add_zero]
    ext1
    · by_cases h : (q.2 + p.2) 0 = 0 <;> simp only [h, ite_true, ite_false] <;> abel
    · exact h1
  · rintro σ ⟨⟨a, b, h⟩, hσ⟩
    have h2 := h p
    rw [hσ] at h2
    have hb : q.2 + p.2 = b := by
      rw [h2]; change b + p.2 + p.2 = b
      rw [add_assoc, ZModModule.add_self, add_zero]
    have ha : (if b 0 = 0 then q.1 - p.1 else q.1 + p.1) = a := by
      rw [h2]
      by_cases h : b 0 = 0 <;> simp [h]
    rw [hb, ha]
    ext1 x
    exact h x

private theorem typeB_le_typeA (s : ℕ) : typeB A s ≤ typeA A (s + 1) := by
  rintro σ ⟨a, b, h⟩
  by_cases hb : b 0 = 0
  · exact ⟨a, b, Or.inl fun p => by rw [h, ite_eq_left hb]⟩
  · exact ⟨a, b, Or.inr fun p => by rw [h, ite_eq_right hb]⟩

/-- `typeB A s` is the group `Dih(A) × (ℤ/2)^s` acting on itself by left multiplication. -/
private theorem typeB_eq_dihedral (A : Type*) [AddCommGroup A] (s : ℕ) :
    ∃ e : A × (Fin (s + 1) → ZMod 2) ≃ Dih A × Multiplicative (Fin s → ZMod 2),
      ∀ σ, σ ∈ typeB A s ↔ ∃ g, ∀ p, e (σ p) = g * e p := by
  let e : A × (Fin (s + 1) → ZMod 2) ≃ Dih A × Multiplicative (Fin s → ZMod 2) :=
    { toFun := fun p => (⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd (p.2 0)⟩,
        Multiplicative.ofAdd (Fin.tail p.2))
      invFun := fun q => (q.1.left.toAdd, Fin.cons q.1.right.toAdd q.2.toAdd)
      left_inv := fun p => Prod.ext rfl (Fin.cons_self_tail p.2)
      right_inv := fun q => rfl }
  have key : ∀ (a u : A) (b v : Fin (s + 1) → ZMod 2),
      e (if b 0 = 0 then a + u else a - u, b + v) = e (a, b) * e (u, v) := by
    intro a u b v
    refine Prod.ext (SemidirectProduct.ext ?_ rfl) rfl
    change Multiplicative.ofAdd (if b 0 = 0 then a + u else a - u)
      = Multiplicative.ofAdd a * (inversionHom A (Multiplicative.ofAdd (b 0)))
          (Multiplicative.ofAdd u)
    by_cases h : b 0 = 0
    · simp [inversionHom, h]
    · simp [inversionHom, h, sub_eq_add_neg]
  refine ⟨e, fun σ => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, h⟩
    exact ⟨e (a, b), fun p => by rw [h, key]⟩
  · rintro ⟨g, h⟩
    refine ⟨(e.symm g).1, (e.symm g).2, fun p => e.injective ?_⟩
    rw [h, key, Prod.mk.eta, Prod.mk.eta, e.apply_symm_apply]

/-- **Type B is a regular action of `Dih(A) × (ℤ/2)^s`.**  For any two points exactly one member of
`typeB A s` maps the first to the second, and a bijection of `A × F_2^(s+1)` with
`Dih(A) × (ℤ/2)^s` turns the members of `typeB A s` into the left multiplications. -/
theorem typeB_regular_dihedral (A : Type*) [AddCommGroup A] (s : ℕ) :
    (∀ p q : A × (Fin (s + 1) → ZMod 2), ∃! σ, σ ∈ typeB A s ∧ σ p = q) ∧
    ∃ e : A × (Fin (s + 1) → ZMod 2) ≃ Dih A × Multiplicative (Fin s → ZMod 2),
      ∀ σ, σ ∈ typeB A s ↔ ∃ g, ∀ p, e (σ p) = g * e p :=
  ⟨typeB_regular, typeB_eq_dihedral A s⟩

private theorem card_typeB (s : ℕ) : Nat.card (typeB A s) = 2 ^ (s + 1) * Nat.card A := by
  have h1 : Function.Bijective fun σ : typeB A s => σ.1 0 := by
    constructor
    · intro σ τ h
      obtain ⟨ρ, -, hρ⟩ := typeB_regular (A := A) 0 (σ.1 0)
      exact Subtype.ext ((hρ σ.1 ⟨σ.2, rfl⟩).trans (hρ τ.1 ⟨τ.2, h.symm⟩).symm)
    · intro q
      obtain ⟨ρ, hρ, -⟩ := typeB_regular (A := A) 0 q
      exact ⟨⟨ρ, hρ.1⟩, hρ.2⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h1), Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, mul_comm]

/-- If some element of `A` differs from its negative, `typeA A r` has `2 |A| 2^r` elements. -/
private theorem card_typeA {a₀ : A} (ha₀ : -a₀ ≠ a₀) (r : ℕ) :
    Nat.card (typeA A r) = 2 * (2 ^ r * Nat.card A) := by
  let f : ZMod 2 × (A × (Fin r → ZMod 2)) → typeA A r := fun q =>
    if q.1 = 0 then ⟨Equiv.addLeft q.2, q.2.1, q.2.2, Or.inl fun p => rfl⟩
    else ⟨(Equiv.neg _).trans (Equiv.addLeft q.2), q.2.1, q.2.2, Or.inr fun p => by
      ext
      · simp [sub_eq_add_neg]
      · simp [ZModModule.neg_eq_self]⟩
  have hf0 : ∀ v p, (f (0, v)).1 p = v + p := fun v p => rfl
  have hf1 : ∀ v p, (f (1, v)).1 p = v + -p := fun v p => rfl
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, v⟩ ⟨j, w⟩ h
      have h1 : ∀ p, (f (i, v)).1 p = (f (j, w)).1 p := fun p => by rw [h]
      have h0 := h1 0
      have h2 := h1 (a₀, 0)
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
        simp only [hf0, hf1, neg_zero, add_zero] at h0 h2 <;> subst h0
      · rfl
      · exact absurd (congrArg Prod.fst (add_left_cancel h2)).symm ha₀
      · exact absurd (congrArg Prod.fst (add_left_cancel h2)) ha₀
      · rfl
    · rintro ⟨σ, a, b, h | h⟩
      · refine ⟨(0, (a, b)), Subtype.ext (Equiv.ext fun p => ?_)⟩
        rw [hf0, h]; rfl
      · refine ⟨(1, (a, b)), Subtype.ext (Equiv.ext fun p => ?_)⟩
        rw [hf1, h]
        ext
        · simp [sub_eq_add_neg]
        · simp [ZModModule.neg_eq_self]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, mul_comm (Nat.card A)]

/-- If every element of `A` is its own negative, `typeA A r` consists of translations and has
`|A| 2^r` elements. -/
private theorem card_typeA_of_neg (hA : ∀ a : A, -a = a) (r : ℕ) :
    Nat.card (typeA A r) = 2 ^ r * Nat.card A := by
  have h : Function.Bijective fun v : A × (Fin r → ZMod 2) =>
      (⟨Equiv.addLeft v, v.1, v.2, Or.inl fun p => rfl⟩ : typeA A r) := by
    constructor
    · intro v w h
      have h1 := congrArg (fun σ : typeA A r => σ.1 0) h
      simpa using h1
    · rintro ⟨σ, a, b, h | h⟩ <;>
        refine ⟨(a, b), Subtype.ext (Equiv.ext fun p => ?_)⟩ <;>
        rw [h]
      · rfl
      · rw [sub_eq_add_neg, hA]; rfl
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, mul_comm]

/-- **The orders.**  `typeB A s` has `2^(s+1) |A|` elements.  `typeA A r` has `2^r |A|` elements if
every element of `A` is its own negative, and twice as many otherwise. -/
theorem card_typeA_typeB (A : Type*) [AddCommGroup A] :
    (∀ s, Nat.card (typeB A s) = 2 ^ (s + 1) * Nat.card A) ∧
    (∀ r, (∀ a : A, -a = a) → Nat.card (typeA A r) = 2 ^ r * Nat.card A) ∧
    ∀ r, (∃ a : A, -a ≠ a) → Nat.card (typeA A r) = 2 * (2 ^ r * Nat.card A) :=
  ⟨card_typeB, fun r h => card_typeA_of_neg h r, fun r ⟨_, h⟩ => card_typeA h r⟩

/-- If every element of `A` is its own negative, `typeA A r` is the group of translations. -/
private theorem mem_typeA_iff (hA : ∀ a : A, -a = a) {r : ℕ}
    {σ : Equiv.Perm (A × (Fin r → ZMod 2))} :
    σ ∈ typeA A r ↔ ∃ v, ∀ p, σ p = v + p := by
  constructor
  · rintro ⟨a, b, h | h⟩ <;> refine ⟨(a, b), fun p => ?_⟩ <;> rw [h]
    · rfl
    · rw [sub_eq_add_neg, hA]; rfl
  · rintro ⟨v, h⟩
    exact ⟨v.1, v.2, Or.inl h⟩

/-- If every element of `A` is its own negative, `typeB A s` is the group of translations. -/
private theorem mem_typeB_iff (hA : ∀ a : A, -a = a) {s : ℕ}
    {σ : Equiv.Perm (A × (Fin (s + 1) → ZMod 2))} :
    σ ∈ typeB A s ↔ ∃ v, ∀ p, σ p = v + p := by
  have h1 : ∀ (b : Fin (s + 1) → ZMod 2) (a u : A), (if b 0 = 0 then a + u else a - u) = a + u :=
    fun b a u => by split_ifs <;> simp only [sub_eq_add_neg, hA]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), fun p => by rw [h, h1]; rfl⟩
  · rintro ⟨v, h⟩
    exact ⟨v.1, v.2, fun p => by rw [h, h1]; rfl⟩

/-- **When the types coincide.**  An action of type A and an action of type B, for any abelian
groups `A` and `A'`, are permutation-isomorphic if and only if every element of `A` is its own
negative and the groups `A × F_2^r` and `A' × F_2^(s+1)` are isomorphic.  Both actions then consist
of the translations of an elementary abelian `2`-group. -/
theorem permIso_typeA_typeB_iff {A' : Type*} [AddCommGroup A'] (r s : ℕ) :
    PermIso (typeA A r) (typeB A' s) ↔
      (∀ a : A, -a = a) ∧ Nonempty (A × (Fin r → ZMod 2) ≃+ A' × (Fin (s + 1) → ZMod 2)) := by
  constructor
  · rintro ⟨e, he⟩
    have hA : ∀ a : A, -a = a := by
      let τ : Equiv.Perm (A × (Fin r → ZMod 2)) := Equiv.prodCongr (Equiv.neg A) (Equiv.refl _)
      have h1 : e.permCongr τ ∈ typeB A' s := (he τ).1 ⟨0, 0, Or.inr fun p => by
        rw [zero_sub, zero_add]; rfl⟩
      have h2 : e.permCongr τ (e 0) = e 0 := by
        rw [Equiv.permCongr_apply, e.symm_apply_apply]
        exact congrArg e (Prod.ext neg_zero rfl)
      have h3 : e.permCongr τ = 1 := (typeB_regular (e 0) (e 0)).unique ⟨h1, h2⟩
        ⟨one_mem _, rfl⟩
      intro a
      have h4 := congrArg (fun ρ : Equiv.Perm _ => ρ (e (a, 0))) h3
      simp only [Equiv.permCongr_apply, e.symm_apply_apply, Equiv.Perm.one_apply] at h4
      exact congrArg Prod.fst (e.injective h4)
    have hself : ∀ v : A × (Fin r → ZMod 2), v + v = 0 := fun v => by
      refine Prod.ext ?_ (ZModModule.add_self _)
      change v.1 + v.1 = 0
      nth_rewrite 1 [← hA v.1]
      exact neg_add_cancel _
    have hA' : ∀ a : A', -a = a := by
      intro a
      obtain ⟨v, hv⟩ := (mem_typeA_iff hA).1 ((he (e.symm.permCongr (typeBElt a (0 : Fin (s + 1) →
        ZMod 2)))).2 (by
          convert typeBElt_mem a (0 : Fin (s + 1) → ZMod 2)
          ext1 p
          simp [Equiv.permCongr_apply]))
      have h1 : ∀ q, typeBElt a (0 : Fin (s + 1) → ZMod 2) q = e (v + e.symm q) := fun q => by
        rw [← hv, Equiv.permCongr_apply, Equiv.symm_symm, e.apply_symm_apply, e.apply_symm_apply]
      have h2 : typeBElt a (0 : Fin (s + 1) → ZMod 2) (typeBElt a 0 0) = 0 := by
        rw [h1, h1, e.symm_apply_apply, ← add_assoc, hself, zero_add, e.apply_symm_apply]
      have h3 : a + (a + 0) = 0 := congrArg Prod.fst h2
      rw [add_zero] at h3
      exact neg_eq_of_add_eq_zero_left h3
    refine ⟨hA, ⟨AddEquiv.mk' ((Equiv.addRight (e.symm 0)).trans e) fun v w => ?_⟩⟩
    have h1 : ∀ v, ∃ v', ∀ p, e (v + p) = v' + e p := fun v => by
      obtain ⟨v', h⟩ := (mem_typeB_iff hA').1
        ((he (Equiv.addLeft v)).1 ((mem_typeA_iff hA).2 ⟨v, fun _ => rfl⟩))
      exact ⟨v', fun p => by rw [← h, Equiv.permCongr_apply, e.symm_apply_apply]; rfl⟩
    obtain ⟨v', hv⟩ := h1 v
    change e (v + w + e.symm 0) = e (v + e.symm 0) + e (w + e.symm 0)
    rw [add_assoc, hv, hv, e.apply_symm_apply, add_zero]
  · rintro ⟨hA, ⟨φ⟩⟩
    have hA' : ∀ a : A', -a = a := by
      intro a
      have h1 : -φ.symm (a, 0) = φ.symm (a, 0) :=
        Prod.ext (hA _) (ZModModule.neg_eq_self _)
      rw [← map_neg] at h1
      exact congrArg Prod.fst (φ.symm.injective h1)
    refine ⟨φ.toEquiv, fun σ => ?_⟩
    rw [mem_typeA_iff hA, mem_typeB_iff hA']
    constructor
    · rintro ⟨v, h⟩
      refine ⟨φ v, fun p => ?_⟩
      rw [Equiv.permCongr_apply, h]
      exact (map_add φ _ _).trans (congrArg _ (φ.apply_symm_apply p))
    · rintro ⟨v, h⟩
      refine ⟨φ.symm v, fun p => φ.injective ?_⟩
      have h1 := h (φ p)
      rw [Equiv.permCongr_apply] at h1
      rw [map_add, φ.apply_symm_apply]
      exact (congrArg (fun q => φ (σ q)) (φ.symm_apply_apply p)).symm.trans h1

end Comparison

section Classify

/-- **Recognition of the types.**  `Γ` acts faithfully and transitively on `2^r m` points, `m` odd,
and `M` is an abelian subgroup of order `m` that contains all squares; every element of `Γ` commutes
with `M` or inverts it (`hdich`); an element that commutes with `M` and has a fixed point is `1`
(`hC`); and for every transitive abelian subgroup the inversion at `x₀` belongs to `Γ` (`hι`).  Then
the action is of type A or of type B for an abelian group of order `m`. -/
private theorem classify_group.{u, v} {Γ : Type u} {X : Type v} [Group Γ] [Fintype X]
    [MulAction Γ X]
    [FaithfulSMul Γ X] [MulAction.IsPretransitive Γ X] (x₀ : X) (M : Subgroup Γ) {m r : ℕ}
    (hm : Odd m) (hMcard : Nat.card M = m) (hN : Fintype.card X = 2 ^ r * m)
    (hMcomm : ∀ u ∈ M, ∀ v ∈ M, u * v = v * u) (hsq : ∀ g : Γ, g ^ 2 ∈ M)
    (hdich : ∀ g : Γ, (∀ u ∈ M, g * u = u * g) ∨ (∀ u ∈ M, g * u = u⁻¹ * g))
    (hC : ∀ c : Γ, (∀ u ∈ M, c * u = u * c) → ∀ x : X, c • x = x → c = 1)
    (hι : ∀ C : Subgroup Γ, (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → (∀ x : X, ∃ c ∈ C, c • x₀ = x) →
      ∃ ι : Γ, ∀ c ∈ C, ι • c • x₀ = c⁻¹ • x₀)
    (S : Subgroup (Equiv.Perm X)) (hS : ∀ σ, σ ∈ S ↔ ∃ g : Γ, ∀ x, σ x = g • x) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A), Fintype.card A = m ∧
      (PermIso S (typeA A r) ∨ ∃ s, r = s + 1 ∧ PermIso S (typeB A s)) := by
  classical
  have hfinΓ : Finite Γ := Finite.of_injective
      (MulAction.toPerm (β := X)) MulAction.toPerm_injective
  have hmpos : 0 < m := hm.pos
  have hodd : ∀ u ∈ M, u ^ 2 = 1 → u = 1 := by
    intro u hu h
    have h1 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one h
    have h2 : orderOf u ∣ m := by
      rw [← hMcard]; exact Subgroup.orderOf_dvd_natCard M hu
    have h3 : orderOf u ∣ Nat.gcd 2 m := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hm), Nat.dvd_one] at h3
    exact orderOf_eq_one_iff.1 h3
  have hpowm : ∀ u ∈ M, u ^ m = 1 := by
    intro u hu
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [← hMcard]; exact Subgroup.orderOf_dvd_natCard M hu
  -- the centraliser of `M`
  let C : Subgroup Γ :=
    { carrier := {c | ∀ u ∈ M, c * u = u * c}
      mul_mem' := fun {a b} ha hb u hu => by rw
          [mul_assoc, hb u hu, ← mul_assoc, ha u hu, mul_assoc]
      one_mem' := fun u _ => by simp
      inv_mem' := fun {a} ha u hu => by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha u hu, mul_assoc, mul_inv_cancel, mul_one] }
  have hCm : ∀ c, c ∈ C ↔ ∀ u ∈ M, c * u = u * c := fun c => Iff.rfl
  have hMC : M ≤ C := fun u hu v hv => hMcomm u hu v hv
  have hCcomm : ∀ c ∈ C, ∀ d ∈ C, c * d = d * c := by
    intro c hc d hd
    set z := c * d * c⁻¹ * d⁻¹ with hz
    have hzM : z ∈ M := by
      have : z = (c * d) ^ 2 * (d⁻¹ * c⁻¹ * d) ^ 2 * d⁻¹ ^ 2 := by rw [hz]; simp
          [pow_two, mul_assoc]
      rw [this]; exact M.mul_mem (M.mul_mem (hsq _) (hsq _)) (hsq _)
    have h1 : c * d = z * d * c := by rw [hz]; group
    have h2 : c ^ 2 * d = d * c ^ 2 := ((hCm d).1 hd _ (hsq c)).symm
    have h3 : c * z = z * c := (hCm c).1 hc z hzM
    have h4 : c ^ 2 * d = z ^ 2 * (d * c ^ 2) := by
      calc c ^ 2 * d = c * (c * d) := by rw [pow_two, mul_assoc]
        _ = (c * z) * (d * c) := by rw [h1]; simp only [mul_assoc]
        _ = z * (c * d) * c := by rw [h3]; simp only [mul_assoc]
        _ = z ^ 2 * (d * c ^ 2) := by rw [h1]; simp only [pow_two, mul_assoc]
    have h5 : z ^ 2 = 1 := by
      rw [h2] at h4
      exact mul_right_cancel (h4.symm.trans (one_mul _).symm)
    rw [h1, hodd z hzM h5, one_mul]
  -- the involutions of `C`
  let I : Subgroup Γ :=
    { carrier := {s | s ∈ C ∧ s ^ 2 = 1}
      mul_mem' := fun {a b} ha hb => ⟨C.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hCcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨C.one_mem, one_pow 2⟩
      inv_mem' := fun {a} ha => ⟨C.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hIC : I ≤ C := fun s hs => hs.1
  have hdecomp : ∀ c ∈ C, ∃ u ∈ M, ∃ s ∈ I, c = u * s := by
    intro c hc
    obtain ⟨n, hn⟩ := hm
    refine ⟨c ^ (m + 1), ?_, c ^ m, ⟨C.pow_mem hc _, ?_⟩, ?_⟩
    · rw [show m + 1 = 2 * (n + 1) by omega, pow_mul]; exact M.pow_mem (hsq c) _
    · rw [← pow_mul, mul_comm, pow_mul]; exact hpowm _ (hsq c)
    · have := hpowm _ (hsq c)
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_add, pow_mul, this, one_mul, pow_one]
  have hunique : ∀ u ∈ M, ∀ u' ∈ M, ∀ s ∈ I, ∀ s' ∈ I, u * s = u' * s' → u = u' ∧ s = s' := by
    intro u hu u' hu' s hs s' hs' h
    have h1 : u'⁻¹ * u = s' * s⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
    have h2 : u'⁻¹ * u = 1 := hodd _ (M.mul_mem (M.inv_mem hu') hu) (by
      rw [h1]; exact (I.mul_mem hs' (I.inv_mem hs)).2)
    have h3 : u = u' := (inv_mul_eq_one.1 h2).symm
    exact ⟨h3, by rw [h3] at h; exact mul_left_cancel h⟩
  have hCsemi : ∀ c ∈ C, ∀ d ∈ C, ∀ x : X, c • x = d • x → c = d := by
    intro c hc d hd x h
    have h1 : (d⁻¹ * c) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have := hC (d⁻¹ * c) (C.mul_mem (C.inv_mem hd) hc) x h1
    exact (inv_mul_eq_one.1 this).symm
  have hIp : IsPGroup 2 I := fun q => ⟨1, Subtype.ext (by simpa using q.2.2)⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 hIp
  obtain ⟨ψ⟩ := exists_equiv_F2 (A := I) (fun a => Subtype.ext a.2.2) hk
  let _ : CommGroup M :=
    { (inferInstance : Group M) with
      mul_comm := fun a b => Subtype.ext (hMcomm a a.2 b b.2) }
  have : Fintype (Additive M) := Fintype.ofFinite _
  have hcardA : Fintype.card (Additive M) = m := by
    rw [← Nat.card_eq_fintype_card]; exact hMcard
  refine ⟨Additive M, inferInstance, this, hcardA, ?_⟩
  by_cases ht : ∀ x : X, ∃ c ∈ C, c • x₀ = x
  · -- `C` is transitive: type A
    left
    let f : M × I → X := fun p => (p.1.1 * p.2.1) • x₀
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨u, s⟩ ⟨u', s'⟩ h
        have h1 := hCsemi _ (C.mul_mem (hMC u.2) (hIC s.2)) _ (C.mul_mem (hMC u'.2) (hIC s'.2)) x₀ h
        obtain ⟨h2, h3⟩ := hunique _ u.2 _ u'.2 _ s.2 _ s'.2 h1
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
      · intro x
        obtain ⟨c, hc, rfl⟩ := ht x
        obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp c hc
        exact ⟨(⟨u, hu⟩, ⟨s, hs⟩), rfl⟩
    have hkr : k = r := by
      have h1 := Nat.card_congr (Equiv.ofBijective f hf)
      rw [Nat.card_prod, hMcard, hk, Nat.card_eq_fintype_card, hN, mul_comm] at h1
      exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hmpos h1)
    subst hkr
    let e : X ≃ Additive M × (Fin k → ZMod 2) := (Equiv.ofBijective f hf).symm.trans
      (Equiv.prodCongr Additive.ofMul (ψ.toEquiv.trans Multiplicative.toAdd))
    have he : ∀ (u : M) (s : I), e ((u.1 * s.1) • x₀) = (Additive.ofMul u, (ψ s).toAdd) := by
      intro u s
      change (Equiv.prodCongr Additive.ofMul (ψ.toEquiv.trans Multiplicative.toAdd))
        ((Equiv.ofBijective f hf).symm (f (u, s))) = _
      rw [Equiv.ofBijective_symm_apply_apply]; rfl
    obtain ⟨ι, hι⟩ := hι C hCcomm ht
    have hι' : ∀ (u : M) (s : I), ι • (u.1 * s.1) • x₀ = (u⁻¹.1 * s.1) • x₀ := by
      intro u s
      rw [hι _ (C.mul_mem (hMC u.2) (hIC s.2)), mul_inv_rev,
        hCcomm _ (C.inv_mem (hIC s.2)) _ (C.inv_mem (hMC u.2))]
      have : (s.1)⁻¹ = s.1 := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact s.2.2)
      rw [this]; rfl
    have hact : ∀ (a u : M) (b s : I), (a.1 * b.1) • (u.1 * s.1) • x₀
        = ((a * u).1 * (b * s).1) • x₀ := by
      intro a u b s
      rw [smul_smul]
      congr 1
      have : b.1 * u.1 = u.1 * b.1 := (hCm _).1 (hIC b.2) _ u.2
      calc a.1 * b.1 * (u.1 * s.1) = a.1 * (b.1 * u.1) * s.1 := by group
        _ = _ := by rw [this]; simp only [Subgroup.coe_mul]; group
    refine ⟨e, fun σ => ?_⟩
    rw [hS]
    constructor
    · rintro ⟨g, hg⟩
      rcases hdich g with h | h
      · obtain ⟨a, ha, b, hb, hab⟩ := hdecomp g h
        refine ⟨Additive.ofMul ⟨a, ha⟩, (ψ ⟨b, hb⟩).toAdd, Or.inl fun p => ?_⟩
        obtain ⟨x, rfl⟩ := e.surjective p
        obtain ⟨⟨u, s⟩, rfl⟩ := hf.surjective x
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hg, hab]
        change e ((a * b) • (u.1 * s.1) • x₀) = _
        rw [hact ⟨a, ha⟩ u ⟨b, hb⟩ s, he, he, map_mul ψ]; rfl
      · have h' : g * ι ∈ C := by
          intro u hu
          have h1 : ι * u = u⁻¹ * ι := by
            apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
            intro x
            obtain ⟨⟨v, s⟩, rfl⟩ := hf.surjective x
            change (ι * u) • (v.1 * s.1) • x₀ = (u⁻¹ * ι) • (v.1 * s.1) • x₀
            have e1 : (ι * u) • (v.1 * s.1) • x₀ = ι • ((⟨u, hu⟩ * v : M).1 * s.1) • x₀ := by
              rw [mul_smul, smul_smul u]; simp only [Subgroup.coe_mul, mul_assoc]
            have e2 : (u⁻¹ * ι) • (v.1 * s.1) • x₀ = (u⁻¹ * (v⁻¹.1 * s.1)) • x₀ := by
              rw [mul_smul, hι', smul_smul]
            rw [e1, hι', e2, mul_inv]
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
          rw [mul_assoc, h1, ← mul_assoc, h _ (M.inv_mem hu), inv_inv, mul_assoc]
        obtain ⟨a, ha, b, hb, hab⟩ := hdecomp _ h'
        refine ⟨Additive.ofMul ⟨a, ha⟩, (ψ ⟨b, hb⟩).toAdd, Or.inr fun p => ?_⟩
        obtain ⟨x, rfl⟩ := e.surjective p
        obtain ⟨⟨u, s⟩, rfl⟩ := hf.surjective x
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hg]
        have h3 : g • f (u, s) = (a * b) • (u⁻¹.1 * s.1) • x₀ := by
          rw [← hab, mul_smul, hι', inv_inv]
        rw [h3, hact ⟨a, ha⟩ u⁻¹ ⟨b, hb⟩ s, he]
        change _ = (_ - (e ((u.1 * s.1) • x₀)).1, _ + (e ((u.1 * s.1) • x₀)).2)
        rw [he, map_mul ψ, sub_eq_add_neg]; rfl
    · rintro ⟨a, b, h⟩
      obtain ⟨b', hb'⟩ := ψ.surjective (Multiplicative.ofAdd b)
      have hσ : ∀ x, e (σ x) = e.permCongr σ (e x) := fun x => by
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases h with h | h
      · refine ⟨a.toMul.1 * b'.1, fun x => ?_⟩
        obtain ⟨⟨u, s⟩, rfl⟩ := hf.surjective x
        apply e.injective
        rw [hσ, h]
        change (_ + (e ((u.1 * s.1) • x₀)).1, _ + (e ((u.1 * s.1) • x₀)).2)
          = e ((a.toMul.1 * b'.1) • (u.1 * s.1) • x₀)
        rw [hact, he, he, map_mul ψ, hb']; rfl
      · refine ⟨a.toMul.1 * b'.1 * ι, fun x => ?_⟩
        obtain ⟨⟨u, s⟩, rfl⟩ := hf.surjective x
        apply e.injective
        rw [hσ, h, mul_smul]
        change (_ - (e ((u.1 * s.1) • x₀)).1, _ + (e ((u.1 * s.1) • x₀)).2)
          = e ((a.toMul.1 * b'.1) • ι • (u.1 * s.1) • x₀)
        rw [hι', hact, he, he, map_mul ψ, hb', sub_eq_add_neg]; rfl
  · -- `C` is not transitive: type B
    right
    obtain ⟨τ, hτ⟩ : ∃ τ : Γ, τ ∉ C := by
      by_contra hcon
      push Not at hcon
      apply ht
      intro x
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ x₀ x
      exact ⟨g, hcon g, hg⟩
    have hinv : ∀ g ∉ C, ∀ u ∈ M, g * u = u⁻¹ * g := fun g hg =>
      (hdich g).resolve_left hg
    have hinvol : ∀ g ∉ C, g ^ 2 = 1 := by
      intro g hg
      apply hodd _ (hsq g)
      have h1 := hinv g hg _ (hsq g)
      have h2 : g ^ 2 = (g ^ 2)⁻¹ := by
        apply mul_right_cancel (b := g)
        rw [← h1]; group
      calc (g ^ 2) ^ 2 = g ^ 2 * g ^ 2 := pow_two _
        _ = g ^ 2 * (g ^ 2)⁻¹ := by rw [← h2]
        _ = 1 := mul_inv_cancel _
    have hττ : τ * τ = 1 := by rw [← pow_two]; exact hinvol τ hτ
    have hmulC : ∀ g ∉ C, g * τ ∈ C := by
      intro g hg u hu
      rw [mul_assoc, hinv τ hτ u hu, ← mul_assoc, hinv g hg _ (M.inv_mem hu), inv_inv, mul_assoc]
    have hτI : ∀ s ∈ I, τ * s = s * τ := by
      intro s hs
      have h1 : τ * s ∉ C := fun h => hτ (by
        have := C.mul_mem h (C.inv_mem (hIC hs))
        rwa [mul_assoc, mul_inv_cancel, mul_one] at this)
      have h2 := hinvol _ h1
      have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hs.2)
      have h3 : (τ * s)⁻¹ = τ * s := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact h2)
      rw [← h3, mul_inv_rev, hs', inv_eq_of_mul_eq_one_left hττ]
    have hneC : ∀ c ∈ C, c * τ ∉ C := fun c hc h => hτ (by
      have := C.mul_mem (C.inv_mem hc) h
      rwa [inv_mul_cancel_left] at this)
    -- powers of `τ`
    let t : ZMod 2 → Γ := fun a => if a = 0 then 1 else τ
    have ht0 : t 0 = 1 := by simp [t]
    have ht1 : t 1 = τ := by simp [t]
    have hx₀ : ∀ c ∈ C, c • x₀ ≠ τ • x₀ := by
      intro c hc h
      apply ht
      intro x
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x₀ x
      by_cases hg : g ∈ C
      · exact ⟨g, hg, rfl⟩
      · refine ⟨g * τ * c, C.mul_mem (hmulC g hg) hc, ?_⟩
        rw [mul_smul, h, smul_smul, mul_assoc, hττ, mul_one]
    let f : M × ZMod 2 × I → X := fun p => (p.1.1 * p.2.2.1 * t p.2.1) • x₀
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨u, ε, s⟩ ⟨u', ε', s'⟩ h
        have hc1 := C.mul_mem (hMC u.2) (hIC s.2)
        have hc2 := C.mul_mem (hMC u'.2) (hIC s'.2)
        have h : (u.1 * s.1 * t ε) • x₀ = (u'.1 * s'.1 * t ε') • x₀ := h
        rw [mul_smul, mul_smul _ (t ε')] at h
        have hεε : ε = ε' := by
          rcases zmod2_cases ε with rfl | rfl <;> rcases zmod2_cases ε' with rfl | rfl
          · rfl
          · exfalso
            rw [ht0, ht1, one_smul] at h
            apply hx₀ _ (C.mul_mem (C.inv_mem hc2) hc1)
            rw [mul_smul, h, inv_smul_smul]
          · exfalso
            rw [ht0, ht1, one_smul] at h
            apply hx₀ _ (C.mul_mem (C.inv_mem hc1) hc2)
            rw [mul_smul, ← h, inv_smul_smul]
          · rfl
        subst hεε
        obtain ⟨h2, h3⟩ := hunique _ u.2 _ u'.2 _ s.2 _ s'.2 (hCsemi _ hc1 _ hc2 _ h)
        rw [Subtype.ext h2, Subtype.ext h3]
      · intro x
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x₀ x
        by_cases hg : g ∈ C
        · obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp g hg
          exact ⟨(⟨u, hu⟩, 0, ⟨s, hs⟩), by simp [f, ht0]⟩
        · obtain ⟨u, hu, s, hs, h⟩ := hdecomp _ (hmulC g hg)
          refine ⟨(⟨u, hu⟩, 1, ⟨s, hs⟩), ?_⟩
          change (u * s * t 1) • x₀ = g • x₀
          rw [ht1, ← h, mul_assoc, hττ, mul_one]
    have hkr : r = k + 1 := by
      have h1 := Nat.card_congr (Equiv.ofBijective f hf)
      rw [Nat.card_prod, Nat.card_prod, hMcard, hk, Nat.card_zmod, Nat.card_eq_fintype_card, hN,
        mul_comm m, ← pow_succ'] at h1
      exact (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hmpos h1)).symm
    refine ⟨k, hkr, ?_⟩
    let e : X ≃ Additive M × (Fin (k + 1) → ZMod 2) := (Equiv.ofBijective f hf).symm.trans
      (Equiv.prodCongr Additive.ofMul ((Equiv.prodCongr (Equiv.refl _)
        (ψ.toEquiv.trans Multiplicative.toAdd)).trans (Fin.consEquiv fun _ => ZMod 2)))
    have he : ∀ (u : M) (ε : ZMod 2) (s : I), e ((u.1 * s.1 * t ε) • x₀)
        = (Additive.ofMul u, Fin.cons ε (ψ s).toAdd) := by
      intro u ε s
      change (Equiv.prodCongr Additive.ofMul ((Equiv.prodCongr (Equiv.refl _)
        (ψ.toEquiv.trans Multiplicative.toAdd)).trans (Fin.consEquiv fun _ => ZMod 2)))
        ((Equiv.ofBijective f hf).symm (f (u, ε, s))) = _
      rw [Equiv.ofBijective_symm_apply_apply]; rfl
    have hcons : ∀ (β ε : ZMod 2) (b s : Fin k → ZMod 2),
        (Fin.cons β b + Fin.cons ε s : Fin (k + 1) → ZMod 2) = Fin.cons (β + ε) (b + s) := by
      intro β ε b s
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have htt : ∀ β ε, t β * t ε = t (β + ε) := by
      intro β ε
      rcases zmod2_cases β with rfl | rfl <;> rcases zmod2_cases ε with rfl | rfl <;>
        simp [ht0, ht1, h11, hττ]
    have htI : ∀ β, ∀ s ∈ I, t β * s = s * t β := by
      intro β s hs
      rcases zmod2_cases β with rfl | rfl
      · simp [ht0]
      · rw [ht1]; exact hτI s hs
    -- the group element `a b τ^β` acts by the type B formula
    have hact : ∀ (a u : M) (b s : I) (β ε : ZMod 2),
        e ((a.1 * b.1 * t β) • (u.1 * s.1 * t ε) • x₀)
          = (if β = 0 then Additive.ofMul a + Additive.ofMul u else
              Additive.ofMul a - Additive.ofMul u,
            Fin.cons β (ψ b).toAdd + Fin.cons ε (ψ s).toAdd) := by
      intro a u b s β ε
      have hbu : ∀ v ∈ M, b.1 * v = v * b.1 := fun v hv => (hCm _).1 (hIC b.2) _ hv
      have key : ∀ v : M, t β * u.1 = v.1 * t β →
          (a.1 * b.1 * t β) • (u.1 * s.1 * t ε) • x₀ =
              ((a * v).1 * (b * s).1 * t (β + ε)) • x₀ := by
        intro v hv
        rw [smul_smul]
        congr 1
        calc a.1 * b.1 * t β * (u.1 * s.1 * t ε)
            = a.1 * b.1 * (t β * u.1) * s.1 * t ε := by group
          _ = a.1 * (b.1 * v.1) * (t β * s.1) * t ε := by rw [hv]; group
          _ = a.1 * v.1 * (b.1 * s.1) * (t β * t ε) := by
              rw [hbu _ v.2, htI _ _ s.2]; group
          _ = _ := by rw [htt]; rfl
      rw [hcons]
      rcases zmod2_cases β with rfl | rfl
      · rw [key u (by rw [ht0]; simp), he, map_mul ψ]; rfl
      · rw [key u⁻¹ (by rw [ht1]; exact hinv τ hτ _ u.2), he, map_mul ψ]
        simp only [one_ne_zero, ite_false, sub_eq_add_neg]; rfl
    refine ⟨e, fun σ => ?_⟩
    rw [hS]
    have hgen : ∀ g : Γ, ∃ (a : M) (β : ZMod 2) (b : I), g = a.1 * b.1 * t β := by
      intro g
      by_cases hg : g ∈ C
      · obtain ⟨u, hu, s, hs, rfl⟩ := hdecomp g hg
        exact ⟨⟨u, hu⟩, 0, ⟨s, hs⟩, by simp [ht0]⟩
      · obtain ⟨u, hu, s, hs, h⟩ := hdecomp _ (hmulC g hg)
        exact ⟨⟨u, hu⟩, 1, ⟨s, hs⟩, by rw [ht1]; change g = u * s * τ; rw [← h, mul_assoc, hττ,
            mul_one]⟩
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨a, β, b, rfl⟩ := hgen g
      refine ⟨Additive.ofMul a, Fin.cons β (ψ b).toAdd, fun p => ?_⟩
      obtain ⟨x, rfl⟩ := e.surjective p
      obtain ⟨⟨u, ε, s⟩, rfl⟩ := hf.surjective x
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hg]
      change e ((a.1 * b.1 * t β) • (u.1 * s.1 * t ε) • x₀)
        = (if (Fin.cons β (ψ b).toAdd : Fin (k + 1) → ZMod 2) 0 = 0
            then _ + (e ((u.1 * s.1 * t ε) • x₀)).1 else _ - (e ((u.1 * s.1 * t ε) • x₀)).1,
          _ + (e ((u.1 * s.1 * t ε) • x₀)).2)
      rw [hact, he, Fin.cons_zero]
    · rintro ⟨a, b, h⟩
      obtain ⟨b', hb'⟩ := ψ.surjective (Multiplicative.ofAdd (Fin.tail b))
      have hσ : ∀ x, e (σ x) = e.permCongr σ (e x) := fun x => by
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      refine ⟨a.toMul.1 * b'.1 * t (b 0), fun x => ?_⟩
      obtain ⟨⟨u, ε, s⟩, rfl⟩ := hf.surjective x
      apply e.injective
      rw [hσ, h]
      change (if b 0 = 0 then _ + (e ((u.1 * s.1 * t ε) • x₀)).1
          else _ - (e ((u.1 * s.1 * t ε) • x₀)).1, _ + (e ((u.1 * s.1 * t ε) • x₀)).2)
        = e ((a.toMul.1 * b'.1 * t (b 0)) • (u.1 * s.1 * t ε) • x₀)
      rw [hact, he, hb', toAdd_ofAdd, Fin.cons_self_tail]; rfl

end Classify

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ExtremalActions
