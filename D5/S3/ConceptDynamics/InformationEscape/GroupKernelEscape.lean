/- GID: D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/InformationEscape/GroupKernelEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint cosets count escaping pairs and omitted logical coordinates count survivors. -/

import D5.S3.ConceptDynamics.InformationEscape.Laws
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Pi.Lemmas

/-! Left translation parametrizes a whole indistinguishability class, even for
nonnormal subgroups. Logical coordinates on the common subgroup then count
exactly how many of these translations survive a partial observation. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape

open D5.S3.ConceptDynamics.CIRPT Finset

universe u w v t a
variable {G : Type u} [Group G] {I : Type w}

/-- The intersection includes every element when no coordinate is selected. -/
def jointSubgroup (K : I → Subgroup G) (S : Finset I) : Subgroup G :=
  ⨅ i ∈ S, K i

variable [Fintype G] [Fintype I]

open scoped Classical in
/-- Each cut reads the left coset. A homomorphism gives the same cut via its kernel. -/
abbrev cosetCatalog (K : I → Subgroup G) : Catalog.{u, 0, w}
    ⟨G, inferInstance, inferInstance⟩ where
  Index := I
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  theoremAt i := ⟨⟨Unit, inferInstance, inferInstance,
    fun _ => ⟨.cut, cutKernel (fun x : G => (x : G ⧸ K i))⟩⟩,
    ∀ x y : G, (x : G ⧸ K i) = y ↔ x⁻¹ * y ∈ K i, fun _ _ => QuotientGroup.eq⟩

private theorem agreement (K : I → Subgroup G) (i : I) (x y : G) :
    ((cosetCatalog K).theoremAt i).primitives.agrees x y ↔ x⁻¹ * y ∈ K i :=
  ⟨fun h => QuotientGroup.eq.mp (h ()), fun h _ => QuotientGroup.eq.mpr h⟩

private theorem escaped (K : I → Subgroup G) (S : Finset I) (x y : G) :
    (x, y) ∈ (cosetCatalog K).escapePairs S ↔ x ≠ y ∧ x⁻¹ * y ∈ jointSubgroup K S := by
  classical
  simp only [Catalog.escapePairs, offDiagonalPairs, mem_filter, mem_univ, true_and]
  rw [Catalog.indistinguishable_iff_forall]
  refine and_congr_right fun _ => ?_
  simp only [jointSubgroup, Subgroup.mem_iInf]
  exact forall_congr' fun i => forall_congr' fun _ => agreement K i x y

open scoped Classical in
private theorem countPairs (K : I → Subgroup G) (S : Finset I) :
    (cosetCatalog K).escapeNumerator S =
      Fintype.card G * (Fintype.card (jointSubgroup K S) - 1) := by
  let H := jointSubgroup K S
  have c : ((univ : Finset G) ×ˢ ((univ : Finset H).erase 1)).card =
      Fintype.card G * (Fintype.card H - 1) := by
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ]
  refine Eq.trans ?_ c
  symm
  apply card_bij (fun p _ => (p.1, p.1 * (p.2 : G)))
  · rintro ⟨g, k⟩ hp
    have hk := (mem_erase.mp (mem_product.mp hp).2).1
    refine (escaped K S _ _).mpr ⟨fun h => hk (Subtype.ext ?_), ?_⟩
    · exact mul_left_cancel (h.symm.trans (mul_one g).symm)
    · rw [inv_mul_cancel_left]
      exact k.property
  · rintro ⟨g, k⟩ _ ⟨x, l⟩ _ h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hne, hk⟩ := (escaped K S x y).mp hp
    refine ⟨(x, ⟨x⁻¹ * y, hk⟩), mem_product.mpr ⟨mem_univ _, mem_erase.mpr
      ⟨fun h => hne (inv_mul_eq_one.mp (congrArg Subtype.val h)), mem_univ _⟩⟩, ?_⟩
    exact Prod.ext rfl (mul_inv_cancel_left x y)

private theorem essential (K : I → Subgroup G) (i : I) :
    0 < (cosetCatalog K).uniqueCaptureCount i ↔
      ¬ jointSubgroup K ((cosetCatalog K).without i) ≤ K i := by
  let C := cosetCatalog K
  rw [Catalog.uniqueCaptureCount_pos_iff_witness]
  constructor
  · rintro ⟨x, y, _, hall, hn⟩ hle
    apply hn
    apply (agreement K i x y).mpr
    apply hle
    simp only [jointSubgroup, Subgroup.mem_iInf]
    exact fun j hj => (agreement K j x y).mp (hall j ((C.mem_without_iff _ _).mp hj))
  · intro hn
    obtain ⟨k, hk, hki⟩ := Set.not_subset.mp (show ¬ (jointSubgroup K (C.without i) :
      Set G) ⊆ K i from hn)
    change k ∈ jointSubgroup K (C.without i) at hk
    simp only [jointSubgroup, Subgroup.mem_iInf] at hk
    refine ⟨1, k, fun h => hki (h ▸ (K i).one_mem), fun j hj => ?_, ?_⟩
    · exact (agreement K j 1 k).mpr (by simpa using hk j ((C.mem_without_iff _ _).mpr hj))
    · exact fun h => hki (by simpa using (agreement K i 1 k).mp h)

open scoped Classical in
/-- Exact escape, marginal loss, completion and sharp blindness for arbitrary subgroups. -/
theorem group_hom_kernel_escape (K : I → Subgroup G) (S : Finset I) :
    let C := cosetCatalog K
    C.escapeNumerator S = Fintype.card G * (Fintype.card (jointSubgroup K S) - 1) ∧
    C.escapeRate S = ((Fintype.card (jointSubgroup K S) - 1 : ℕ) : ℚ) /
      ((Fintype.card G - 1 : ℕ) : ℚ) ∧
    (C.escapeNumerator S = 0 ↔ jointSubgroup K S = ⊥) ∧
    (∀ i : I, C.uniqueCaptureCount i = Fintype.card G *
      (Fintype.card (jointSubgroup K (C.without i)) -
        Fintype.card (jointSubgroup K C.fullIndexSet))) ∧
    (CatalogIrredundant C ↔ ∀ i : I, ¬ jointSubgroup K (C.without i) ≤ K i) ∧
    (∀ B : PrimitiveBundle.{u, v} G,
      ((C.escapePairs S).filter fun z => B.agrees z.1 z.2).card = 0 ↔
        ∀ g k : G, k ∈ jointSubgroup K S → B.agrees g (g * k) → k = 1) ∧
    ∀ L : Subgroup G, (∀ i ∈ S, L ≤ K i) →
      Fintype.card G * (Fintype.card L - 1) ≤ C.escapeNumerator S ∧
      (C.escapeNumerator S = Fintype.card G * (Fintype.card L - 1) ↔
        jointSubgroup K S = L) := by
  let C := cosetCatalog K
  have pos := Fintype.card_pos (α := G)
  have size (H : Subgroup G) := Fintype.card_pos (α := H)
  refine ⟨countPairs K S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Catalog.escapeRate, countPairs, escapeDenominator_eq]
    change _ / ((↑(Fintype.card G * (Fintype.card G - 1)) : ℚ)) = _
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr pos.ne')]
  · rw [countPairs, Nat.mul_eq_zero, or_iff_right pos.ne', ← Subgroup.card_eq_one,
      Nat.card_eq_fintype_card]
    have := size (jointSubgroup K S)
    omega
  · intro i
    have e := C.escapeNumerator_without_eq i
    rw [countPairs, countPairs] at e
    have he := size (jointSubgroup K C.fullIndexSet)
    have ha := size (jointSubgroup K (C.without i))
    rw [show Fintype.card (jointSubgroup K (C.without i)) -
        Fintype.card (jointSubgroup K C.fullIndexSet) =
        (Fintype.card (jointSubgroup K (C.without i)) - 1) -
        (Fintype.card (jointSubgroup K C.fullIndexSet) - 1) by omega,
      Nat.mul_sub, e, Nat.add_sub_cancel_left]
  · rw [catalogIrredundant_iff_forall_pos]
    exact forall_congr' (essential K)
  · intro B
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_filter]
    constructor
    · intro h g k hk hb
      by_contra ne
      apply h (g, g * k)
      exact ⟨(escaped K S _ _).mpr ⟨fun e =>
        ne (mul_left_cancel (e.symm.trans (mul_one g).symm)), by simpa using hk⟩, hb⟩
    · rintro h ⟨x, y⟩ hp
      obtain ⟨he, hb⟩ := hp
      obtain ⟨ne, hk⟩ := (escaped K S x y).mp he
      exact ne (inv_mul_eq_one.mp (h x _ hk (by simpa using hb)))
  · intro L h
    have le : L ≤ jointSubgroup K S := le_iInf fun i => le_iInf (h i)
    have hc := Subgroup.card_le_of_le le
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    rw [countPairs, Nat.mul_right_inj pos.ne']
    refine ⟨Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hc _), fun e => ?_, ?_⟩
    · apply Eq.symm
      apply Subgroup.eq_of_le_of_card_ge le
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have := size L
      omega
    · rintro rfl
      rfl

variable {J : Type t} {A : Type a} [MulOneClass A]

/-- Combine the local cosets with one homomorphism kernel per logical coordinate. -/
def combined (K : I → Subgroup G) (f : J → G →* A) : I ⊕ J → Subgroup G :=
  Sum.elim K (fun j => (f j).ker)

omit [Fintype G] in
private theorem retained (K : I → Subgroup G) (f : J → G →* A)
    (T : Finset J) (x : G) :
    x ∈ jointSubgroup (combined K f) (univ.disjSum T) ↔
      x ∈ jointSubgroup K univ ∧ ∀ j ∈ T, f j x = 1 := by
  simp only [jointSubgroup, Subgroup.mem_iInf, mem_univ, forall_true_left]
  constructor
  · intro h
    exact ⟨fun i => h (.inl i) (inl_mem_disjSum.mpr (mem_univ _)),
      fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj)⟩
  · rintro ⟨h, g⟩ (i | j) hm
    · exact h i
    · exact g j (inr_mem_disjSum.mp hm)

variable [Fintype J]

omit [Fintype G] in
private theorem omittedCard (K : I → Subgroup G) (f : J → G →* A)
    (hf : Function.Bijective (fun x : jointSubgroup K univ => fun j => f j x))
    (T : Finset J) :
    Nat.card (jointSubgroup (combined K f) (univ.disjSum T)) =
      Nat.card A ^ (Fintype.card J - T.card) := by
  classical
  let H := jointSubgroup (combined K f) (univ.disjSum T)
  let read : H → (↥(Tᶜ) → A) := fun x j => f j x
  have bij : Function.Bijective read := by
    constructor
    · intro x y e
      obtain ⟨hx, tx⟩ := (retained K f T x).mp x.property
      obtain ⟨hy, ty⟩ := (retained K f T y).mp y.property
      apply Subtype.ext
      suffices (⟨x.val, hx⟩ : jointSubgroup K univ) = ⟨y.val, hy⟩ from
        congrArg (fun z : jointSubgroup K univ => z.val) this
      apply hf.1
      funext j
      by_cases hj : j ∈ T
      · exact (tx j hj).trans (ty j hj).symm
      · exact congrFun e ⟨j, mem_compl.mpr hj⟩
    · intro z
      obtain ⟨x, hx⟩ := hf.2 (fun j => if h : j ∈ T then 1 else z ⟨j, mem_compl.mpr h⟩)
      refine ⟨⟨x, (retained K f T x).mpr ⟨x.property, ?_⟩⟩, ?_⟩
      · intro j hj
        exact (congrFun hx j).trans (dite_eq_left hj)
      · funext j
        exact (congrFun hx j).trans (dite_eq_right (mem_compl.mp j.property))
  rw [Nat.card_congr (Equiv.ofBijective read bij), Nat.card_fun,
    Nat.card_eq_fintype_card (α := ↥(Tᶜ)), Fintype.card_coe, card_compl]

private theorem missed (K : I → Subgroup G) (i : I) (g : G) :
    g ∈ jointSubgroup K ((cosetCatalog K).without i) ↔ ∀ j, j ≠ i → g ∈ K j := by
  simp only [jointSubgroup, Subgroup.mem_iInf]
  exact forall_congr' fun j => imp_congr_left ((cosetCatalog K).mem_without_iff i j)

private theorem localTest (K : I → Subgroup G) (f : J → G →* A)
    (i : I) (matchWord : ∀ g ∈ jointSubgroup K ((cosetCatalog K).without i),
      ∃ l : jointSubgroup K univ, ∀ j, f j l = f j g) :
    jointSubgroup (combined K f) ((cosetCatalog (combined K f)).without (.inl i)) ≤
      combined K f (.inl i) ↔ jointSubgroup K ((cosetCatalog K).without i) ≤ K i := by
  constructor
  · intro h g hg
    obtain ⟨l, hl⟩ := matchWord g hg
    have all : ∀ i, l.val ∈ K i := by
      simpa only [jointSubgroup, Subgroup.mem_iInf, mem_univ, forall_true_left] using l.property
    have hc : g * l.val⁻¹ ∈ K i := by
      apply h
      apply (missed _ _ _).mpr
      rintro (k | j) ne
      · exact (K k).mul_mem ((missed K i g).mp hg k (fun e => ne (congrArg Sum.inl e)))
          ((K k).inv_mem (all k))
      · change g * l.val⁻¹ ∈ (f j).ker
        rw [← div_eq_mul_inv, MonoidHom.div_mem_ker_iff]
        exact (hl j).symm
    simpa using (K i).mul_mem hc (all i)
  · intro h g hg
    apply h
    exact (missed K i g).mpr fun j hj =>
      (missed _ _ _).mp hg (.inl j) (fun e => hj (Sum.inl.inj e))

/-- Logical coordinates need only be bijective together on the common local subgroup.
Even if they mix with local data, every essential local observation stays essential. -/
theorem logical_subspace_completion (K : I → Subgroup G) (f : J → G →* A)
    (hf : Function.Bijective (fun x : jointSubgroup K univ => fun j => f j x))
    (T : Finset J) :
    let C := cosetCatalog (combined K f)
    let S := (univ : Finset I).disjSum T
    let d := Nat.card A
    let r := Fintype.card J
    C.escapeNumerator S = Fintype.card G * (d ^ (r - T.card) - 1) ∧
    C.escapeRate S = ((d ^ (r - T.card) - 1 : ℕ) : ℚ) / ((Fintype.card G - 1 : ℕ) : ℚ) ∧
    (C.escapeNumerator S = 0 ↔ T = univ ∨ d = 1) ∧
    (0 < C.escapeNumerator S ↔ T ≠ univ ∧ 1 < d) ∧
    C.escapeNumerator C.fullIndexSet = 0 ∧
    (∀ j : J, C.uniqueCaptureCount (.inr j) = Fintype.card G * (d - 1)) ∧
    (CatalogIrredundant C ↔ CatalogIrredundant (cosetCatalog K) ∧ (r = 0 ∨ 1 < d)) := by
  classical
  let C := cosetCatalog (combined K f)
  let d := Nat.card A
  let r := Fintype.card J
  have pos := Fintype.card_pos (α := G)
  have exactCount (U : Finset J) := (group_hom_kernel_escape.{u, max w t, 0}
    (combined K f) (univ.disjSum U)).1
  have count (U : Finset J) :
      C.escapeNumerator (univ.disjSum U) = Fintype.card G * (d ^ (r - U.card) - 1) := by
    rw [exactCount, ← Nat.card_eq_fintype_card (α :=
      ↥(jointSubgroup (combined K f) (univ.disjSum U))),
      omittedCard K f hf]
  have full : C.fullIndexSet = (univ : Finset I).disjSum (univ : Finset J) := by
    change (univ : Finset (I ⊕ J)) = _
    ext (i | j) <;> simp
  have zero : C.escapeNumerator C.fullIndexSet = 0 := by
    rw [full, count, card_univ, show r - Fintype.card J = 0 from Nat.sub_self _, pow_zero]
    simp
  have gain (j : J) : C.uniqueCaptureCount (.inr j) = Fintype.card G * (d - 1) := by
    have removed : C.without (.inr j) = (univ : Finset I).disjSum (univ.erase j) := by
      apply Finset.ext
      intro x
      rw [C.mem_without_iff]
      change I ⊕ J at x
      change x ≠ Sum.inr j ↔ x ∈ (univ : Finset I).disjSum (univ.erase j)
      cases x <;> simp
    have er : r - (univ.erase j).card = 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      have : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
      unfold r
      omega
    have e := C.escapeNumerator_without_eq (.inr j)
    rw [removed, count, er, pow_one, zero, zero_add] at e
    exact e.symm
  have positive : 0 < C.escapeNumerator (univ.disjSum T) ↔ T ≠ univ ∧ 1 < d := by
    rw [count, Nat.mul_pos_iff_of_pos_left pos, Nat.sub_pos_iff_lt]
    by_cases h : T = univ
    · subst T
      simp [r]
    · have ne : r - T.card ≠ 0 := (Nat.sub_pos_of_lt ((card_lt_iff_ne_univ T).mpr h)).ne'
      rw [one_lt_pow_iff_of_nonneg (Nat.zero_le _) ne, and_iff_right h]
  refine ⟨count T, ?_, ?_, positive, zero, gain, ?_⟩
  · have e := (group_hom_kernel_escape.{u, max w t, 0}
      (combined K f) (univ.disjSum T)).2.1
    rw [← Nat.card_eq_fintype_card (α :=
      ↥(jointSubgroup (combined K f) (univ.disjSum T))), omittedCard K f hf] at e
    exact e
  · by_cases h : T = univ
    · subst T
      exact iff_of_true (by rw [← full, zero]) (Or.inl rfl)
    · have small : T.card < r := (card_lt_iff_ne_univ T).mpr h
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) small)
      have : Finite A := Finite.of_surjective (fun x : jointSubgroup K univ => f j x)
        (fun a => let ⟨x, hx⟩ := hf.2 (fun _ => a); ⟨x, congrFun hx j⟩)
      have hd : 0 < d := Nat.card_pos
      constructor
      · intro e
        right
        by_contra ne
        exact (positive.mpr ⟨h, by omega⟩).ne' e
      · rintro (e | e)
        · exact (h e).elim
        · exact Nat.eq_zero_of_not_pos fun hh => (positive.mp hh).2.ne' e
  · have loc := (group_hom_kernel_escape.{u, w, 0} K ∅).2.2.2.2.1
    have all := catalogIrredundant_iff_forall_pos C
    have logical : (∀ j : J, 0 < C.uniqueCaptureCount (.inr j)) ↔ r = 0 ∨ 1 < d := by
      simp only [gain, Nat.mul_pos_iff_of_pos_left pos, Nat.sub_pos_iff_lt]
      constructor
      · intro h
        by_cases e : r = 0
        · exact Or.inl e
        · exact Or.inr (h (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero e)).some)
      · rintro (e | h) j
        · exact absurd e (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
        · exact h
    have each := essential (combined K f)
    have preserve (i : I) := localTest K f i fun g _ => by
      obtain ⟨l, hl⟩ := hf.2 (fun j => f j g)
      exact ⟨l, congrFun hl⟩
    rw [all, ← logical, loc]
    constructor
    · exact fun h => ⟨fun i => (each (.inl i)).mp (h _) ∘ (preserve i).mpr,
        fun j => h _⟩
    · rintro ⟨h, g⟩ (i | j)
      · exact (each _).mpr (h i ∘ (preserve i).mp)
      · exact g j

open DihedralGroup in
example : (cosetCatalog (fun _ : Unit => Subgroup.zpowers (sr (0 : ZMod 3)))).escapeNumerator
    univ = 6 := by
  classical
  let K := fun _ : Unit => Subgroup.zpowers (sr (0 : ZMod 3))
  have e : jointSubgroup K univ = K () := by simp [jointSubgroup, K]
  rw [countPairs K, ← Nat.card_eq_fintype_card (α := ↥(jointSubgroup K univ)), e,
    DihedralGroup.card]
  unfold K
  rw [Nat.card_zpowers, orderOf_sr]

example :
    let V := Fin 2 → Multiplicative (ZMod 2)
    let K := fun _ : Empty => (⊤ : Subgroup V)
    let f := Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative (ZMod 2))
    let C := cosetCatalog (combined K f)
    C.escapeNumerator (univ.disjSum ∅) = 12 ∧
    C.escapeNumerator (univ.disjSum {0}) = 4 ∧
    C.escapeNumerator C.fullIndexSet = 0 := by
  let V := Fin 2 → Multiplicative (ZMod 2)
  let K := fun _ : Empty => (⊤ : Subgroup V)
  let f := Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative (ZMod 2))
  have hf : Function.Bijective (fun x : jointSubgroup K univ => fun j => f j x) := by
    exact ⟨fun _ _ h => Subtype.ext h, fun y => ⟨⟨y, by simp [jointSubgroup, K]⟩, rfl⟩⟩
  have h := logical_subspace_completion K f hf
  refine ⟨(h ∅).1.trans ?_, (h {0}).1.trans ?_, (h ∅).2.2.2.2.1⟩ <;>
    simp [V, Nat.card_eq_fintype_card, ZMod.card]

#print axioms group_hom_kernel_escape
#print axioms logical_subspace_completion

end D5.S3.ConceptDynamics.InformationEscape.GroupKernelEscape
