/- GID: D5/S3/Observer/Separation/FixedBlockBoolean
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockBoolean
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/Observer/Separation/CapacitySensitiveSupport.dependsOn_iff_sensitive_subset]
   utility: none
   digest: Classify and count the distinct functions realized by fixed Boolean block splits. -/

import D5.S3.Observer.Separation.CapacitySensitiveSupport
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Fixed Boolean block splits over a Cartesian product with arbitrary output type. -/

set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockBoolean

open Function Finset
open D5.S3.Observer.Separation.CapacitySensitiveSupport (sensitive dependsOn_iff_sensitive_subset)

universe u v w

variable {I : Type u} {X : I → Type v} {Y : Type w}

/-- Evaluate the fixed-block two-stage composition. -/
def evaluate (b : ∀ i, X i → Bool) (H : (I → Bool) → Y) (x : ∀ i, X i) : Y :=
  H (fun i => b i (x i))

/-- The realized maps from the full Cartesian product. -/
abbrev Realized (X : I → Type v) (Y : Type w) :=
  {F : ((i : I) → X i) → Y // ∃ b H, evaluate b H = F}

private theorem evaluate_update_congr [DecidableEq I] (b : ∀ i, X i → Bool)
    (H : (I → Bool) → Y) (x : ∀ i, X i) (i : I) {a a' : X i}
    (h : b i a = b i a') :
    evaluate b H (Function.update x i a) = evaluate b H (Function.update x i a') := by
  apply congrArg H
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp [Function.update_of_ne hj]

/-- In an active block, contextual equivalence is precisely the kernel of the block bit. -/
theorem active_partition_iff [DecidableEq I] (b : ∀ i, X i → Bool)
    (H : (I → Bool) → Y) {i : I} (hi : i ∈ sensitive (evaluate b H)) (a a' : X i) :
    (∀ x, evaluate b H (Function.update x i a) = evaluate b H (Function.update x i a')) ↔
      b i a = b i a' := by
  refine ⟨?_, fun h x => evaluate_update_congr b H x i h⟩
  intro h
  by_contra hne
  obtain ⟨x, y, hxy, hF⟩ := hi
  have covers (z : X i) : b i z = b i a ∨ b i z = b i a' := by
    cases h₀ : b i a <;> cases h₁ : b i a' <;> cases h₂ : b i z <;> simp_all
  have eqBase (z : X i) :
      evaluate b H (Function.update x i z) = evaluate b H (Function.update x i a) := by
    rcases covers z with hz | hz
    · exact evaluate_update_congr b H x i hz
    · exact (evaluate_update_congr b H x i hz).trans (h x).symm
  have hy : Function.update x i (y i) = y := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, hxy j hj]
  apply hF
  simpa [hy] using (eqBase (x i)).trans (eqBase (y i)).symm

/-- A nonconstant bit split oriented by a distinguished input. -/
abbrev Split {A : Type v} (a₀ : A) := {b : A → Bool // b a₀ = false ∧ Surjective b}

/-- Every coordinate of the outer table is sensitive. -/
abbrev Essential (J : Type u) (Y : Type w) :=
  {H : (J → Bool) → Y // ∀ j, j ∈ sensitive H}

/-- One normalized split per active block, together with the reduced outer table. -/
abbrev Data (x₀ : ∀ i, X i) (Y : Type w) :=
  Σ s : Finset I, ((i : s) → Split (x₀ i)) × Essential s Y

private def bits {s : Finset I} {x₀ : ∀ i, X i}
    (b : (i : s) → Split (x₀ i)) (x : ∀ i, X i) : s → Bool :=
  fun i => (b i).val (x i)

private theorem bits_surjective {s : Finset I} {x₀ : ∀ i, X i}
    (b : (i : s) → Split (x₀ i)) : Surjective (bits b) := by
  classical
  intro z
  obtain ⟨a, ha⟩ := Surjective.piMap (fun i : s => (b i).prop.2) z
  refine ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else x₀ i, ?_⟩
  funext i
  simpa [bits, i.prop] using congrFun ha i

/-- The support recorded by reduced data is exactly the support of its evaluation. -/
theorem eval_sensitive_iff {s : Finset I} {x₀ : ∀ i, X i}
    (b : (i : s) → Split (x₀ i)) (H : Essential s Y) (i : I) :
    i ∈ sensitive (H.val ∘ bits b) ↔ i ∈ s := by
  classical
  constructor
  · rintro ⟨x, y, hxy, hdiff⟩
    by_contra hi
    apply hdiff
    apply congrArg H.val
    funext j
    simp only [bits]
    exact congrArg (b j).val (hxy j (fun e => hi (e ▸ j.prop)))
  · intro hi
    obtain ⟨z, z', hz, hd⟩ := H.prop ⟨i, hi⟩
    obtain ⟨x, hx⟩ := bits_surjective b z
    obtain ⟨y, hy⟩ := bits_surjective b z'
    refine ⟨x, Function.update x i (y i), fun j hj => by simp [Function.update_of_ne hj], ?_⟩
    have hup : bits b (Function.update x i (y i)) = z' := by
      funext j
      by_cases he : j.val = i
      · obtain rfl : j = ⟨i, hi⟩ := Subtype.ext he
        simpa [bits] using congrFun hy ⟨i, hi⟩
      · rw [← hz j (fun e => he (congrArg Subtype.val e))]
        simpa [bits, Function.update_of_ne he] using congrFun hx j
    simpa [Function.comp_apply, hx, hup] using hd

private theorem eval_partition_iff [DecidableEq I] {s : Finset I} {x₀ : ∀ i, X i}
    (b : (i : s) → Split (x₀ i)) (H : Essential s Y) (i : s) (a a' : X i) :
    (∀ x, (H.val ∘ bits b) (Function.update x i a) =
          (H.val ∘ bits b) (Function.update x i a')) ↔ (b i).val a = (b i).val a' := by
  let extb (j : I) (t : X j) : Bool := if h : j ∈ s then (b ⟨j, h⟩).val t else false
  have he : evaluate extb (H.val ∘ s.restrict) = H.val ∘ bits b := by
    funext x
    apply congrArg H.val
    funext j
    simp [extb, bits, j.prop, Finset.restrict]
  have hactive := (eval_sensitive_iff b H i).mpr i.prop
  rw [← he] at hactive ⊢
  have h := active_partition_iff extb (H.val ∘ s.restrict) hactive a a'
  simpa [extb, i.prop] using h

/-- Evaluate a reduced representation on the full product. -/
def decode {x₀ : ∀ i, X i} (d : Data x₀ Y) : (∀ i, X i) → Y :=
  d.2.2.val ∘ bits d.2.1

private theorem decode_injective (x₀ : ∀ i, X i) :
    Injective (decode (Y := Y) (x₀ := x₀)) := by
  classical
  rintro ⟨s, b, H⟩ ⟨t, c, K⟩ (he : H.val ∘ bits b = K.val ∘ bits c)
  have hst : s = t := by
    ext i
    rw [← eval_sensitive_iff b H i, ← eval_sensitive_iff c K i, he]
  subst t
  have hbc : b = c := by
    funext i
    apply Subtype.ext
    funext a
    have h₁ := eval_partition_iff b H i a (x₀ i)
    have h₂ := eval_partition_iff c K i a (x₀ i)
    rw [he, (b i).prop.1] at h₁
    rw [(c i).prop.1] at h₂
    cases hb : (b i).val a <;> cases hc : (c i).val a <;> simp_all
  subst c
  congr 1
  congr 1
  apply Subtype.ext
  funext z
  obtain ⟨x, hx⟩ := bits_surjective b z
  simpa [hx] using congrFun he x

private theorem decode_realizable {x₀ : ∀ i, X i} (d : Data x₀ Y) :
    ∃ b H, evaluate b H = decode d := by
  classical
  rcases d with ⟨s, b, H⟩
  refine ⟨fun i x => if h : i ∈ s then (b ⟨i, h⟩).val x else false,
    H.val ∘ s.restrict, ?_⟩
  funext x
  apply congrArg H.val
  funext i
  simp [bits, Finset.restrict, i.prop]

private theorem decode_exists [Finite I] (x₀ : ∀ i, X i) (F : Realized X Y) :
    ∃ d : Data x₀ Y, decode d = F.val := by
  classical
  obtain ⟨k, H, hk⟩ := F.prop
  let s := (sensitive F.val).toFinite.toFinset
  have mem_s (i : I) : i ∈ s ↔ i ∈ sensitive F.val := Set.Finite.mem_toFinset _
  let b (i : s) : Split (x₀ i) := ⟨fun x => k i x ^^ k i (x₀ i), by
    constructor
    · simp
    · intro c
      cases c with
      | false => exact ⟨x₀ i, by simp⟩
      | true =>
        obtain ⟨x, y, hs, hd⟩ := (mem_s i).mp i.prop
        have hne : k i (x i) ≠ k i (y i) := by
          intro he
          apply hd
          rw [← hk]
          apply congrArg H
          funext j
          rcases eq_or_ne j i.val with rfl | hj
          · exact he
          · exact congrArg (k j) (hs j hj)
        by_cases he : k i (x i) = k i (x₀ i)
        · exact ⟨y i, by cases h₁ : k i (x₀ i) <;> cases h₂ : k i (y i) <;> simp_all⟩
        · exact ⟨x i, by cases h₁ : k i (x₀ i) <;> cases h₂ : k i (x i) <;> simp_all⟩⟩
  have factors : FactorsThrough F.val (bits b) := by
    intro x y hxy
    let z (i : I) : X i := if i ∈ s then y i else x i
    have hxz : F.val x = F.val z := by
      rw [← hk]
      apply congrArg H
      funext i
      by_cases hi : i ∈ s
      · have hh := congrFun hxy ⟨i, hi⟩
        change (k i (x i) ^^ k i (x₀ i)) = (k i (y i) ^^ k i (x₀ i)) at hh
        simp [z, hi]
        cases h₀ : k i (x₀ i) <;> simpa [h₀] using hh
      · simp [z, hi]
    apply hxz.trans
    apply (dependsOn_iff_sensitive_subset F.val (sensitive F.val)).mpr subset_rfl
    intro i hi
    simp [z, (mem_s i).mpr hi]
  have : Nonempty Y := ⟨F.val x₀⟩
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff (f := bits b) F.val).mp factors
  have hGactive (i : s) : i ∈ sensitive G := by
    obtain ⟨x, y, hxy, hd⟩ := (mem_s i).mp i.prop
    refine ⟨bits b x, bits b y, ?_, ?_⟩
    · intro j hj
      exact congrArg (b j).val (hxy j (fun e => hj (Subtype.ext e)))
    · simpa [hG] using hd
  exact ⟨⟨s, b, ⟨G, hGactive⟩⟩, hG.symm⟩

/-- A realized function has a unique reduced, oriented representation. -/
noncomputable def dataEquiv [Finite I] (x₀ : ∀ i, X i) : Data x₀ Y ≃ Realized X Y :=
  Equiv.ofBijective (fun d => ⟨decode d, decode_realizable d⟩)
    ⟨fun _ _ h => decode_injective x₀ (congrArg Subtype.val h), fun F => by
      obtain ⟨d, hd⟩ := decode_exists x₀ F
      exact ⟨d, Subtype.ext hd⟩⟩


private noncomputable def splitEquiv {A : Type v} (a₀ : A) :
    Split a₀ ≃ {b : ({a : A // a ≠ a₀} → Bool) // b ≠ fun _ => false} := by
  classical
  let norm : {b : A → Bool // b a₀ = false} ≃ ({a : A // a ≠ a₀} → Bool) :=
    (Equiv.subtypeEquivRight fun b => by
      constructor
      · intro h; funext a; simpa only [Function.comp_apply, a.prop] using h
      · intro h; exact congrFun h ⟨a₀, rfl⟩).trans
      (Equiv.subtypePreimage (fun a : A => a = a₀) (fun _ => false))
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun b : A → Bool => b a₀ = false) Surjective).symm.trans
      (norm.subtypeEquiv ?_)
  intro b
  change Surjective b.val ↔ (fun a : {a : A // a ≠ a₀} => b.val a) ≠ fun _ => false
  constructor
  · intro hb hz
    obtain ⟨a, ha⟩ := hb true
    have hne : a ≠ a₀ := by
      rintro rfl
      exact Bool.false_ne_true (b.prop.symm.trans ha)
    have h := congrFun hz ⟨a, hne⟩
    simp [ha] at h
  · intro hn z
    cases z with
    | false => exact ⟨a₀, b.prop⟩
    | true =>
      by_contra h
      apply hn
      funext a
      cases he : b.val a <;> simp_all

private theorem card_split {A : Type v} [Fintype A] (a₀ : A) :
    Nat.card (Split a₀) = 2 ^ (Fintype.card A - 1) - 1 := by
  classical
  rw [Nat.card_congr (splitEquiv a₀), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private def restrictionEquiv [DecidableEq I] (s : Finset I) :
    {G : (I → Bool) → Y // DependsOn G (s : Set I)} ≃ ((s → Bool) → Y) where
  toFun G z := G.val (fun i => if hi : i ∈ s then z ⟨i, hi⟩ else false)
  invFun G := ⟨G ∘ s.restrict, fun _ _ h => congrArg G (funext fun i => h i i.prop)⟩
  left_inv G := by
    apply Subtype.ext
    funext x
    apply G.prop
    intro i hi
    change i ∈ s at hi
    simp [Finset.restrict, hi]
  right_inv G := by
    funext z
    apply congrArg G
    funext i
    simp [Finset.restrict, i.prop]

/-- Inclusion-exclusion count for tables that depend on all of their Boolean arguments. -/
def essentialCount (n m : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), (-1 : ℤ) ^ (n-j) * (n.choose j : ℤ) * (m : ℤ) ^ (2 ^ j)

theorem card_essential [Fintype I] [Fintype Y] :
    (Nat.card (Essential I Y) : ℤ) = essentialCount (Fintype.card I) (Fintype.card Y) := by
  classical
  let n := Fintype.card I
  let m := Fintype.card Y
  let bad (i : I) : Finset ((I → Bool) → Y) := univ.filter (fun G => i ∉ sensitive G)
  let good := (univ : Finset I).inf fun i => (bad i)ᶜ
  have good_card : Nat.card (Essential I Y) = good.card := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_of_subtype
    intro G
    simp only [good, mem_inf, mem_univ, true_implies, mem_compl, bad, mem_filter, true_and,
      not_not]
  have bad_card (t : Finset I) : (t.inf bad).card = m ^ (2 ^ (n-t.card)) := by
    have hmem (G : (I → Bool) → Y) :
        G ∈ t.inf bad ↔ DependsOn G (↑(tᶜ : Finset I) : Set I) := by
      rw [dependsOn_iff_sensitive_subset]
      simp only [mem_inf, bad, mem_filter, mem_univ, true_and, Set.subset_def,
        Finset.mem_coe, Finset.mem_compl]
      exact ⟨fun h i hs ht => h i ht hs, fun h i ht hs => h i hs ht⟩
    let e := restrictionEquiv (Y := Y) tᶜ
    have hcard := Fintype.card_congr e
    rw [Fintype.card_of_subtype (t.inf bad) hmem, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_compl] at hcard
    exact hcard
  let f (j : ℕ) : ℤ := (-1) ^ j * (m : ℤ) ^ (2 ^ (n-j))
  calc
    (Nat.card (Essential I Y) : ℤ) = good.card := by rw [good_card]
    _ = ∑ t ∈ (univ : Finset I).powerset, (-1 : ℤ) ^ t.card * (t.inf bad).card :=
      Finset.inclusion_exclusion_card_inf_compl univ bad
    _ = ∑ t ∈ (univ : Finset I).powerset, f t.card := by
      apply sum_congr rfl
      intro t _
      simp only [f, bad_card, Nat.cast_pow]
    _ = ∑ j ∈ range (n+1), (n.choose j : ℤ) * f j := by
      rw [Finset.sum_powerset]
      simp only [Finset.sum_powersetCard, Finset.card_univ, nsmul_eq_mul, n]
    _ = essentialCount n m := by
      rw [← Finset.sum_range_reflect]
      unfold essentialCount
      apply sum_congr rfl
      intro j hj
      have hle : j ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [Nat.add_sub_cancel, f, Nat.choose_symm hle, Nat.sub_sub_self hle]
      ring

/-- Exact number of distinct functions realized by the fixed-block composition.
The sum uses signed arithmetic for inclusion-exclusion. -/
theorem card_realized [Fintype I] [∀ i, Fintype (X i)] [Fintype Y] (x₀ : ∀ i, X i) :
    (Nat.card (Realized X Y) : ℤ) = ∑ s : Finset I,
      (∏ i : s, ((2 : ℤ) ^ (Fintype.card (X i) - 1) - 1)) *
        essentialCount s.card (Fintype.card Y) := by
  classical
  have (s : Finset I) : Finite (((i : s) → Split (x₀ i)) × Essential s Y) := inferInstance
  rw [← Nat.card_congr (dataEquiv (Y := Y) x₀)]
  unfold Data
  rw [Nat.card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  rw [Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod, card_essential, Fintype.card_coe]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [card_split, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_one, Nat.cast_pow]
  rfl

end D5.S3.Observer.Separation.FixedBlockBoolean
