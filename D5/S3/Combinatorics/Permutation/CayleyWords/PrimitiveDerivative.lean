/- GID: D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive-slot scan and an alphabet cut give the natural Cayley derivative equivalence. -/
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Order.SuccPred.Nat

/-!
# The derivative of primitive Cayley words

Cerbai, Claesson, Ernst, and Golab give the species identity in Theorem 7.2 and ask
for a bijective proof on p. 292. For each finite linearly ordered set, the scan
records a positive slot for each transition. Cutting the resulting trace at the
initial letter's zero-based index gives the two factors on the original positions.
-/

namespace CayPrim.Slots

universe u v

variable {I : Type u} {α : Type v}

noncomputable section

/-- Swap slot zero with the positive slot `i`. -/
private def advance (e : Option I ≃ α) (i : I) : Option I ≃ α :=
  letI := Classical.decEq I
  (Equiv.swap none (some i)).trans e

@[simp] private theorem advance_none (e : Option I ≃ α) (i : I) :
    advance e i none = e (some i) := by
  simp [advance]

@[simp] private theorem advance_some (e : Option I ≃ α) (i : I) :
    advance e i (some i) = e none := by
  simp [advance]

private theorem advance_some_of_ne (e : Option I ≃ α) {i j : I} (h : j ≠ i) :
    advance e i (some j) = e (some j) := by
  classical
  exact congrArg e (Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h))

/-- Decode the letters after the prescribed initial letter. -/
private def decodeTail (e : Option I ≃ α) : List I → List α
  | [] => []
  | i :: trace => e (some i) :: decodeTail (advance e i) trace

/-- Decode the whole word including the prescribed initial letter. -/
private def decodeWord (e : Option I ≃ α) (trace : List I) : List α :=
  e none :: decodeTail e trace

@[simp] private theorem length_decodeTail (e : Option I ≃ α) (trace : List I) :
    (decodeTail e trace).length = trace.length := by
  induction trace generalizing e with
  | nil => rfl
  | cons i trace ih => simp [decodeTail, ih]

private theorem decodeWord_isChain (e : Option I ≃ α) (trace : List I) :
    (decodeWord e trace).IsChain (· ≠ ·) := by
  induction trace generalizing e with
  | nil => exact List.isChain_singleton _
  | cons i trace ih =>
      refine List.isChain_cons_cons.mpr ⟨fun h => by simpa using e.injective h, ?_⟩
      simpa only [decodeWord, advance_none] using ih (advance e i)

private def slotOf (e : Option I ≃ α) {a : α} (h : e none ≠ a) : I :=
  (e.symm a).get (by
    cases hs : e.symm a with
    | none =>
        have ha : e none = a := by rw [← hs, e.apply_symm_apply]
        exact (h ha).elim
    | some i => rfl)

@[simp] private theorem slotOf_spec (e : Option I ≃ α) {a : α} (h : e none ≠ a) :
    e (some (slotOf e h)) = a := by
  unfold slotOf
  rw [Option.some_get, e.apply_symm_apply]

/-- Encode a tail whose adjacent letters differ, including the initial transition. -/
private def encodeTail (e : Option I ≃ α) :
    (tail : List α) → (e none :: tail).IsChain (· ≠ ·) → List I
  | [], _ => []
  | a :: tail, h =>
      let i := slotOf e (List.isChain_cons_cons.mp h).1
      i :: encodeTail (advance e i) tail (by
        simpa only [i, advance_none, slotOf_spec] using (List.isChain_cons_cons.mp h).2)

@[simp] private theorem length_encodeTail (e : Option I ≃ α) (tail : List α)
    (h : (e none :: tail).IsChain (· ≠ ·)) : (encodeTail e tail h).length = tail.length := by
  induction tail generalizing e with
  | nil => rfl
  | cons a tail ih => simp [encodeTail, ih]

@[simp] private theorem decodeTail_encodeTail (e : Option I ≃ α) (tail : List α)
    (h : (e none :: tail).IsChain (· ≠ ·)) : decodeTail e (encodeTail e tail h) = tail := by
  induction tail generalizing e with
  | nil => rfl
  | cons a tail ih => simp [encodeTail, decodeTail, ih]

@[simp] private theorem encodeTail_decodeTail (e : Option I ≃ α) (trace : List I) :
    encodeTail e (decodeTail e trace) (decodeWord_isChain e trace) = trace := by
  induction trace generalizing e with
  | nil => rfl
  | cons i trace ih =>
      simp only [decodeTail, encodeTail]
      have hi : slotOf e (List.isChain_cons_cons.mp (decodeWord_isChain e (i :: trace))).1 = i :=
        Option.some.inj (e.injective (slotOf_spec _ _))
      simp only [hi, ih]

/-- Positive-slot traces with exactly `n` transitions. -/
private abbrev Trace (I : Type u) (n : ℕ) := {trace : List I // trace.length = n}

/-- Length-`n` tails that are primitive after prepending `e none`. -/
private abbrev PrimitiveTail (e : Option I ≃ α) (n : ℕ) :=
  {tail : List α // tail.length = n ∧ (e none :: tail).IsChain (· ≠ ·)}

/-- The bijection with the initial slot arrangement held fixed. -/
private def primitiveTailEquivTrace (e : Option I ≃ α) (n : ℕ) :
    PrimitiveTail e n ≃ Trace I n where
  toFun tail := ⟨encodeTail e tail.1 tail.2.2, (length_encodeTail _ _ _).trans tail.2.1⟩
  invFun trace := ⟨decodeTail e trace.1, (length_decodeTail _ _).trans trace.2,
    decodeWord_isChain e trace.1⟩
  left_inv tail := Subtype.ext (decodeTail_encodeTail e tail.1 tail.2.2)
  right_inv trace := Subtype.ext (encodeTail_decodeTail e trace.1)

/-- Taking the first `t` tail letters is equivalent to decoding the first `t` slots. -/
private theorem take_decodeTail (e : Option I ≃ α) (trace : List I) (t : ℕ) :
    (decodeTail e trace).take t = decodeTail e (trace.take t) := by
  induction t generalizing e trace with
  | zero => rfl
  | succ t ih =>
      cases trace with
      | nil => rfl
      | cons i trace => simp [decodeTail, ih]

private def slotSupport (trace : List I) : Set (Option I) :=
  insert none (Option.some '' {i | i ∈ trace})

@[simp] private theorem none_mem_slotSupport (trace : List I) :
    none ∈ slotSupport trace := Set.mem_insert _ _

@[simp] private theorem some_mem_slotSupport {trace : List I} {i : I} :
    some i ∈ slotSupport trace ↔ i ∈ trace := by
  simp [slotSupport]

private theorem support_advance (e : Option I ≃ α) (i : I) (trace : List I) :
    insert (e none) (advance e i '' slotSupport trace) = e '' slotSupport (i :: trace) := by
  ext a
  constructor
  · rintro (ha | ⟨s, hs, rfl⟩)
    · exact ⟨none, none_mem_slotSupport _, ha.symm⟩
    · cases s with
      | none => exact ⟨some i, by simp, (advance_none e i).symm⟩
      | some j =>
          by_cases hj : j = i
          · subst j
            exact ⟨none, none_mem_slotSupport _, (advance_some e i).symm⟩
          · exact ⟨some j, by simp [some_mem_slotSupport.mp hs], (advance_some_of_ne e hj).symm⟩
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | none => exact Set.mem_insert _ _
    | some j =>
        by_cases hj : j = i
        · subst j
          exact Set.mem_insert_of_mem _ ⟨none, none_mem_slotSupport _, advance_none e i⟩
        · have hjt : j ∈ trace := (List.mem_cons.mp (some_mem_slotSupport.mp hs)).resolve_left hj
          exact Set.mem_insert_of_mem _
            ⟨some j, some_mem_slotSupport.mpr hjt, advance_some_of_ne e hj⟩

private theorem decodeWord_support (e : Option I ≃ α) (trace : List I) :
    {a | a ∈ decodeWord e trace} = e '' slotSupport trace := by
  induction trace generalizing e with
  | nil =>
      ext a
      simp [decodeWord, decodeTail, slotSupport]
  | cons i trace ih =>
      have hword : decodeWord e (i :: trace) = e none :: decodeWord (advance e i) trace := by
        simp [decodeWord, decodeTail]
      rw [hword]
      have hcons : {a | a ∈ e none :: decodeWord (advance e i) trace} =
          insert (e none) {a | a ∈ decodeWord (advance e i) trace} := by
        ext a
        exact List.mem_cons
      rw [hcons, ih, support_advance]

/-- A prefix of `t` transitions sees exactly the initial letters of the slots it uses,
including the initial letter in slot zero. The index truncates at the end of the trace. -/
private theorem decodeWord_prefix_support (e : Option I ≃ α) (trace : List I) (t : ℕ) :
    {a | a ∈ (decodeWord e trace).take (t + 1)} =
      e '' insert none (Option.some '' {i | i ∈ trace.take t}) := by
  change {a | a ∈ e none :: (decodeTail e trace).take t} = _
  rw [take_decodeTail]
  exact decodeWord_support e (trace.take t)

/-- The decoded word visits every letter exactly when the trace visits every positive slot. -/
private theorem decodeWord_uses_all_iff (e : Option I ≃ α) (trace : List I) :
    (∀ a, a ∈ decodeWord e trace) ↔ ∀ i, i ∈ trace := by
  have hmem (s : Option I) : e s ∈ decodeWord e trace ↔ s ∈ slotSupport trace := by
    change e s ∈ {a | a ∈ decodeWord e trace} ↔ _
    have hfull := decodeWord_prefix_support e trace trace.length
    rw [show (decodeWord e trace).take (trace.length + 1) = decodeWord e trace by
      apply List.take_of_length_le
      simp [decodeWord], List.take_length] at hfull
    rw [hfull]
    change e s ∈ e '' slotSupport trace ↔ s ∈ slotSupport trace
    exact ⟨fun ⟨r, hr, heq⟩ => e.injective heq ▸ hr, fun hs => ⟨s, hs, rfl⟩⟩
  constructor
  · intro h i
    exact some_mem_slotSupport.mp ((hmem (some i)).mp (h _))
  · intro h a
    obtain ⟨s, rfl⟩ := e.surjective a
    apply (hmem s).mpr
    cases s with
    | none => exact none_mem_slotSupport _
    | some i => exact some_mem_slotSupport.mpr (h i)

/-- The fixed-length equivalence preserves surjectivity in the encoding direction. -/
private theorem primitiveTailEquivTrace_surjective_iff (e : Option I ≃ α) (n : ℕ)
    (tail : PrimitiveTail e n) :
    Function.Surjective (e none :: tail.1).get ↔
      Function.Surjective (primitiveTailEquivTrace e n tail).1.get := by
  have h := decodeWord_uses_all_iff e (encodeTail e tail.1 tail.2.2)
  simp only [decodeWord, decodeTail_encodeTail] at h
  change Function.Surjective (e none :: tail.1).get ↔
    Function.Surjective (encodeTail e tail.1 tail.2.2).get
  simpa only [Function.Surjective, List.mem_iff_get] using h

/-- Restrict the fixed-start bijection to words and traces using their entire alphabets. -/
private def surjectivePrimitiveTailEquivTrace (e : Option I ≃ α) (n : ℕ) :
    {tail : PrimitiveTail e n // Function.Surjective (e none :: tail.1).get} ≃
      {trace : Trace I n // Function.Surjective trace.1.get} :=
  (primitiveTailEquivTrace e n).subtypeEquiv (primitiveTailEquivTrace_surjective_iff e n)

end

end CayPrim.Slots

namespace CayPrim.Cut

universe u v w

variable {ι : Type u} {κ : Type v}

/-- Surjective words on an explicitly given alphabet. -/
abbrev SurjWord (ι : Type u) (A : Type v) :=
  { w : ι → A // Function.Surjective w }

/-- The induced position type for the indicated factor. -/
abbrev Part (p : ι → Bool) (side : Bool) := { i : ι // p i = side }

/-- An ordered bipartition with one word on each factor. -/
abbrev Factors (ι : Type u) (A : Type v) (B : Type w) :=
  Σ p : ι → Bool, SurjWord (Part p true) A × SurjWord (Part p false) B

private theorem factors_ext {A B : Type*} {x y : Factors ι A B} (hp : x.1 = y.1)
    (hl : ∀ i (hx : x.1 i = true) (hy : y.1 i = true), x.2.1.1 ⟨i, hx⟩ = y.2.1.1 ⟨i, hy⟩)
    (hr : ∀ i (hx : x.1 i = false) (hy : y.1 i = false), x.2.2.1 ⟨i, hx⟩ = y.2.2.1 ⟨i, hy⟩) :
    x = y := by
  rcases x with ⟨p, l, r⟩
  rcases y with ⟨q, l', r'⟩
  change p = q at hp
  subst q
  apply congrArg (fun w => Sigma.mk p w)
  exact Prod.ext
    (Subtype.ext (funext fun i => hl i i.2 i.2))
    (Subtype.ext (funext fun i => hr i i.2 i.2))

/-- Read the side of each letter, then read each letter in its own alphabet. -/
private def split {A B : Type*} (w : SurjWord ι (A ⊕ B)) : Factors ι A B :=
  ⟨fun i => (w.1 i).isLeft,
    ⟨fun i => (w.1 i.1).getLeft i.2, by
      intro a
      obtain ⟨i, hi⟩ := w.2 (Sum.inl a)
      exact ⟨⟨i, by simp [hi]⟩, (Sum.getLeft_eq_iff _).2 hi⟩⟩,
    ⟨fun i => (w.1 i.1).getRight (Sum.isLeft_eq_false.mp i.2), by
      intro b
      obtain ⟨i, hi⟩ := w.2 (Sum.inr b)
      exact ⟨⟨i, by simp [hi]⟩, (Sum.getRight_eq_iff _).2 hi⟩⟩⟩

/-- Interleave the words by reading the factor designated by each position. -/
private def interleave {A B : Type*} (x : Factors ι A B) : SurjWord ι (A ⊕ B) :=
  ⟨fun i => if h : x.1 i = true then
      Sum.inl (x.2.1.1 ⟨i, h⟩)
    else
      Sum.inr (x.2.2.1 ⟨i, Bool.eq_false_iff.mpr h⟩), by
    intro s
    cases s with
    | inl a =>
        obtain ⟨i, hi⟩ := x.2.1.2 a
        exact ⟨i, by simp [i.2, hi]⟩
    | inr b =>
        obtain ⟨i, hi⟩ := x.2.2.2 b
        exact ⟨i, by simp [i.2, hi]⟩⟩

@[simp] private theorem interleave_left {A B : Type*} (x : Factors ι A B) (i : Part x.1 true) :
    (interleave x).1 i = Sum.inl (x.2.1.1 i) := by
  simp [interleave, i.2]

@[simp] private theorem interleave_right {A B : Type*} (x : Factors ι A B) (i : Part x.1 false) :
    (interleave x).1 i = Sum.inr (x.2.2.1 i) := by
  simp [interleave, i.2]

/-- Splitting a tagged word and interleaving its factors are inverse operations. -/
private def taggedWordEquiv (ι : Type u) (A : Type v) (B : Type w) : SurjWord ι (A ⊕ B) ≃ Factors ι A B where
  toFun := split
  invFun := interleave
  left_inv w := by
    apply Subtype.ext
    funext i
    change (interleave (split w)).1 i = w.1 i
    by_cases h : (w.1 i).isLeft = true
    · rw [interleave_left (split w) (⟨i, h⟩ : Part (split w).1 true)]
      exact ((Sum.getLeft_eq_iff h).mp rfl).symm
    · have hr := Bool.eq_false_iff.mpr h
      rw [interleave_right (split w) (⟨i, hr⟩ : Part (split w).1 false)]
      exact ((Sum.getRight_eq_iff (Sum.isLeft_eq_false.mp hr)).mp rfl).symm
  right_inv x := by
    apply factors_ext
    · funext i
      change ((interleave x).1 i).isLeft = x.1 i
      by_cases h : x.1 i = true
      · rw [interleave_left x (⟨i, h⟩ : Part x.1 true)]
        exact h.symm
      · have hr := Bool.eq_false_iff.mpr h
        rw [interleave_right x (⟨i, hr⟩ : Part x.1 false)]
        exact hr.symm
    · intro i _ hi
      exact (Sum.getLeft_eq_iff _).mpr (interleave_left x ⟨i, hi⟩)
    · intro i _ hi
      exact (Sum.getRight_eq_iff _).mpr (interleave_right x ⟨i, hi⟩)

/-- The lower interval embeds unchanged and the upper interval is translated by the cut. -/
private def cutAlphabet {k : ℕ} (a : Fin (k + 1)) : Fin a ⊕ Fin (k - a) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)))

/-- Relabeling an alphabet preserves surjectivity in both directions. -/
private def relabel {A B : Type*} (e : A ≃ B) : SurjWord ι A ≃ SurjWord ι B where
  toFun w := ⟨e ∘ w.1, e.surjective.comp w.2⟩
  invFun w := ⟨e.symm ∘ w.1, e.symm.surjective.comp w.2⟩
  left_inv w := Subtype.ext (funext fun i => e.symm_apply_apply (w.1 i))
  right_inv w := Subtype.ext (funext fun i => e.apply_symm_apply (w.1 i))

/-- The equivalence for a fixed alphabet size and a fixed cut. -/
private def cutEquiv (ι : Type u) {k : ℕ} (a : Fin (k + 1)) :
    SurjWord ι (Fin k) ≃ Factors ι (Fin a) (Fin (k - a)) :=
  (relabel (cutAlphabet a).symm).trans (taggedWordEquiv ι _ _)

/-- The alphabet size and its mark are equivalent to the two alphabet sizes. -/
private def cutSizes : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun m := (m.2.val, m.1 - m.2.val)
  invFun ab := ⟨ab.1 + ab.2, ⟨ab.1, by omega⟩⟩
  left_inv := by
    rintro ⟨k, a⟩
    have h : a.val + (k - a.val) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
    refine Sigma.ext h ?_
    exact (Fin.heq_ext_iff (congrArg (fun n : ℕ => n + 1) h)).2 rfl
  right_inv := by
    rintro ⟨a, b⟩
    simp

/-- A surjective trace equipped with its alphabet size and a cut. -/
private abbrev MarkedTrace (ι : Type u) :=
  Σ m : (Σ k : ℕ, Fin (k + 1)), SurjWord ι (Fin m.1)

/-- An ordered bipartition carrying independently sized Cayley words. -/
abbrev WordProduct (ι : Type u) :=
  Σ ab : ℕ × ℕ, Factors ι (Fin ab.1) (Fin ab.2)

/-- A marked surjective trace is equivalent to the ordered word product.
The inverse takes the first alphabet size as the cut and the sum as the total size. -/
private def markedCutEquiv (ι : Type u) : MarkedTrace ι ≃ WordProduct ι :=
  Equiv.sigmaCongr cutSizes (fun m => cutEquiv ι m.2)

section Naturality

variable [LinearOrder ι] [LinearOrder κ]

/-- Relabeling positions induces an order isomorphism on each part. -/
private def partOrderIso (e : ι ≃o κ) (p : ι → Bool) (side : Bool) :
    Part p side ≃o Part (p ∘ e.symm) side where
  toEquiv := e.toEquiv.subtypeEquiv (fun i => by simp)
  map_rel_iff' := by
    intro a b
    exact e.le_iff_le

/-- Transport the word along the order isomorphism of its positions. -/
private def transportWord {A : Type*} (e : ι ≃o κ) (w : SurjWord ι A) : SurjWord κ A :=
  ⟨w.1 ∘ e.symm, w.2.comp e.symm.surjective⟩

/-- Transport the partition and both words in their inherited orders. -/
private def transportFactors {A B : Type*} (e : ι ≃o κ) (x : Factors ι A B) : Factors κ A B :=
  ⟨x.1 ∘ e.symm,
    transportWord (partOrderIso e x.1 true) x.2.1,
    transportWord (partOrderIso e x.1 false) x.2.2⟩

private theorem split_natural {A B : Type*} (e : ι ≃o κ) (w : SurjWord ι (A ⊕ B)) :
    split (transportWord e w) = transportFactors e (split w) := by
  exact factors_ext rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- A cut commutes with relabeling the positions by any order isomorphism. -/
private theorem cutEquiv_natural {k : ℕ} (a : Fin (k + 1)) (e : ι ≃o κ) (w : SurjWord ι (Fin k)) :
    cutEquiv κ a (transportWord e w) = transportFactors e (cutEquiv ι a w) :=
  split_natural e (relabel (cutAlphabet a).symm w)

/-- Transport a marked trace along an order isomorphism of the positions. -/
private def transportTrace (e : ι ≃o κ) (x : MarkedTrace ι) : MarkedTrace κ :=
  ⟨x.1, transportWord e x.2⟩

/-- Transport the ordered word product along an order isomorphism of the positions. -/
def transportProduct (e : ι ≃o κ) (x : WordProduct ι) : WordProduct κ :=
  ⟨x.1, transportFactors e x.2⟩

/-- The forward map of the marked equivalence commutes with order isomorphisms. -/
private theorem markedCutEquiv_natural (e : ι ≃o κ) (x : MarkedTrace ι) :
    markedCutEquiv κ (transportTrace e x) = transportProduct e (markedCutEquiv ι x) :=
  congrArg (fun w => Sigma.mk (cutSizes x.1) w) (cutEquiv_natural x.1.2 e x.2)

end Naturality

/-- The surjective length-indexed list carrier used by the slots construction
is equivalent to the surjective function carrier on the same positions. -/
private def listTraceEquiv (A : Type v) (n : ℕ) :
    { t : { l : List A // l.length = n } // Function.Surjective t.1.get } ≃ SurjWord (Fin n) A where
  toFun t := ⟨t.1.1.get ∘ Fin.cast t.1.2.symm, t.2.comp (finCongr t.1.2.symm).surjective⟩
  invFun w := ⟨⟨List.ofFn w.1, List.length_ofFn⟩, by
    rw [show (List.ofFn w.1).get = w.1 ∘ Fin.cast List.length_ofFn from
      funext (List.get_ofFn w.1)]
    exact w.2.comp (finCongr List.length_ofFn).surjective⟩
  left_inv := by
    rintro ⟨⟨l, hlen⟩, h⟩
    subst n
    apply Subtype.ext
    apply Subtype.ext
    exact List.ofFn_get l
  right_inv w := by
    apply Subtype.ext
    funext i
    change (List.ofFn w.1).get (Fin.cast _ i) = w.1 i
    rw [List.get_ofFn]
    rfl

end CayPrim.Cut

namespace CayPrim.Exact

open CayPrim.Slots CayPrim.Cut

universe u v
variable {U : Type u} {V : Type v} [LinearOrder U] [LinearOrder V]

/-- A primitive surjective word with a specified alphabet. The cover relation
selects consecutive positions in the linear order. -/
abbrev PrimitiveWord (X : Type*) [LinearOrder X] (k : ℕ) :=
  { w : X → Fin k // Function.Surjective w ∧ ∀ ⦃i j : X⦄, i ⋖ j → w i ≠ w j }

/-- The original packed-word carrier on the ordered sum of a singleton and `U`.
The case `k = 0` has no elements because the source positions include `⊥`. -/
abbrev Prim (U : Type u) [LinearOrder U] :=
  Σ k : ℕ, PrimitiveWord (WithBot U) k

/-- The Cayley product on complementary induced position orders. -/
abbrev CayProduct (U : Type u) := WordProduct U

private def transportPrimitiveWord {k : ℕ} (e : U ≃o V) :
    PrimitiveWord U k ≃ PrimitiveWord V k where
  toFun w := ⟨w.1 ∘ e.symm, w.2.1.comp e.symm.surjective,
    fun {_ _} h => w.2.2 ((apply_covBy_apply_iff e.symm).2 h)⟩
  invFun w := ⟨w.1 ∘ e, w.2.1.comp e.surjective, fun {_ _} h => w.2.2 ((apply_covBy_apply_iff e).2 h)⟩
  left_inv w := Subtype.ext (funext fun i => congrArg w.1 (e.symm_apply_apply i))
  right_inv w := Subtype.ext (funext fun i => congrArg w.1 (e.apply_symm_apply i))

/-- Transport the original packed word by precomposition, extending the given
order isomorphism by fixing the new minimum. -/
def transportPrim (e : U ≃o V) (w : Prim U) : Prim V :=
  ⟨w.1, transportPrimitiveWord e.withBotCongr w.2⟩

private def positiveAlphabets (U : Type u) [LinearOrder U] :
    Prim U ≃ Σ k : ℕ, PrimitiveWord (WithBot U) (k + 1) where
  toFun
    | ⟨0, w⟩ => Fin.elim0 (w.1 ⊥)
    | ⟨k + 1, w⟩ => ⟨k, w⟩
  invFun w := ⟨w.1 + 1, w.2⟩
  left_inv
    | ⟨0, w⟩ => Fin.elim0 (w.1 ⊥)
    | ⟨_ + 1, _⟩ => rfl
  right_inv _ := rfl

private def finWithBot (n : ℕ) : Fin (n + 1) ≃o WithBot (Fin n) where
  toEquiv := finSuccEquiv n
  map_rel_iff' := by
    intro i j
    obtain ⟨i, rfl⟩ := (finSuccEquiv n).symm.surjective i
    obtain ⟨j, rfl⟩ := (finSuccEquiv n).symm.surjective j
    change WithBot.LE ((finSuccEquiv n) ((finSuccEquiv n).symm i))
      ((finSuccEquiv n) ((finSuccEquiv n).symm j)) ↔ _
    simp only [Equiv.apply_symm_apply]
    cases i with
    | none =>
      rw [finSuccEquiv_symm_none]
      exact iff_of_true (WithBot.LE.bot_le _) (Fin.zero_le _)
    | some i =>
      rw [finSuccEquiv_symm_some]
      cases j with
      | none =>
        rw [finSuccEquiv_symm_none]
        exact iff_of_false (fun h => nomatch h) (not_le_of_gt (Fin.succ_pos i))
      | some j =>
        rw [finSuccEquiv_symm_some, Fin.succ_le_succ_iff]
        exact WithBot.coe_le_coe

private def scan {n : ℕ} (rank : Fin n ≃o U) : Fin (n + 1) ≃o WithBot U :=
  (finWithBot n).trans rank.withBotCongr

private theorem scan_trans {n : ℕ} (rank : Fin n ≃o U) (e : U ≃o V) :
    scan (rank.trans e) = (scan rank).trans e.withBotCongr := by
  simp [scan, OrderIso.trans_assoc]

private abbrev PackedList (n k : ℕ) :=
  { t : { l : List (Fin k) // l.length = n } //
      Function.Surjective t.1.get ∧ t.1.IsChain (· ≠ ·) }

private theorem chain_ofFn_iff {n k : ℕ} (w : Fin n → Fin k) :
    (List.ofFn w).IsChain (· ≠ ·) ↔ ∀ ⦃i j⦄, i ⋖ j → w i ≠ w j := by
  simp only [List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn,
    Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  constructor
  · intro h i j hij
    have hj : i.val + 1 < n := hij ▸ j.isLt
    have he : (⟨i.val + 1, hj⟩ : Fin n) = j := Fin.ext hij
    simpa only [he] using h i.val hj
  · intro h i hi
    exact h rfl

private def packedListEquiv (n k : ℕ) : PrimitiveWord (Fin n) k ≃ PackedList n k where
  toFun w :=
    let l := (listTraceEquiv (Fin k) n).symm ⟨w.1, w.2.1⟩
    ⟨l.1, l.2, (chain_ofFn_iff w.1).2 w.2.2⟩
  invFun l :=
    let w := listTraceEquiv (Fin k) n ⟨l.1, l.2.1⟩
    ⟨w.1, w.2, (chain_ofFn_iff w.1).1 (by
      change (List.ofFn w.1).IsChain (· ≠ ·)
      have h := congrArg (fun t : { t : { l : List (Fin k) // l.length = n } //
        Function.Surjective t.1.get } => t.val.val)
        ((listTraceEquiv (Fin k) n).symm_apply_apply ⟨l.1, l.2.1⟩)
      change List.ofFn w.1 = l.1.1 at h
      rw [h]
      exact l.2.2)⟩
  left_inv w := by
    apply Subtype.ext
    have h := congrArg Subtype.val
      ((listTraceEquiv (Fin k) n).apply_symm_apply ⟨w.1, w.2.1⟩)
    exact h
  right_inv l := by
    apply Subtype.ext
    have h := congrArg Subtype.val
      ((listTraceEquiv (Fin k) n).symm_apply_apply ⟨l.1, l.2.1⟩)
    exact h

private def rankedLists {n : ℕ} (rank : Fin n ≃o U) :
    (Σ k : ℕ, PrimitiveWord (WithBot U) (k + 1)) ≃
      (Σ k : ℕ, PackedList (n + 1) (k + 1)) :=
  Equiv.sigmaCongrRight fun k =>
    (transportPrimitiveWord (scan rank).symm).trans (packedListEquiv (n + 1) (k + 1))

private theorem rankedLists_natural {n : ℕ} (rank : Fin n ≃o U) (e : U ≃o V)
    (w : Prim U) :
    rankedLists (rank.trans e) (positiveAlphabets V (transportPrim e w)) =
      rankedLists rank (positiveAlphabets U w) := by
  rcases w with ⟨k, w⟩
  cases k with
  | zero => exact Fin.elim0 (w.1 ⊥)
  | succ k =>
    apply congrArg (Sigma.mk k)
    apply Subtype.ext
    apply Subtype.ext
    change List.ofFn (fun i => w.1 (e.withBotCongr.symm (scan (rank.trans e) i))) =
      List.ofFn (fun i => w.1 (scan rank i))
    rw [scan_trans]
    apply congrArg List.ofFn
    funext i
    change w.1 (e.withBotCongr.symm (e.withBotCongr (scan rank i))) = w.1 (scan rank i)
    rw [e.withBotCongr.symm_apply_apply]

private abbrev initial {k : ℕ} (a : Fin (k + 1)) : Option (Fin k) ≃ Fin (k + 1) :=
  (finSuccEquiv' a).symm

private abbrev MarkedTail (n : ℕ) (m : Σ k : ℕ, Fin (k + 1)) :=
  { t : PrimitiveTail (initial m.2) n //
      Function.Surjective ((initial m.2) none :: t.1).get }

private def markHead (n : ℕ) :
    (Σ k : ℕ, PackedList (n + 1) (k + 1)) ≃
      (Σ m : (Σ k : ℕ, Fin (k + 1)), MarkedTail n m) where
  toFun
    | ⟨k, ⟨⟨[], hl⟩, _⟩⟩ => by simp at hl
    | ⟨k, ⟨⟨a :: tail, hl⟩, hs, hp⟩⟩ =>
        ⟨⟨k, a⟩, ⟨⟨tail, Nat.succ.inj hl, hp⟩, hs⟩⟩
  invFun x := ⟨x.1.1, ⟨⟨x.1.2 :: x.2.1.1, congrArg Nat.succ x.2.1.2.1⟩,
    x.2.2, x.2.1.2.2⟩⟩
  left_inv
    | ⟨_, ⟨⟨[], hl⟩, _⟩⟩ => by simp at hl
    | ⟨_, ⟨⟨_ :: _, _⟩, _, _⟩⟩ => rfl
  right_inv
    | ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl

private noncomputable def encodeMarked (n : ℕ) :
    (Σ m : (Σ k : ℕ, Fin (k + 1)), MarkedTail n m) ≃ MarkedTrace (Fin n) :=
  Equiv.sigmaCongrRight fun m =>
    (surjectivePrimitiveTailEquivTrace (initial m.2) n).trans (listTraceEquiv (Fin m.1) n)

private noncomputable def indexedTrace {n : ℕ} (rank : Fin n ≃o U) :
    Prim U ≃ MarkedTrace (Fin n) :=
  ((positiveAlphabets U).trans (rankedLists rank)).trans
    ((markHead n).trans (encodeMarked n))

private theorem indexedTrace_natural {n : ℕ} (rank : Fin n ≃o U)
    (e : U ≃o V) (w : Prim U) :
    indexedTrace (rank.trans e) (transportPrim e w) = indexedTrace rank w := by
  exact congrArg ((markHead n).trans (encodeMarked n)) (rankedLists_natural rank e w)

private def transportMarkedEquiv (e : U ≃o V) : MarkedTrace U ≃ MarkedTrace V where
  toFun := transportTrace e
  invFun := transportTrace e.symm
  left_inv w := by
    apply congrArg (Sigma.mk w.1)
    apply Subtype.ext
    funext i
    exact congrArg w.2.1 (e.symm_apply_apply i)
  right_inv w := by
    apply congrArg (Sigma.mk w.1)
    apply Subtype.ext
    funext i
    exact congrArg w.2.1 (e.apply_symm_apply i)

private noncomputable def equivAtRank {n : ℕ} (rank : Fin n ≃o U) :
    Prim U ≃ CayProduct U :=
  ((indexedTrace rank).trans (transportMarkedEquiv rank)).trans (markedCutEquiv U)

private theorem equivAtRank_natural {n : ℕ} (rank : Fin n ≃o U) (e : U ≃o V) (w : Prim U) :
    equivAtRank (rank.trans e) (transportPrim e w) =
      transportProduct e (equivAtRank rank w) := by
  change markedCutEquiv V (transportTrace (rank.trans e)
    (indexedTrace (rank.trans e) (transportPrim e w))) =
      transportProduct e (markedCutEquiv U (transportTrace rank (indexedTrace rank w)))
  rw [indexedTrace_natural, ← markedCutEquiv_natural]
  rfl

private abbrev Ranking (U : Type u) [LinearOrder U] := Σ n : ℕ, Fin n ≃o U

private theorem ranking_unique (p q : Ranking U) : p = q := by
  rcases p with ⟨n, p⟩
  rcases q with ⟨m, q⟩
  have h : n = m := by
    simpa using Fintype.card_congr (p.trans q.symm).toEquiv
  subst m
  apply congrArg (Sigma.mk n)
  exact Subsingleton.elim p q

private noncomputable def ranking (U : Type u) [LinearOrder U] [Finite U] : Ranking U :=
  letI := Fintype.ofFinite U
  ⟨Fintype.card U, Fintype.orderIsoFinOfCardEq U rfl⟩

variable [Finite U] [Finite V]

/-- Slot-swap encoding followed by the cut gives the ordered Cayley derivative
equivalence on the original carrier. -/
noncomputable def primEquivCayProduct (U : Type u) [LinearOrder U] [Finite U] :
    Prim U ≃ CayProduct U :=
  equivAtRank (ranking U).2

/-- The equivalence commutes with order-preserving relabeling of the original
packed word and of both parts of the product. -/
theorem primEquivCayProduct_natural (e : U ≃o V) (w : Prim U) :
    primEquivCayProduct V (transportPrim e w) =
      transportProduct e (primEquivCayProduct U w) := by
  unfold primEquivCayProduct
  have h := ranking_unique (ranking V)
    ⟨(ranking U).1, (ranking U).2.trans e⟩
  rw [h]
  exact equivAtRank_natural (ranking U).2 e w


/-- A single assignment of bijections on finite linear orders commutes with every
increasing relabeling. Each chosen equivalence includes its inverse on actual words. -/
theorem exists_natural_primitive_bijection :
    ∃ family : (T : Type u) → [LinearOrder T] → [Finite T] → Prim T ≃ CayProduct T,
      ∀ (S T : Type u) [LinearOrder S] [Finite S] [LinearOrder T] [Finite T]
        (e : S ≃o T) (w : Prim S),
        family T (transportPrim e w) = transportProduct e (family S w) := by
  refine ⟨fun T _ _ => primEquivCayProduct T, ?_⟩
  intro S T _ _ _ _ e w
  exact primEquivCayProduct_natural e w

end CayPrim.Exact
