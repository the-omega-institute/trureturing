/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Basic]
   utility: none
   digest: Exact three-choice anchor elimination into Boolean binary clauses for pairwise perfect-match conflicts. -/
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Choose
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S3.Quantum.Measurement.HigherUnbiased.BinarySpreadAnchor

def decode (excluded : Fin 3) (b : Bool) : Fin 3 :=
  if excluded = 0 then (if b then 2 else 1)
  else if excluded = 1 then (if b then 2 else 0)
  else if b then 1 else 0

theorem decode_avoids : ∀ e : Fin 3, ∀ b : Bool, decode e b ≠ e := by decide

theorem decode_complete : ∀ e c : Fin 3, c ≠ e → ∃ b : Bool, decode e b = c := by decide

theorem decode_injective : ∀ e : Fin 3, Function.Injective (decode e) := by decide

variable {I : Type*} [DecidableEq I]

def proper (p : I → I → Equiv.Perm (Fin 3)) (f : I → Fin 3) : Prop :=
  ∀ i j, i ≠ j → f j ≠ p i j (f i)

def Other (anchor : I) := {i : I // i ≠ anchor}

def decodeAt (p : I → I → Equiv.Perm (Fin 3)) (anchor : I) (a : Fin 3)
    (x : Other anchor → Bool) (i : I) : Fin 3 :=
  if hi : i = anchor then a else decode (p anchor i a) (x ⟨i,hi⟩)

def clauses (p : I → I → Equiv.Perm (Fin 3)) (anchor : I) (a : Fin 3)
    (x : Other anchor → Bool) : Prop :=
  ∀ i j : Other anchor, i ≠ j → ∀ b c : Bool,
    decode (p anchor j.val a) c = p i.val j.val (decode (p anchor i.val a) b) →
      x i ≠ b ∨ x j ≠ c

omit [DecidableEq I] in
theorem clauses_iff_pairwise (p : I → I → Equiv.Perm (Fin 3)) (anchor : I)
    (a : Fin 3) (x : Other anchor → Bool) :
    clauses p anchor a x ↔
      ∀ i j : Other anchor, i ≠ j →
        decode (p anchor j.val a) (x j) ≠ p i.val j.val (decode (p anchor i.val a) (x i)) := by
  constructor
  · intro h i j hij heq
    exact (h i j hij (x i) (x j) heq).elim (fun h0 => h0 rfl) (fun h0 => h0 rfl)
  · intro h i j hij b c hbc
    by_cases hb : x i = b
    · right
      intro hc
      apply h i j hij
      rw [hb, hc]
      exact hbc
    · exact Or.inl hb

theorem anchor_clauses_iff_proper (p : I → I → Equiv.Perm (Fin 3))
    (hrev : ∀ i j (y : Fin 3), p j i (p i j y) = y)
    (anchor : I) (a : Fin 3) (x : Other anchor → Bool) :
    clauses p anchor a x ↔ proper p (decodeAt p anchor a x) := by
  rw [clauses_iff_pairwise]
  constructor
  · intro h i j hij
    by_cases hi : i = anchor
    · subst i
      have hj : j ≠ anchor := Ne.symm hij
      simp only [decodeAt, dite_eq_right hj]
      exact decode_avoids _ _
    · by_cases hj : j = anchor
      · subst j
        simp only [decodeAt, dite_eq_right hi]
        intro heq
        have hbad := congrArg (p anchor i) heq
        rw [hrev i anchor] at hbad
        exact decode_avoids _ _ hbad.symm
      · simp only [decodeAt, dite_eq_right hi, dite_eq_right hj]
        apply h ⟨i,hi⟩ ⟨j,hj⟩
        intro heq
        exact hij (congrArg Subtype.val heq)
  · intro h i j hij
    have hv : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
    have h1 := h i.val j.val hv
    rcases i with ⟨i,hi⟩
    rcases j with ⟨j,hj⟩
    simpa only [decodeAt, dite_eq_right hi, dite_eq_right hj] using h1

theorem proper_iff_anchor_boolean (p : I → I → Equiv.Perm (Fin 3))
    (hrev : ∀ i j (y : Fin 3), p j i (p i j y) = y) (anchor : I) :
    (∃ f : I → Fin 3, proper p f) ↔
      ∃ a : Fin 3, ∃ x : Other anchor → Bool, clauses p anchor a x := by
  constructor
  · rintro ⟨f,hf⟩
    let a := f anchor
    have hx : ∀ i : Other anchor, ∃ b : Bool, decode (p anchor i.val a) b = f i.val :=
      fun i => decode_complete _ _ (hf anchor i.val (Ne.symm i.property))
    choose x h using hx
    refine ⟨a,x,(anchor_clauses_iff_proper p hrev anchor a x).2 ?_⟩
    have heq : decodeAt p anchor a x = f := by
      funext i
      by_cases hi : i = anchor
      · subst i
        simp [decodeAt, a]
      · simpa only [decodeAt, dite_eq_right hi] using h ⟨i,hi⟩
    rw [heq]
    exact hf
  · rintro ⟨a,x,hx⟩
    exact ⟨decodeAt p anchor a x,(anchor_clauses_iff_proper p hrev anchor a x).1 hx⟩

end D5.S3.Quantum.Measurement.HigherUnbiased.BinarySpreadAnchor
