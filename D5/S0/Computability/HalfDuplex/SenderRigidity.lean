/- GID: D5/S0/Computability/HalfDuplex/SenderRigidity
   generality: I
   mirror-B: D5/B/S0/Computability/HalfDuplex/SenderRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the two attained values and the unique replies forced by a varying sender. -/

import D5.S0.Computability.HalfDuplex.Compatibility

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.HalfDuplex.Three

variable {X Y Z : Type}

def Varies (R : X → Y → Prop) (f : X → Y → Z) (x : X) : Prop :=
  ∃ y y' : Y, R x y ∧ R x y' ∧ f x y ≠ f x y'

def Matches (a : HalfDuplexAction) (b : Bool) : Prop :=
  a = .send b ∨ a = .receive

def V (R : X → Y → Prop) (f : X → Y → Z)
    (A : X → Plan Z) (x : X) (b : Bool) : Prop :=
  (A x).action = .send b ∧ Varies R f x

def Binary (R : X → Y → Prop) (f : X → Y → Z) (x : X) : Prop :=
  ∃ z w : Z, ∀ y : Y, R x y → f x y = z ∨ f x y = w

namespace RuleOne

/-- The two answers, forced replies and agreement on common neighbors of a varying sender. -/
def SenderRigidity (R : X → Y → Prop) (f : X → Y → Z)
    (A : X → Plan Z) (B : Y → Plan Z) (x : X) (t : Bool) : Prop :=
  Binary R f x ∧
    (∀ i : Bool, (A x).last i = .receive) ∧
    (A x).answer false false ≠ (A x).answer false true ∧
    (∃ y₀ y₁ : Y, R x y₀ ∧ R x y₁ ∧
      f x y₀ = (A x).answer false false ∧
      f x y₁ = (A x).answer false true) ∧
    (∀ z : Z, (∃ y : Y, R x y ∧ f x y = z) ↔
      z = (A x).answer false false ∨ z = (A x).answer false true) ∧
    (∀ y : Y, R x y →
      (∃ b : Bool, (B y).last t = .send b) ∧
      (∀ b : Bool, (B y).last t = .send b ↔
        f x y = (A x).answer false b) ∧
      (∀ d : Bool, (B y).answer t d = f x y)) ∧
    (∀ (x' : X) (y : Y), Matches (A x').action t →
      R x y → R x' y → f x y = f x' y)

/-- Shared edges require only Bob's answer at the single indicated noise tuple. -/
theorem sender_rigidity_exact_of_local_conditions
    {X Y Z : Type}
    {R : X → Y → Prop} {f : X → Y → Z}
    {A : X → Plan Z} {B : Y → Plan Z}
    {x : X} {t : Bool}
    (hrow : ∀ y : Y, R x y → Edge (A x) (B y) (f x y))
    (hshared : ∀ (x' : X) (y : Y),
      Matches (A x').action t → R x y → R x' y →
        (B y).answer (wire (A x').action t)
          (wire ((A x').last (wire (B y).action false)) false) = f x' y)
    (hlast : ∀ i : Bool, (A x).last i = (A x).last false)
    (hfirst : ∀ y : Y, R x y →
      (A x).answer (wire (B y).action false) = (A x).answer false)
    (hfinal : ∀ b : Bool, (A x).last false = .send b →
      ∀ d : Bool, (A x).answer false d = (A x).answer false false)
    (hv : V R f A x t) :
    SenderRigidity R f A B x t := by
  have hsender (y : Y) (hxy : R x y) (d : Bool) :
      (A x).answer false (wire ((B y).last t) d) = f x y := by
    have he := (hrow y hxy false false d false).1
    change (A x).answer (wire (B y).action false)
      (wire ((B y).last (wire (A x).action false)) d) = f x y at he
    rw [hfirst y hxy] at he
    simpa only [hv.1, wire] using he
  have hreceive : ∀ i : Bool, (A x).last i = .receive := by
    have hzero : (A x).last false = .receive := by
      cases hl : (A x).last false with
      | send b =>
          have hf (y : Y) (hxy : R x y) :
              f x y = (A x).answer false false :=
            (hsender y hxy false).symm.trans
              (hfinal b hl (wire ((B y).last t) false))
          obtain ⟨y, y', hxy, hxy', hne⟩ := hv.2
          exact (hne ((hf y hxy).trans (hf y' hxy').symm)).elim
      | receive => rfl
    intro i
    exact (hlast i).trans hzero
  have hvalues (y : Y) (hxy : R x y) :
      f x y = (A x).answer false false ∨
        f x y = (A x).answer false true := by
    have he := (hsender y hxy false).symm
    cases hd : wire ((B y).last t) false with
    | false => exact Or.inl (by simpa only [hd] using he)
    | true => exact Or.inr (by simpa only [hd] using he)
  have hne :
      (A x).answer false false ≠ (A x).answer false true := by
    intro heq
    have hf (y : Y) (hxy : R x y) :
        f x y = (A x).answer false false := by
      rcases hvalues y hxy with h₀ | h₁
      · exact h₀
      · exact h₁.trans heq.symm
    obtain ⟨y, y', hxy, hxy', hdiff⟩ := hv.2
    exact hdiff ((hf y hxy).trans (hf y' hxy').symm)
  have hwitness :
      ∃ y₀ y₁ : Y, R x y₀ ∧ R x y₁ ∧
        f x y₀ = (A x).answer false false ∧
        f x y₁ = (A x).answer false true := by
    obtain ⟨u, v, hu, hv', huv⟩ := hv.2
    rcases hvalues u hu with hu₀ | hu₁
    · rcases hvalues v hv' with hv₀ | hv₁
      · exact (huv (hu₀.trans hv₀.symm)).elim
      · exact ⟨u, v, hu, hv', hu₀, hv₁⟩
    · rcases hvalues v hv' with hv₀ | hv₁
      · exact ⟨v, u, hv', hu, hv₀, hu₁⟩
      · exact (huv (hu₁.trans hv₁.symm)).elim
  have hinjective (b c : Bool)
      (heq : (A x).answer false b = (A x).answer false c) :
      b = c := by
    cases b <;> cases c
    · rfl
    · exact (hne heq).elim
    · exact (hne heq.symm).elim
    · rfl
  have hforced (y : Y) (hxy : R x y) :
      (B y).last t = .send (wire ((B y).last t) false) := by
    cases hl : (B y).last t with
    | send b => rfl
    | receive =>
        have h₀ : (A x).answer false false = f x y := by
          simpa only [hl, wire] using hsender y hxy false
        have h₁ : (A x).answer false true = f x y := by
          simpa only [hl, wire] using hsender y hxy true
        exact (hne (h₀.trans h₁.symm)).elim
  have hreceiver (y : Y) (hxy : R x y) (d : Bool) :
      (B y).answer t d = f x y := by
    have he := (hrow y hxy false false false d).2
    change (B y).answer (wire (A x).action false)
      (wire ((A x).last (wire (B y).action false)) d) = f x y at he
    simpa only [hv.1, hreceive, wire] using he
  refine ⟨⟨(A x).answer false false, (A x).answer false true, hvalues⟩,
    hreceive, hne, hwitness, ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨y, hxy, hyz⟩
      rcases hvalues y hxy with h₀ | h₁
      · exact Or.inl (hyz.symm.trans h₀)
      · exact Or.inr (hyz.symm.trans h₁)
    · intro hz
      obtain ⟨y₀, y₁, hy₀, hy₁, h₀, h₁⟩ := hwitness
      rcases hz with hz₀ | hz₁
      · exact ⟨y₀, hy₀, h₀.trans hz₀.symm⟩
      · exact ⟨y₁, hy₁, h₁.trans hz₁.symm⟩
  · intro y hxy
    refine ⟨⟨wire ((B y).last t) false, hforced y hxy⟩,
      ?_, hreceiver y hxy⟩
    intro b
    constructor
    · intro hb
      simpa only [hb, wire] using (hsender y hxy false).symm
    · intro hf
      have hbit : wire ((B y).last t) false = b :=
        hinjective (wire ((B y).last t) false) b
          ((hsender y hxy false).trans hf)
      exact (hforced y hxy).trans
        (congrArg HalfDuplexAction.send hbit)
  · intro x' y hm hxy hxy'
    have hw : wire (A x').action t = t := by
      rcases hm with hs | hr
      · simp only [hs, wire]
      · simp only [hr, wire]
    have he := hshared x' y hm hxy hxy'
    rw [hw] at he
    exact (hreceiver y hxy
      (wire ((A x').last (wire (B y).action false)) false)).symm.trans he

end RuleOne
end D5.S0.Computability.HalfDuplex.Three
