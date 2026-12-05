/- GID: D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/BergmanQuestion44Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.claim; result=D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.result; claim=D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation.claim
   digest: Connected S3-times-chain and V refute Bergman Question 4.4. -/

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace D5.S3.Combinatorics.Poset.BergmanQuestion44Refutation

universe u v w

/-- Dimension at most d, in Bergman's chain-embedding formulation. -/
private def Fits.{chain, carrier} {α : Type carrier} (r : α → α → Prop) (d : ℕ) : Prop :=
  ∃ (T : Fin d → Type chain) (o : ∀ i, LinearOrder (T i)) (f : α → ∀ i, T i),
    ∀ x y, r x y ↔ ∀ i, @LE.le (T i) (o i).toLE (f x i) (f y i)

private def productRel {α : Type v} {β : Type w}
    (r : α → α → Prop) (s : β → β → Prop) (x y : α × β) : Prop :=
  r x.1 y.1 ∧ s x.2 y.2

private instance {α : Type v} {β : Type w} (r : α → α → Prop) (s : β → β → Prop)
    [DecidableRel r] [DecidableRel s] : DecidableRel (productRel r s) :=
  fun x y => inferInstanceAs (Decidable (r x.1 y.1 ∧ s x.2 y.2))

private theorem pullFits {α : Type v} {β : Type w} {r : α → α → Prop} {s : β → β → Prop}
    {d : ℕ} (f : α → β) (hf : ∀ x y, r x y ↔ s (f x) (f y))
    (hs : Fits.{u, w} s d) : Fits.{u, v} r d := by
  obtain ⟨T, o, ranks, hr⟩ := hs
  exact ⟨T, o, ranks ∘ f, fun x y => (hf x y).trans (hr (f x) (f y))⟩

private theorem standardLower {α : Type v} {r : α → α → Prop} {n d : ℕ}
    (a b : Fin n → α) (off : ∀ i j, r (a i) (b j) ↔ i ≠ j)
    (h : Fits.{u, v} r d) : n ≤ d := by
  classical
  obtain ⟨T, o, f, hf⟩ := h
  have rev (i : Fin n) : ∃ j, ¬ @LE.le (T j) (o j).toLE (f (a i) j) (f (b i) j) := by
    by_contra! hAll
    exact ((off i i).mp ((hf _ _).mpr hAll)) rfl
  choose j hj using rev
  have inj : Function.Injective j := by
    intro i k eq
    by_contra ne
    have hik := (hf _ _).mp ((off i k).mpr ne) (j i)
    have hki := (hf _ _).mp ((off k i).mpr (Ne.symm ne)) (j i)
    have hk := hj k
    rw [← eq] at hk
    let _ := o (j i)
    exact hj i (le_trans hik (le_trans (le_of_not_ge hk) hki))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j inj

private abbrev S := Fin 3 × Bool
private abbrev V := Fin 3
private abbrev P := S × Bool

/-- False indexes the lower points of the standard example. -/
private def sLe (x y : S) : Prop := x = y ∨ (x.2 = false ∧ y.2 = true ∧ x.1 ≠ y.1)

private instance : DecidableRel sLe := fun x y => inferInstanceAs
  (Decidable (x = y ∨ (x.2 = false ∧ y.2 = true ∧ x.1 ≠ y.1)))

private def vLe (x y : V) : Prop := x = y ∨ x = 0

private instance : DecidableRel vLe := fun x y => inferInstanceAs (Decidable (x = y ∨ x = 0))

private def sBit (x : S) (i : Fin 3) : Bool := if x.2 then decide (i ≠ x.1) else decide (i = x.1)

private def vBit (x : V) (i : Fin 2) : Bool := decide (x.val = i.val + 1)

private theorem s_iff (x y : S) : sLe x y ↔ ∀ i, sBit x i ≤ sBit y i := by
  revert x y
  decide

private theorem s_share (x y : S) (h : sLe x y) (b : Bool) :
    ∃ i, sBit x i = b ∧ sBit y i = b := by
  revert x y
  revert b
  decide

private theorem v_iff (x y : V) : vLe x y ↔ ∀ i, vBit x i ≤ vBit y i := by
  revert x y
  decide

private theorem v_share (x y : V) (h : vLe x y) : ∃ i, vBit x i = vBit y i := by
  revert x y
  decide

private def pLe {C : Type} [LinearOrder C] : (S × C) → (S × C) → Prop :=
  productRel sLe (· ≤ ·)

private instance : DecidableRel (pLe (C := Bool)) :=
  inferInstanceAs (DecidableRel (productRel sLe (· ≤ · : Bool → Bool → Prop)))

-- A sum of chain types keeps the choice of tie-breaker local to the bit.
private def sColorRank {β γ : Type u} [LinearOrder β] [LinearOrder γ]
    (x : (S × β) × γ) (i : Fin 3) : β ⊕ₗ γ :=
  if sBit x.1.1 i then toLex (.inr x.2) else toLex (.inl x.1.2)

private theorem s_absorbs_two {β γ : Type u} [LinearOrder β] [LinearOrder γ] :
    Fits.{u, u} (productRel (productRel sLe (· ≤ · : β → β → Prop))
      (· ≤ · : γ → γ → Prop)) 3 := by
  refine ⟨fun _ => β ⊕ₗ γ, fun _ => inferInstance, sColorRank, ?_⟩
  intro x y
  have coordinate (i : Fin 3) :
      sColorRank x i ≤ sColorRank y i ↔
        sBit x.1.1 i ≤ sBit y.1.1 i ∧
        (sBit x.1.1 i = false → sBit y.1.1 i = false → x.1.2 ≤ y.1.2) ∧
        (sBit x.1.1 i = true → sBit y.1.1 i = true → x.2 ≤ y.2) := by
    cases hx : sBit x.1.1 i <;> cases hy : sBit y.1.1 i <;> simp [sColorRank, hx, hy]
  constructor
  · rintro ⟨⟨hs, hb⟩, hc⟩ i
    exact (coordinate i).mpr ⟨(s_iff _ _).mp hs i, fun _ _ => hb, fun _ _ => hc⟩
  · intro hall
    have hs := (s_iff _ _).mpr fun i => ((coordinate i).mp (hall i)).1
    obtain ⟨i, hi, hi'⟩ := s_share _ _ hs false
    obtain ⟨j, hj, hj'⟩ := s_share _ _ hs true
    exact ⟨⟨hs, ((coordinate i).mp (hall i)).2.1 hi hi'⟩,
      ((coordinate j).mp (hall j)).2.2 hj hj'⟩

private def vRank {β : Type u} [LinearOrder β] (x : V × β) (i : Fin 2) : Bool ×ₗ β :=
  toLex (vBit x.1 i, x.2)

private theorem v_rank_iff {β : Type u} [LinearOrder β] (x y : V × β) :
    productRel vLe (· ≤ ·) x y ↔ ∀ i, vRank x i ≤ vRank y i := by
  simp only [vRank, Prod.Lex.toLex_le_toLex']
  constructor
  · rintro ⟨hv, hb⟩ i
    exact ⟨(v_iff _ _).mp hv i, fun _ => hb⟩
  · intro hall
    have hv := (v_iff _ _).mpr fun i => (hall i).1
    obtain ⟨i, hi⟩ := v_share _ _ hv
    exact ⟨hv, (hall i).2 hi⟩

private theorem v_absorbs_one {β : Type u} [LinearOrder β] :
    Fits.{u, u} (productRel vLe (· ≤ · : β → β → Prop)) 2 :=
  ⟨fun _ => Bool ×ₗ β, fun _ => inferInstance, vRank, v_rank_iff⟩

private theorem pq_fits {C : Type} [LinearOrder C] :
    Fits.{0, 0} (productRel (pLe (C := C)) vLe) 3 := by
  exact pullFits
    (fun x : (S × C) × V => ((x.1.1, vRank (x.2, x.1.2) 0), vRank (x.2, x.1.2) 1))
    (by
      intro x y
      have h := v_rank_iff (x.2, x.1.2) (y.2, y.1.2)
      constructor
      · rintro ⟨⟨hs, hb⟩, hv⟩
        exact ⟨⟨hs, (h.mp ⟨hv, hb⟩) 0⟩, (h.mp ⟨hv, hb⟩) 1⟩
      · rintro ⟨⟨hs, h0⟩, h1⟩
        have e := h.mpr (by intro i; fin_cases i <;> assumption)
        exact ⟨⟨hs, e.2⟩, e.1⟩)
    s_absorbs_two

private theorem p_minimum {C : Type} [LinearOrder C] (a : C) {d : ℕ}
    (h : Fits.{u, 0} (pLe (C := C)) d) : 3 ≤ d := by
  apply standardLower (fun i : Fin 3 => ((i, false), a))
    (fun i : Fin 3 => ((i, true), a)) _ h
  intro i j
  simp [pLe, productRel, sLe]

private theorem q_minimum {d : ℕ} (h : Fits.{u, 0} vLe d) : 2 ≤ d := by
  apply standardLower (fun i : Fin 2 => if i = 0 then (1 : V) else 2)
    (fun i : Fin 2 => if i = 0 then (2 : V) else 1) _ h
  decide

private theorem pq_minimum {C : Type} [LinearOrder C] (a : C) {d : ℕ}
    (h : Fits.{u, 0} (productRel (pLe (C := C)) vLe) d) : 3 ≤ d :=
  p_minimum a (pullFits (fun x => (x, (0 : V)))
    (fun _ _ => ⟨fun hp => ⟨hp, .inl rfl⟩, And.left⟩) h)

private def bitPoint (b : Bool) : S := if b then (1, true) else (0, false)

private def pCube (x : Fin 4 → Bool) : (P × Bool) × Bool :=
  (((bitPoint (x 0), x 1), x 2), x 3)

private def qCube (x : Fin 3 → Bool) : (V × Bool) × Bool :=
  (((if x 0 then 1 else 0), x 1), x 2)

private def oneHot {n : ℕ} (i j : Fin n) : Bool := decide (i = j)
private def coOneHot {n : ℕ} (i j : Fin n) : Bool := !oneHot i j

private theorem p_two_minimum {d : ℕ} (h : Fits.{u, 0}
    (productRel (productRel (pLe (C := Bool)) (· ≤ · : Bool → Bool → Prop)) (· ≤ · : Bool → Bool → Prop)) d) : 4 ≤ d := by
  apply standardLower (fun i : Fin 4 => pCube (oneHot i))
    (fun i : Fin 4 => pCube (coOneHot i)) _ h
  decide

private theorem q_two_minimum {d : ℕ} (h : Fits.{u, 0}
    (productRel (productRel vLe (· ≤ · : Bool → Bool → Prop)) (· ≤ · : Bool → Bool → Prop)) d) : 3 ≤ d := by
  apply standardLower (fun i : Fin 3 => qCube (oneHot i))
    (fun i : Fin 3 => qCube (coOneHot i)) _ h
  decide

/-- Equivalently, no two nonempty parts are mutually incomparable. -/
private def Connected {α : Type v} (r : α → α → Prop) : Prop :=
  ∀ c : α → Bool, (∀ x y, r x y → c x = c y) → ∀ x y, c x = c y

private theorem s_connected : Connected sLe := by
  intro c hc x y
  have e01 := hc (0, false) (1, true) (by decide)
  have e21 := hc (2, false) (1, true) (by decide)
  have e20 := hc (2, false) (0, true) (by decide)
  have e10 := hc (1, false) (0, true) (by decide)
  have e02 := hc (0, false) (2, true) (by decide)
  have all (z : S) : c z = c (0, false) := by
    obtain ⟨i, b⟩ := z
    fin_cases i <;> cases b
    · rfl
    · exact e20.symm.trans (e21.trans e01.symm)
    · exact e10.trans (e20.symm.trans (e21.trans e01.symm))
    · exact e01.symm
    · exact e21.trans e01.symm
    · exact e02.symm
  exact (all x).trans (all y).symm

private theorem p_connected {C : Type} [LinearOrder C] (a : C) :
    Connected (pLe (C := C)) := by
  intro c hc x y
  have fiber (s : S) (b : C) : c (s, a) = c (s, b) := by
    rcases le_total a b with hab | hba
    · exact hc (s, a) (s, b) ⟨.inl rfl, hab⟩
    · exact (hc (s, b) (s, a) ⟨.inl rfl, hba⟩).symm
  have base := s_connected (fun s => c (s, a))
    (fun _ _ hs => hc _ _ ⟨hs, le_refl a⟩) x.1 y.1
  exact (fiber x.1 x.2).symm.trans (base.trans (fiber y.1 y.2))

private theorem q_connected : Connected vLe := by
  intro c hc x y
  exact (hc 0 x (Or.inr rfl)).symm.trans (hc 0 y (Or.inr rfl))

private def PosetLaws {α : Type} (r : α → α → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y, r x y → r y x → x = y) ∧
    (∀ x y z, r x y → r y z → r x z)

private theorem s_laws : PosetLaws sLe := by
  unfold PosetLaws
  decide

private theorem q_laws : PosetLaws vLe := by
  unfold PosetLaws
  decide

private theorem p_laws {C : Type} [LinearOrder C] : PosetLaws (pLe (C := C)) := by
  rcases s_laws with ⟨refl, anti, trans⟩
  exact ⟨fun x => ⟨refl _, le_refl _⟩,
    fun x y hxy hyx => Prod.ext (anti _ _ hxy.1 hyx.1) (le_antisymm hxy.2 hyx.2),
    fun x y z hxy hyz => ⟨trans _ _ _ hxy.1 hyz.1, le_trans hxy.2 hyz.2⟩⟩

private def ExactDim {α : Type} (r : α → α → Prop) (d : ℕ) : Prop :=
  Fits.{0, 0} r d ∧ ∀ e, Fits.{0, 0} r e → d ≤ e

private def Absorbs {α : Type} (r : α → α → Prop) (d k : ℕ) : Prop :=
  ∀ (T : Fin k → Type) (o : ∀ i, LinearOrder (T i)), (∀ i, Nonempty (T i)) →
    ExactDim (productRel r (fun x y : (∀ i, T i) =>
      ∀ i, @LE.le (T i) (o i).toLE (x i) (y i))) d

private def ExactAbsorbency {α : Type} (r : α → α → Prop) (d k : ℕ) : Prop :=
  Absorbs r d k ∧ ∀ m, Absorbs r d m → m ≤ k

private theorem oneChainAbsorption {α : Type} {r : α → α → Prop} {d : ℕ}
    (base : ExactDim r d)
    (h : ∀ (T : Type) [LinearOrder T], Fits.{0, 0} (productRel r (· ≤ · : T → T → Prop)) d) :
    Absorbs r d 1 := by
  intro T o nonempty
  classical
  let _ := o 0
  refine ⟨?_, ?_⟩
  · refine pullFits (fun x : α × (∀ i, T i) => (x.1, x.2 0)) ?_ (h (T 0))
    intro x y
    exact and_congr_right fun _ => ⟨fun hl => hl 0, by
      intro hl i
      fin_cases i
      exact hl⟩
  · intro e he
    let point : ∀ i, T i := fun i => Classical.choice (nonempty i)
    apply base.2 e
    exact pullFits (fun x => (x, point))
      (fun _ _ => ⟨fun hx => ⟨hx, fun i => @le_refl (T i) (o i).toPreorder (point i)⟩, And.left⟩) he

private theorem twoChainTest {α : Type} {r : α → α → Prop} {d k : ℕ}
    (hk : 1 < k) (h : Absorbs r d k) :
    Fits.{0, 0}
      (productRel (productRel r (· ≤ · : Bool → Bool → Prop)) (· ≤ · : Bool → Bool → Prop)) d := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have h01 : i₀ ≠ i₁ := fun e => by
    have he := congrArg Fin.val e
    exact Nat.zero_ne_one he
  let pad (x : (α × Bool) × Bool) : α × (Fin k → Bool) :=
    (x.1.1, fun i => if i = i₀ then x.1.2 else if i = i₁ then x.2 else false)
  refine pullFits pad ?_ (h (fun _ => Bool) (fun _ => inferInstance) (fun _ => ⟨false⟩)).1
  intro x y
  constructor
  · rintro ⟨⟨hr, hx⟩, hy⟩
    refine ⟨hr, fun i => ?_⟩
    by_cases h₀ : i = i₀
    · simpa [pad, h₀] using hx
    · by_cases h₁ : i = i₁
      · simpa [pad, h₁, Ne.symm h01] using hy
      · simp [pad, h₀, h₁]
  · rintro ⟨hr, hp⟩
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · simpa [pad] using hp i₀
    · simpa [pad, Ne.symm h01] using hp i₁

private theorem p_dim {C : Type} [LinearOrder C] (a : C) : ExactDim (pLe (C := C)) 3 :=
  ⟨pullFits (fun x : S × C => (x, false))
    (fun _ _ => ⟨fun h => ⟨h, le_refl _⟩, And.left⟩)
    (s_absorbs_two (β := C) (γ := Bool)), fun _ => p_minimum a⟩

private theorem q_dim : ExactDim vLe 2 :=
  ⟨pullFits (fun x => (x, false)) (fun _ _ => ⟨fun h => ⟨h, le_refl _⟩, And.left⟩)
    v_absorbs_one, fun _ => q_minimum⟩

private theorem p_abs {C : Type} [LinearOrder C] {a b : C} (hab : a < b) :
    ExactAbsorbency (pLe (C := C)) 3 1 := by
  refine ⟨oneChainAbsorption (p_dim a) (fun T _ => s_absorbs_two (β := C) (γ := T)),
    fun k hk => ?_⟩
  by_contra! h
  let embed (t : Bool) : C := if t then b else a
  have order (s t : Bool) : s ≤ t ↔ embed s ≤ embed t := by
    cases s <;> cases t <;> simp [embed, le_of_lt hab, not_le_of_gt hab]
  have embedded := pullFits (fun x : (P × Bool) × Bool =>
    (((x.1.1.1, embed x.1.1.2), x.1.2), x.2))
    (r := productRel (productRel (pLe (C := Bool)) (· ≤ ·)) (· ≤ ·))
    (by
      intro x y
      simp only [pLe, productRel]
      exact and_congr (and_congr (and_congr_right fun _ => order _ _) Iff.rfl) Iff.rfl)
    (twoChainTest h hk)
  exact (by decide : ¬ 4 ≤ 3) (p_two_minimum embedded)

private theorem q_abs : ExactAbsorbency vLe 2 1 := by
  refine ⟨oneChainAbsorption q_dim (fun _ _ => v_absorbs_one), fun k hk => ?_⟩
  by_contra! h
  exact (by decide : ¬ 3 ≤ 2) (q_two_minimum (twoChainTest h hk))

private theorem family_counterexample {C : Type} [LinearOrder C] {a b : C} (hab : a < b) :
    Connected (pLe (C := C)) ∧ ExactDim (pLe (C := C)) 3 ∧
    ExactAbsorbency (pLe (C := C)) 3 1 ∧ ExactDim (productRel (pLe (C := C)) vLe) 3 ∧
    ¬ ExactDim (productRel (pLe (C := C)) vLe) (3 + 2 - max 1 1) := by
  have dim_product : ExactDim (productRel (pLe (C := C)) vLe) 3 :=
    ⟨pq_fits, fun _ => pq_minimum a⟩
  exact ⟨p_connected a, p_dim a, p_abs hab, dim_product,
    fun h => (by decide : ¬ 4 ≤ 3) (h.2 3 dim_product.1)⟩

/-- Bergman Question 4.4 with the source prerequisites and equality. -/
def claim : Prop :=
  ∀ (A B : Type) [PartialOrder A] [PartialOrder B] [Nonempty A] [Nonempty B]
    (dr ds ar as : ℕ),
    Connected (· ≤ · : A → A → Prop) → Connected (· ≤ · : B → B → Prop) →
    ExactDim (· ≤ · : A → A → Prop) dr → ExactDim (· ≤ · : B → B → Prop) ds →
    ExactAbsorbency (· ≤ · : A → A → Prop) dr ar →
    ExactAbsorbency (· ≤ · : B → B → Prop) ds as →
    ar ≤ ds → as ≤ dr → ExactDim (· ≤ · : A × B → A × B → Prop)
      (dr + ds - max ar as)

theorem result : ¬ claim := by
  intro h
  let pOrder : PartialOrder P :=
    { le := pLe
      lt := fun x y => pLe x y ∧ ¬ pLe y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := p_laws.1
      le_antisymm := p_laws.2.1
      le_trans := p_laws.2.2 }
  let qOrder : PartialOrder V :=
    { le := vLe
      lt := fun x y => vLe x y ∧ ¬ vLe y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := q_laws.1
      le_antisymm := q_laws.2.1
      le_trans := q_laws.2.2 }
  obtain ⟨hp_connected, hp_dim, hp_abs, _, hpq_ne⟩ :=
    family_counterexample (by decide : false < true)
  exact hpq_ne (@h P V pOrder qOrder inferInstance inferInstance 3 2 1 1
    hp_connected q_connected hp_dim q_dim hp_abs q_abs (by decide) (by decide))

#print axioms result

end D5.S3.Combinatorics.Poset.BergmanQuestion44Refutation
