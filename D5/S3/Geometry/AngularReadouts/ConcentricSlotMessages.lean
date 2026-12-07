/- GID: D5/S3/Geometry/AngularReadouts/ConcentricSlotMessages
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricSlotMessages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The minimum size of a deterministic one-way message alphabet at the native middle cut is a product of 27 or 14 distinguishable compatibility rows per shell. -/
import D5.S3.Geometry.AngularReadouts.ConcentricSlotRank

namespace D5.S3.Geometry.AngularReadouts.ConcentricSlotMessages
open ConcentricSlotWindows ConcentricSlotRank FreeSlotPolynomial SingleWindowStates SingleWindowRank
open NestedWindowRank (residue)
set_option autoImplicit false

def rows (c : Fin 3) : Finset (State → Bool) := Finset.univ.image (hit (residue c))
abbrev Row (c : Fin 3) := ↥(rows c)
abbrev Message {k : ℕ} (cs : Fin k → Fin 3) := (j : Fin k) → Row (cs j)

def encode {k : ℕ} (cs : Fin k → Fin 3) (l : Fin (Half k) → Name) : Message cs := fun j =>
  ⟨hit (residue (cs j)) (localLeft cs l j),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩

def decode {k : ℕ} (cs : Fin k → Fin 3) (m : Message cs) (r : Fin (Half k) → Name) :=
  decide (∀ j, (m j).val (localRight cs r j)=true)

private theorem reflect {k : ℕ} (cs : Fin k → Fin 3) (s u : Fin k → State) (b : Bool)
    (eq : (if b then (1:ℚ) else 0)=∏ j, table (residue (cs j)) (s j) (u j)) :
    b=true ↔ ∀ j, hit (residue (cs j)) (s j) (u j)=true := by
  simp only [table,Fintype.prod_ite_zero,Finset.prod_const_one] at eq
  split_ifs at eq <;> simp_all

theorem correct {k : ℕ} (cs : Fin k → Fin 3) (l r : Fin (Half k) → Name) :
    decode cs (encode cs l) r=ConcentricSlotFormula.accepts cs (Fin.append l r) := by
  apply Bool.eq_iff_iff.mpr
  unfold decode
  rw [decide_eq_true_eq]
  exact (reflect cs _ _ _ (entry cs l r)).symm

theorem row_count : ∀ c : Fin 3, (rows c).card=if c=0 then 27 else 14 := by decide

def count {k : ℕ} (cs : Fin k → Fin 3) := ∏ j, if cs j=0 then 27 else 14

theorem cardinal {k : ℕ} (cs : Fin k → Fin 3) : Fintype.card (Message cs)=count cs := by
  simp only [Message,Fintype.card_pi,Row,Fintype.card_coe,row_count,count]

private theorem represented {c : Fin 3} (r : Row c) : ∃ s : State, hit (residue c) s=r.val := by
  obtain ⟨s,_,eq⟩ := Finset.mem_image.mp r.property
  exact ⟨s,eq⟩

private theorem neutral : ∀ (c : Fin 3) (s : State), hit (residue c) s 26=true := by decide

/-- A fixed right profile accepts every possible row outside the layer being probed. -/
theorem optimal {k : ℕ} (cs : Fin k → Fin 3) {M : Type} [Fintype M]
    (send : (Fin (Half k) → Name) → M) (receive : M → (Fin (Half k) → Name) → Bool)
    (exactAnswer : ∀ l r, receive (send l) r=ConcentricSlotFormula.accepts cs (Fin.append l r)) :
    count cs ≤ Fintype.card M := by
  classical
  let rep (a : Message cs) (i : Fin k) := Classical.choose (represented (a i))
  have code (a : Message cs) (i : Fin k) : hit (residue (cs i)) (rep a i)=(a i).val :=
    Classical.choose_spec (represented (a i))
  let packet (a : Message cs) := send (drawLeft (rep a))
  have probe (a : Message cs) (i : Fin k) (t : State) :
      receive (packet a) (drawRight (Function.update (fun _ => 26) i t))=true ↔ (a i).val t=true := by
    dsimp only [packet]
    rw [exactAnswer,reflect cs _ _ _ (realises cs _ _)]
    constructor
    · intro h; simpa [code] using h i
    · intro h j
      by_cases eq : j=i
      · subst j; simpa [code] using h
      · simpa [Function.update_of_ne eq] using neutral (cs j) (rep a j)
  rw [←cardinal]
  apply Fintype.card_le_of_injective packet
  intro a b eq
  funext i
  apply Subtype.ext
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [←probe a i t,←probe b i t,eq]

end D5.S3.Geometry.AngularReadouts.ConcentricSlotMessages
