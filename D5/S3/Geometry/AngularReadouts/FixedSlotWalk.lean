/- GID: D5/S3/Geometry/AngularReadouts/FixedSlotWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedSlotWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two fixed lengths of a non-diagonal slot realize every available displacement and every nonzero available displacement respectively, using actual compatible ordered gates. -/
import D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility

namespace D5.S3.Geometry.AngularReadouts.FixedSlotWalk
open IntervalSlotReader FreeSlotPolynomial PartialSlotFeasibility
set_option autoImplicit false

def word (s : Name) (k : ℕ) (r : Fin 9) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ (∀ g ∈ gs, slot g = readName s) ∧ (gs.map modNine).sum = r

private def reachable (d : Fin 9) : ℕ → Fin 9 → Bool
  | 0, r => decide (r = 0)
  | k+1, r => reachable d k (r-d) || reachable d k (r+d)

private theorem prepend {s : Name} {r t : Fin 9} {k : ℕ} (h : step (some s) t)
    (tail : word s k (r-t)) : word s (k+1) r := by
  obtain ⟨g,hg,hr⟩ := (gate_step ..).mp h
  obtain ⟨gs,hl,hs,he⟩ := tail
  refine ⟨g::gs,by simp [hl],?_,?_⟩
  · simpa [permits] using And.intro hg hs
  · rw [List.map_cons,List.sum_cons,hr,he]; abel

private theorem exact_walk (s : Name) (k : ℕ) (r : Fin 9) :
    reachable (delta s) k r = true ↔ word s k r := by
  induction k generalizing r with
  | zero =>
    simp [reachable,word]
    exact eq_comm
  | succ k ih =>
    simp only [reachable,Bool.or_eq_true,ih]
    constructor
    · rintro (yes|no)
      · exact prepend (t:=delta s) (Or.inl rfl) yes
      · exact prepend (t:= -delta s) (Or.inr rfl) (by simpa using no)
    · rintro ⟨gs,hl,hs,he⟩
      cases gs with
      | nil => simp at hl
      | cons g gs =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        simp only [List.forall_mem_cons] at hs
        simp only [List.map_cons,List.sum_cons] at he
        have sign := (gate_step (some s) (modNine g)).mpr ⟨g,hs.1,rfl⟩
        rcases sign with pos|neg
        · exact Or.inl ⟨gs,hl,hs.2,by rw [← he,pos]; abel⟩
        · exact Or.inr ⟨gs,hl,hs.2,by rw [← he,neg]; abel⟩

def colors (d : Fin 9) : ℕ := if d=3 ∨ d=6 then 3 else 9
def available (d r : Fin 9) : Bool := decide (d=3 ∨ d=6) == false || decide (r.val%3=0)

private theorem table : ∀ d : Fin 9, d ≠ 0 → ∀ r : Fin 9,
    (reachable d (colors d-1) r = true ↔ available d r = true) ∧
    (reachable d (colors d-2) r = true ↔ available d r = true ∧ r ≠ 0) := by decide

theorem connector (s : Name) (hs : delta s ≠ 0) (r : Fin 9) :
    word s (colors (delta s)-1) r ↔ available (delta s) r = true :=
  (exact_walk ..).symm.trans (table _ hs r).1

theorem unequal (s : Name) (hs : delta s ≠ 0) (r : Fin 9) :
    word s (colors (delta s)-2) r ↔ available (delta s) r = true ∧ r ≠ 0 :=
  (exact_walk ..).symm.trans (table _ hs r).2

theorem stationary (s : Name) (hs : delta s = 0) (k : ℕ) (r : Fin 9) :
    word s k r ↔ r=0 := by
  rw [← exact_walk,hs]
  induction k with
  | zero => simp [reachable]
  | succ k ih => simpa [reachable] using ih

end D5.S3.Geometry.AngularReadouts.FixedSlotWalk
