/- GID: D5/S3/Geometry/AngularReadouts/PartialSlotFeasibility
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PartialSlotFeasibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A mask of free or prescribed unordered slots is feasible exactly when the modular prefix path satisfies the windows and its local difference constraints. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum

namespace D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility
open IntervalSlotReader IntervalTape FreeSlotPolynomial FreeSlotPrefixSum SlotCompletion
set_option autoImplicit false

/-- The residue of the ordered gate with its smaller label first. -/
def delta (s : Name) : Fin 9 := s.val.2.castSucc - s.val.1.castSucc

def permits : Option Name → Gate → Prop
  | none, _ => True
  | some s, g => slot g = readName s

def step : Option Name → Fin 9 → Prop
  | none, _ => True
  | some s, r => r = delta s ∨ r = -delta s

private def pack (a b : Fin 8) : Gate := ⟨8*a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩

private theorem unpack : ∀ g : Gate, ∀ s : Name, slot g = readName s →
    modNine g = delta s ∨ modNine g = -delta s := by decide

private theorem orientations : ∀ s : Name,
    (slot (pack s.val.1 s.val.2) = readName s ∧ modNine (pack s.val.1 s.val.2) = delta s) ∧
    (slot (pack s.val.2 s.val.1) = readName s ∧ modNine (pack s.val.2 s.val.1) = -delta s) := by decide

theorem gate_step (m : Option Name) (r : Fin 9) :
    step m r ↔ ∃ g, permits m g ∧ modNine g = r := by
  cases m with
  | none =>
    constructor
    · intro _
      exact ⟨⟨r.val,by have := r.isLt; omega⟩,trivial,Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
    · intro _; trivial
  | some s =>
    constructor
    · rintro (h|h)
      · exact ⟨_,(orientations s).1.1,(orientations s).1.2.trans h.symm⟩
      · exact ⟨_,(orientations s).2.1,(orientations s).2.2.trans h.symm⟩
    · rintro ⟨g,h,rfl⟩
      exact unpack g s h

theorem diagonal : ∀ s : Name, delta s = 0 ↔ s.val.1 = s.val.2 := by decide

private theorem increment (x y : Fin 9) (g : Gate) :
    accumulate x g = y ↔ modNine g = y-x := by
  rw [accumulate,show (64 : Fin 9)=1 by decide,one_mul,eq_sub_iff_add_eq,add_comm x]

def feasible {n : ℕ} (mask : Fin n → Option Name) (ws : List Window) : Prop :=
  ∃ a : Fin n → Gate, (∀ i, permits (mask i) (a i)) ∧ tests (List.ofFn a) ws

theorem paths {n : ℕ} (mask : Fin n → Option Name) (ws : List Window) :
    feasible mask ws ↔ ∃ p : Path n, p 0 = 1 ∧ (∀ w ∈ ws, endpoint p w) ∧
      ∀ i, step (mask i) (p i.succ - p i.castSucc) := by
  constructor
  · rintro ⟨a,ha,hw⟩
    have hp := (fixed_path a (trace a)).mpr rfl
    exact ⟨trace a,hp.1,(checked a ws).mpr hw,fun i =>
      (gate_step ..).mpr ⟨a i,ha i,(increment ..).mp (hp.2 i)⟩⟩
  · rintro ⟨p,root,hw,hs⟩
    choose a ha using fun i => (gate_step ..).mp (hs i)
    have eq := (fixed_path a p).mp ⟨root,fun i => (increment ..).mpr (ha i).2⟩
    exact ⟨a,fun i => (ha i).1,(checked a ws).mp (eq ▸ hw)⟩

theorem diagonal_windows {n : ℕ} (s : Name) (hs : s.val.1 = s.val.2) (ws : List Window) :
    feasible (n:=n) (fun _ => some s) ws ↔ ∀ w ∈ ws, IntervalRayColoring.obs w.color = 1 := by
  rw [paths]
  have hd := (diagonal s).mpr hs
  constructor
  · rintro ⟨p,root,hw,h⟩
    have flat (i : Fin (n+1)) : p i = 1 := by
      induction i using Fin.induction with
      | zero => exact root
      | succ i ih =>
        have e : p i.succ = p i.castSucc := sub_eq_zero.mp (by simpa [step,hd] using h i)
        exact e.trans ih
    intro w mem
    simpa [endpoint,flat] using (hw w mem).symm
  · intro hw
    exact ⟨fun _ => 1,rfl,fun w mem => by simp [endpoint,hw w mem],
      fun i => by simp [step,hd]⟩

end D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility
