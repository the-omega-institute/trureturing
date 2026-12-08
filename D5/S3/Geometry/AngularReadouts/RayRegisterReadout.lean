/- GID: D5/S3/Geometry/AngularReadouts/RayRegisterReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayRegisterReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six input bits per gate determine every raw letter and every native window residue by polynomial-size register formulas. -/
import D5.S3.Geometry.AngularReadouts.RayLiftWiring
import D5.S3.Geometry.AngularReadouts.FiniteRegisterFormula

namespace D5.S3.Geometry.AngularReadouts.RayRegisterReadout
open BooleanLookupFormula RayLiftWiring RayTableauBits IntervalSlotReader IntervalBlueprintSlots
open SortedRayRecords PrimitiveGateReduction IntervalTape
set_option autoImplicit false
variable {n s : ℕ} {R : Type*} [CommRing R]

def gateLookup (i : Fin n) (f : Gate → Expr n) : Expr n :=
  Formula.lookup 6 (fun j => .var (.inl (i,j))) (fun x => f (pack x))

theorem gate_eval (i : Fin n) (f : Gate → Expr n) (b : Index n → Bool) (c : ℚ →+* R) :
    (gateLookup i f).eval c (assign b)=(f (readGate b i)).eval c (assign b) := by
  exact Formula.eval_lookup _ _ _ _ _ (fun j => b (.inl (i,j))) (fun _ => rfl)

theorem gate_bounds (i : Fin n) (f : Gate → Expr n) (g d : ℕ)
    (h : ∀ x, (f x).gates≤g ∧ (f x).degree≤d) :
    (gateLookup i f).gates+4≤64*(g+4) ∧ (gateLookup i f).degree≤6+d :=
  Formula.lookup_bounds _ _ _ _ _ (fun _ => ⟨rfl,le_rfl⟩) (fun x => h (pack x))

def indicator (p : Gate → Bool) (i : Fin n) :=
  gateLookup i (fun g => if p g then .scalar 1 else .scalar 0)

theorem indicator_eval (p : Gate → Bool) (i : Fin n) (b : Index n → Bool) (c : ℚ →+* R) :
    (indicator p i).eval c (assign b)=if p (readGate b i) then 1 else 0 := by
  rw [indicator,gate_eval]; split <;> simp [Formula.eval]

theorem indicator_bounds (p : Gate → Bool) (i : Fin n) :
    (indicator p i).gates≤252 ∧ (indicator p i).degree≤6 := by
  have h := gate_bounds i (fun g => if p g then .scalar 1 else .scalar 0) 0 0
    (fun g => by split <;> simp [Formula.gates,Formula.degree])
  exact ⟨by unfold indicator; omega,h.2⟩

def run (next : Fin s → Gate → Fin s) (is : List (Fin n)) (u v : Fin s) : Expr n :=
  FiniteRegisterFormula.table (fun i a t => indicator (fun g => decide (next a g=t)) i)
    n.size is u v

theorem run_eval (next : Fin s → Gate → Fin s) (is : List (Fin n)) (len : is.length≤n)
    (u v : Fin s) (b : Index n → Bool) (c : ℚ →+* R) :
    (run next is u v).eval c (assign b)=if (is.map (readGate b)).foldl next u=v then 1 else 0 := by
  rw [List.foldl_map]
  apply FiniteRegisterFormula.evaluate
  · intro i a t; simpa using indicator_eval (fun g => decide (next a g=t)) i b c
  · exact len.trans (Nat.le_of_lt (Nat.lt_size_self n))

def runBound (n : ℕ) := 253*(2*(n+1))^5

theorem run_bounds (hs : s≤9) (next : Fin s → Gate → Fin s) (is : List (Fin n)) (u v : Fin s) :
    (run next is u v).gates≤runBound n ∧ (run next is u v).degree≤12*(n+1) := by
  have h := FiniteRegisterFormula.bounds
    (fun i a t => indicator (fun g => decide (next a g=t)) i) 252 6 (fun i a t => indicator_bounds _ i) n.size is u v
  have big := Nat.mul_le_mul_right 253 (FiniteRegisterFormula.nine_state_bound s n hs)
  have small := Nat.mul_le_mul_right 6 (FiniteRegisterFormula.binary_depth n)
  unfold run runBound
  rw [Nat.mul_comm 253]
  exact ⟨by omega,by omega⟩

def advance (c : Fin 3) (g : Gate) := (frameRead c (fromGate c g)).2

def offset (c : Fin 3) (a : Fin n → Gate) (i : Fin n) :=
  ((List.ofFn a).take i.val).foldl advance c

def before (i : Fin n) := (List.finRange n).take i.val

theorem range_map (a : Fin n → Gate) : (List.finRange n).map a=List.ofFn a := by
  exact List.ofFn_eq_map.symm

theorem offset_eval (c₀ : Fin 3) (i : Fin n) (t : Fin 3) (b : Index n → Bool) (c : ℚ →+* R) :
    (run advance (before i) c₀ t).eval c (assign b)=if offset c₀ (readGate b) i=t then 1 else 0 := by
  rw [run_eval _ _ (by simp [before])]; simp only [before,offset,List.map_take,range_map]; rfl

def window (w : Window) : Expr n :=
  run accumulate (SlotCompletion.slice (List.finRange n) w) 1 (IntervalRayColoring.obs w.color)

theorem window_eval (w : Window) (b : Index n → Bool) (c : ℚ →+* R) :
    (window w).eval c (assign b)=
      if (SlotCompletion.slice (List.ofFn (readGate b)) w).foldl accumulate 1=IntervalRayColoring.obs w.color
      then 1 else 0 := by
  have len : (SlotCompletion.slice (List.finRange n) w).length≤n := by simp [SlotCompletion.slice]
  rw [window,run_eval _ _ len]
  simp only [SlotCompletion.slice,List.map_take,List.map_drop,range_map]; rfl

private theorem block_at (c : Fin 3) (gs : List Gate) (j : ℕ) (g : Gate) (h : gs[j]?=some g) :
    (blocksFor c gs)[j]?=some (fromGate ((gs.take j).foldl advance c) g) := by
  induction gs generalizing c j with
  | nil => simp at h
  | cons v vs ih =>
    cases j with
    | zero => simp at h; subst v; rfl
    | succ j => exact ih (advance c v) j (by simpa using h)

def atLetter (k : Block) : Fin 3 → Fin 4 := ![k.1,k.2.1,k.2.2]

private theorem word_at (ks : List Block) (j : ℕ) (k : Block) (h : ks[j]?=some k) (t : Fin 3) :
    (word ks)[3*j+t.val]?=some (atLetter k t) := by
  induction ks generalizing j with
  | nil => simp at h
  | cons v vs ih =>
    cases j with
    | zero => simp at h; subst v; fin_cases t <;> rfl
    | succ j =>
      rw [show 3*(j+1)+t.val=(3*j+t.val)+3 by omega]
      exact ih j (by simpa using h)

def frame {n : ℕ} (j : Fin (3*n)) : Fin n := ⟨j.val/3,by have := j.isLt; omega⟩
def subletter {n : ℕ} (j : Fin (3*n)) : Fin 3 := ⟨j.val%3,by omega⟩

theorem native_digit (c : Fin 3) (a : Fin n → Gate) (j : Fin (3*n)) :
    digitsOf c a j=atLetter (fromGate (offset c a (frame j)) (a (frame j))) (subletter j) := by
  let gs := List.ofFn a
  have frameGate : gs[(frame j).val]?=some (a (frame j)) := by simp [gs]
  have observed := word_at _ _ _ (block_at c gs _ _ frameGate) (subletter j)
  rw [show 3*(frame j).val+(subletter j).val=j.val from Nat.div_add_mod ..] at observed
  have len : j.val<(word (blocksFor c gs)).length := by simp [SortedRayRecords.size,gs]
  exact Option.some.inj ((List.getElem?_eq_getElem len).symm.trans observed)

end D5.S3.Geometry.AngularReadouts.RayRegisterReadout
