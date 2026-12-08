/- GID: D5/S3/Geometry/AngularReadouts/SpokeLeafPackets
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SpokeLeafPackets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A test occurrence filters only its owner's nine-bit set of possible residues. Nonemptiness at every owner recognizes the original masks. -/
import D5.S3.Geometry.AngularReadouts.SpokeLeafFactors
import D5.S3.Geometry.AngularReadouts.BookColumnPackets

namespace D5.S3.Geometry.AngularReadouts.SpokeLeafPackets
open EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility SpokeLeafFactors FixedSlotColoring
set_option autoImplicit false
variable {k : ℕ}
abbrev Owner (k : ℕ) := Option (Fin k)
abbrev Pool := Finset (Fin 9)
abbrev Job (k : ℕ) := Owner k × Test

private instance (s : Option Name) (z : Fin 9) : Decidable (step s z) := by
  cases s <;> unfold step <;> infer_instance
instance (m : Mask) (d z : Fin 9) (q : Test) : Decidable (allows m d z q) := by
  cases q <;> simp only [allows] <;> infer_instance

def start (d : Fin 9) : Owner k → Pool
  | none => {d}
  | some _ => Finset.univ

def sweep (m : Mask) (d : Fin 9) : List (Job k) → (Owner k → Pool) → (Owner k → Pool)
  | [], pools => pools
  | (o,q)::ts, pools =>
    sweep m d ts (Function.update pools o ((pools o).filter fun z => allows m d z q))

theorem member (m : Mask) (d : Fin 9) (ts : List (Job k)) (pools : Owner k → Pool)
    (o : Owner k) (z : Fin 9) :
    z ∈ sweep m d ts pools o ↔ z ∈ pools o ∧ fits ts m d o z := by
  induction ts generalizing pools with
  | nil => simp [sweep,fits]
  | cons p ts ih =>
    obtain ⟨owner,q⟩ := p
    rw [sweep,ih]
    by_cases eq : o=owner
    · subst owner
      simp [fits,and_assoc]
    · simp [fits,eq]

def check (ss : List (Spoke k)) (m : Mask) (d : Fin 9) :=
  let pools := sweep m d (tests ss 3 none) (start d)
  decide (∀ o, (pools o).Nonempty)

theorem check_iff (ss : List (Spoke k)) (m : Mask) (d : Fin 9) :
    check ss m d=true ↔ independent ss m d := by
  change decide (∀ o, (sweep m d (tests ss 3 none) (start d) o).Nonempty)=true ↔ _
  rw [decide_eq_true_eq]
  simp only [Finset.Nonempty,member]
  constructor
  · intro h
    obtain ⟨z,hz,good⟩ := h none
    have eq : z=d := Finset.mem_singleton.mp hz
    exact ⟨eq ▸ good,fun i => by obtain ⟨v,_,hv⟩ := h (some i); exact ⟨v,hv⟩⟩
  · rintro ⟨base,leaves⟩ o
    cases o with
    | none => exact ⟨d,Finset.mem_singleton_self _,base⟩
    | some i =>
      obtain ⟨z,h⟩ := leaves i
      exact ⟨z,Finset.mem_univ _,h⟩

def accepts (ss : List (Spoke k)) (m : Mask) : Bool :=
  match m 2 with
  | some s => check ss m (delta s)
  | none => decide (∃ d : Fin 9, check ss m d=true)

theorem correct (ss : List (Spoke k)) (m : Mask) : accepts ss m=true ↔
    feasible (n:=3*(edges ss).length) (fun i => m i.val) (compile threeSlot (edges ss)) := by
  cases h : m 2 with
  | some s => rw [accepts,h,check_iff,pinned ss m s h]
  | none => simp only [accepts,h,decide_eq_true_eq,check_iff,feasible_iff,step,true_and]

theorem state_count : Fintype.card Pool=512 := by simp [Pool,Fintype.card_finset]

theorem polynomial (ss : List (Spoke k)) :
    let n := 3*(edges ss).length
    unrestricted n (compile threeSlot (edges ss)) = ∑ s : Fin n → Name,
      if accepts ss (BookColumnPackets.complete s) then ∏ i, MvPolynomial.X (i,s i) else 0 := by
  apply LaminarSlotPolynomial.visible_of_test
  intro s
  simpa only [BookColumnPackets.complete,dite_eq_left (Fin.isLt _)] using correct ss (BookColumnPackets.complete s)

end D5.S3.Geometry.AngularReadouts.SpokeLeafPackets
