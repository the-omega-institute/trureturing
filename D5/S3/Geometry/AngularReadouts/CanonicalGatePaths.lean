/- GID: D5/S3/Geometry/AngularReadouts/CanonicalGatePaths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CanonicalGatePaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five unordered slot names at blank frames select a unique ordered gate for each residue increment, giving a trace bijection for every partial mask and interval test list. -/
import D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility

namespace D5.S3.Geometry.AngularReadouts.CanonicalGatePaths
open IntervalSlotReader IntervalTape FreeSlotPolynomial FreeSlotPrefixSum PartialSlotFeasibility SlotCompletion
set_option autoImplicit false
variable {n : ℕ}
abbrev Z := Fin 9

def keep : Option Name → Name → Bool
  | none, s => decide (s.val.1=0 ∧ s.val.2.val≤4)
  | some t, s => decide (s=t)

def kept (m : Option Name) (g : Gate) := keep m (name (slot g))

theorem sparse : (Finset.univ.filter (fun s : Name => keep none s=true)).card=5 := by decide

theorem one_gate : ∀ (m : Option Name) (r : Z), step m r ↔
    ∃! g : Gate, kept m g=true ∧ modNine g=r := by
  have sized : ∀ (m : Option Name) (r : Z), step m r ↔
      (Finset.univ.filter (fun g : Gate => kept m g=true ∧ modNine g=r)).card=1 := by
    unfold step
    intro m
    cases m <;> decide +kernel +revert
  intro m r
  simpa only [Finset.card_eq_one_iff_existsUnique,Finset.mem_filter,Finset.mem_univ,true_and] using sized m r

private theorem compatible : ∀ m g, kept m g=true → step m (modNine g) := by
  unfold step
  intro m
  cases m <;> decide +revert

private theorem increment (x y : Z) (g : Gate) :
    accumulate x g=y ↔ modNine g=y-x := by
  rw [accumulate,show (64 : Z)=1 by decide,one_mul,eq_sub_iff_add_eq,add_comm x]

abbrev Gates (m : Fin n → Option Name) (ws : List Window) := {a : Fin n → Gate //
  (∀ i, kept (m i) (a i)=true) ∧ tests (List.ofFn a) ws}

abbrev Accepted (m : Fin n → Option Name) (ws : List Window) := {p : Path n //
  p 0=1 ∧ (∀ w ∈ ws, endpoint p w) ∧ ∀ i, step (m i) (p i.succ-p i.castSucc)}

def toPath (m : Fin n → Option Name) (ws : List Window) (a : Gates m ws) : Accepted m ws := by
  have p := (fixed_path a.val (trace a.val)).mpr rfl
  exact ⟨trace a.val,p.1,(checked ..).mpr a.property.2,fun i =>
    (increment ..).mp (p.2 i) ▸ compatible (m i) (a.val i) (a.property.1 i)⟩

noncomputable def paths (m : Fin n → Option Name) (ws : List Window) : Gates m ws ≃ Accepted m ws :=
  Equiv.ofBijective (toPath m ws) (by
    constructor
    · intro a b eq
      have same : trace a.val=trace b.val := congrArg Subtype.val eq
      have ta := ((fixed_path a.val (trace a.val)).mpr rfl).2
      have tb := ((fixed_path b.val (trace b.val)).mpr rfl).2
      rw [← same] at tb
      apply Subtype.ext
      funext i
      have ha := (increment ..).mp (ta i)
      have hb := (increment ..).mp (tb i)
      have uniq := (one_gate ..).mp ((toPath m ws a).property.2.2 i)
      exact uniq.unique ⟨a.property.1 i,ha⟩ ⟨b.property.1 i,hb⟩
    · intro p
      choose a h using fun i => ((one_gate ..).mp (p.property.2.2 i)).exists
      have eq := (fixed_path a p.val).mp ⟨p.property.1,fun i => (increment ..).mpr (h i).2⟩
      exact ⟨⟨a,fun i => (h i).1,(checked ..).mp (eq ▸ p.property.2.1)⟩,Subtype.ext eq.symm⟩)

/-- Without the slot filter, a blank has more representatives at zero. -/
theorem raw_blank : ∀ r : Z, (Finset.univ.filter (fun g : Gate => modNine g=r)).card =
    if r=0 then 8 else 7 := by decide

/-- An unordered slot reads the sign orbit of the increment. -/
def orbit (x : Z) : Fin 5 := ⟨min x.val (9-x.val), by have := x.isLt; omega⟩

private theorem slot_orbit : ∀ g : Gate, orbit (delta (name (slot g)))=orbit (modNine g) := by decide

def slotWeight {R : Type} [Zero R] (m : Option Name) (v : Fin 5 → R) (s : Name) : R :=
  if keep m s then v (orbit (delta s)) else 0

open scoped Classical in
theorem weighted {R : Type} [CommSemiring R] (m : Fin n → Option Name) (ws : List Window)
    (v : Fin n → Fin 5 → R) :
    (∑ a : Fin n → Gate, if tests (List.ofFn a) ws then
      ∏ i, slotWeight (m i) (v i) (name (slot (a i))) else 0) =
    ∑ p : Accepted m ws, ∏ i, v i (orbit (p.val i.succ-p.val i.castSucc)) := by
  classical
  rw [← (paths m ws).sum_comp]
  let f (a : Fin n → Gate) := ∏ i, v i (orbit (modNine (a i)))
  trans ∑ a : Gates m ws, f a.val
  · trans ∑ a ∈ Finset.univ.filter (fun a : Fin n → Gate =>
        (∀ i, kept (m i) (a i)=true) ∧ tests (List.ofFn a) ws), f a
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases passed : tests (List.ofFn a) ws
      · by_cases allKept : ∀ i, kept (m i) (a i)=true
        · have shown (i : Fin n) : keep (m i) (name (slot (a i)))=true := allKept i
          simp [passed,allKept,slotWeight,shown,slot_orbit,f]
        · obtain ⟨i,bad⟩ := not_forall.mp allKept
          simp only [passed,ite_true,allKept,false_and,ite_false]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad)
      · simp [passed]
    · exact Finset.sum_subtype _ (fun _ => by simp) _
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro i _
    have changeAt := (increment ..).mp (((fixed_path a.val (trace a.val)).mpr rfl).2 i)
    exact congrArg (fun x => v i (orbit x)) changeAt

end D5.S3.Geometry.AngularReadouts.CanonicalGatePaths
