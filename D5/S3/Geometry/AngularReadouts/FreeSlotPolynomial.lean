/- GID: D5/S3/Geometry/AngularReadouts/FreeSlotPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FreeSlotPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unrestricted polynomial sums each feasible visible history once and carries an independent variable per frame and unordered slot. -/
import D5.S3.Geometry.AngularReadouts.SlotRegisterWeights

namespace D5.S3.Geometry.AngularReadouts.FreeSlotPolynomial
open UnrestrictedSlotWindows IntervalSlotReader SlotWeightFilter IntervalTape SlotCompletion MvPolynomial
set_option autoImplicit false

abbrev Name := {s : Fin 8 × Fin 8 // s.1≤s.2}

def name (s : Slot) : Name :=
  let a : Fin 8 := ⟨s.1%8,Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨s.2%8,Nat.mod_lt _ (by decide)⟩
  ⟨(min a b,max a b),le_trans (min_le_left ..) (le_max_left ..)⟩

def readName (s : Name) : Slot := (s.val.1.val,s.val.2.val)

theorem names : Fintype.card Name = 36 := by decide
private theorem native : ∀ g : Gate, readName (name (slot g))=slot g := by decide

noncomputable def unrestricted (n : ℕ) (ws : List Window) : MvPolynomial (Fin n × Name) ℚ :=
  ∑ ss ∈ histories n ws, term (List.ofFn (fun j s => X (j,name s))) ss

private theorem map_term {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    (fs : List (Slot → R)) (ss : List Slot) :
    h (term fs ss)=term (fs.map (fun f s => h (f s))) ss := by
  induction fs generalizing ss with
  | nil => cases ss <;> simp [term]
  | cons f fs ih => cases ss <;> simp [term,ih]

private theorem normalize {S : Type*} [CommSemiring S] (fs : List (Slot → S)) (gs : List Gate) :
    term (fs.map (fun f s => f (readName (name s)))) (gs.map slot) = term fs (gs.map slot) := by
  induction fs generalizing gs with
  | nil => rfl
  | cons f fs ih => cases gs <;> simp [term,native,ih]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def substitute (fs : List (Slot → R)) (c : Fin fs.length × Name) : R :=
  fs.get c.1 (readName c.2)

theorem evaluate (fs : List (Slot → R)) (ws : List Window) :
    aeval (substitute fs) (unrestricted fs.length ws)=∑ ss ∈ histories fs.length ws, term fs ss := by
  unfold unrestricted
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ss hs
  obtain ⟨gs,hg⟩ := ((mem_histories _ _ _).mp hs).2
  obtain ⟨rfl,_⟩ := (mem_completions _ _ _).mp hg
  rw [show aeval (substitute fs) (term _ _) = _ from map_term (aeval (substitute fs)).toRingHom _ _]
  simp only [List.map_ofFn,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  have lookup : (fun i : Fin fs.length => fun s : Slot =>
        aeval (substitute fs) (X (i,name s) : MvPolynomial (Fin fs.length × Name) ℚ)) =
      fun i s => fs.get i (readName (name s)) := by simp [substitute]
  change term (List.ofFn (fun i s => aeval (substitute fs) (X (i,name s) : MvPolynomial (Fin fs.length × Name) ℚ))) _ = _
  rw [lookup]
  have reorder : List.ofFn (fun i : Fin fs.length => fun s => fs.get i (readName (name s))) =
      fs.map (fun f s => f (readName (name s))) := by
    conv_rhs => rw [← List.ofFn_get fs,List.map_ofFn]
    rfl
  rw [reorder,normalize]

end D5.S3.Geometry.AngularReadouts.FreeSlotPolynomial
