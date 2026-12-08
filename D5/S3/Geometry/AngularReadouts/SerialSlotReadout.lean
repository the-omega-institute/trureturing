/- GID: D5/S3/Geometry/AngularReadouts/SerialSlotReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialSlotReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One marked spoke per leaf reads its sign orbit on the native time axis, so arbitrary orbit weights lift to per-slot weights on ordered gate words. -/
import D5.S3.Geometry.AngularReadouts.SerialEdgeFibers

namespace D5.S3.Geometry.AngularReadouts.SerialSlotReadout
open SerialEdgeWindows SerialEdgeFibers CanonicalGatePaths FreeSlotPrefixSum GapStarEdges
open IntervalSlotReader IntervalTape
set_option autoImplicit false
variable {V R : Type} {n : ℕ} [DecidableEq V] [Fintype V] [CommSemiring R]

def leaf (l r : Fin n → V) (p : Fin n × Bool) := if p.2 then r p.1 else l p.1

def shot (p : Fin n × Bool) := frame p.1 (if p.2 then 5 else 2)

theorem shot_injective : Function.Injective (shot (n:=n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have eq := congrArg Fin.val h
  cases a <;> cases b <;> simp [shot,frame] at eq ⊢ <;> first | exact Fin.ext (by omega) | omega

def select (l r : Fin n → V) (all : Covered l r) (v : V) : Fin n × Bool :=
  let hits := (List.finRange n).flatMap (fun i => [(i,false),(i,true)])
  let pick := hits.find? (fun p => decide (leaf l r p=v))
  pick.get (Option.isSome_iff_ne_none.mpr (by
    intro h
    obtain ⟨i,hl|hr⟩ := all v
    · exact (List.find?_eq_none.mp h (i,false) (by simp [hits])) (by simp [leaf,hl])
    · exact (List.find?_eq_none.mp h (i,true) (by simp [hits])) (by simp [leaf,hr])))

omit [Fintype V] in
theorem selected (l r : Fin n → V) (all : Covered l r) (v : V) : leaf l r (select l r all v)=v := by
  unfold select
  generalize_proofs present
  simpa using List.find?_some (Option.some_get present).symm

omit [Fintype V] in
theorem measured (s : Fin n → Names) (l r : Fin n → V) (all : Covered l r) (x : Data s l r) (p : Fin n × Bool) :
    let t := shot p
    let path := (traces s l r all x).val
    orbit (path t.succ-path t.castSucc) = orbit (x.1 (leaf l r p)) := by
  have symmetric : ∀ a : Z, orbit (-a)=orbit a := by decide
  obtain ⟨i,b⟩ := p
  cases b with
  | false =>
    change orbit (paint s l r x (label l r (pos i 3))-paint s l r x (label l r (pos i 2)))=_
    rw [atPos,atPos]
    change orbit (1+x.1 (l i)-1)=orbit (x.1 (l i))
    congr 1; abel
  | true =>
    change orbit (paint s l r x (label l r (pos i 6))-paint s l r x (label l r (pos i 5)))=_
    rw [atPos,atPos]
    change orbit (1-(1+x.1 (r i)))=orbit (x.1 (r i))
    rw [show 1-(1+x.1 (r i))= -x.1 (r i) by abel,symmetric]

def readout (l r : Fin n → V) (all : Covered l r) (w : V → Fin 5 → R) (t : Fin (6*n)) (o : Fin 5) :=
  ∏ v, if t=shot (select l r all v) then w v o else 1

theorem frame_weights (l r : Fin n → V) (all : Covered l r) (w : V → Fin 5 → R) (t : Fin (6*n)) :
    (∀ o, readout l r all w t o=1) ∨ ∃ v, t=shot (select l r all v) ∧ ∀ o, readout l r all w t o=w v o := by
  classical
  by_cases on : ∃ v, t=shot (select l r all v)
  · obtain ⟨v,h⟩ := on
    have same (u : V) : t=shot (select l r all u) ↔ u=v := by
      constructor
      · intro eq
        have e := congrArg (leaf l r) (shot_injective (eq.symm.trans h))
        simpa [selected] using e
      · rintro rfl; exact h
    exact Or.inr ⟨v,h,fun o => by simp [readout,same]⟩
  · exact Or.inl (fun o => by simp [readout,not_exists.mp on])

theorem entry (l r : Fin n → V) (all : Covered l r) (w : V → Fin 5 → R) (t : Fin (6*n)) (o : Fin 5) :
    readout l r all w t o=1 ∨ ∃ v, readout l r all w t o=w v o := by
  rcases frame_weights l r all w t with plain|⟨v,_,h⟩
  · exact Or.inl (plain o)
  · exact Or.inr ⟨v,h o⟩

private noncomputable instance dataFintype (s : Fin n → Names) (l r : Fin n → V) : Fintype (Data s l r) :=
  inferInstanceAs (Fintype ((c : V → Z) × ((i : Fin n) → SixFrameResidueLifts.Middle (s i) (c (r i)-c (l i)))))

open scoped Classical in
theorem weights (s : Fin n → Names) (l r : Fin n → V) (all : Covered l r) (w : V → Fin 5 → R) :
    (∑ a : Fin (6*n) → Gate, if SlotCompletion.tests (List.ofFn a) (windows l r) then
      ∏ i, slotWeight (mask s i) (readout l r all w i) (FreeSlotPolynomial.name (slot (a i))) else 0) =
    ∑ x : Data s l r, ∏ v, w v (orbit (x.1 v)) := by
  classical
  rw [CanonicalGatePaths.weighted]
  let val (p : Accepted (mask s) (windows l r)) := ∏ i, readout l r all w i (orbit (p.val i.succ-p.val i.castSucc))
  trans ∑ p, val p
  · exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
  rw [← (traces s l r all).sum_comp val]
  dsimp only [val]
  apply Finset.sum_congr rfl
  intro x _
  unfold readout
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  simp only [Finset.prod_ite_eq',Finset.mem_univ,ite_true,measured,selected]

end D5.S3.Geometry.AngularReadouts.SerialSlotReadout
