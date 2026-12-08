/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotReturnRecords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotReturnRecords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Thirty-six physical two-slot frames per Boolean position reproduce the weighted accepted records of every well-formed interval tape. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnWeights

namespace D5.S3.Geometry.AngularReadouts.TwoSlotReturnRecords
open TwoSlotReturnTape TwoSlotReturnWeights TwoSlotReturnBlock TwoSlotDifferenceClasses
open FreeSlotPrefixSum FreeSlotPolynomial DiagonalSlotWiring IntervalTape SlotCompletion
open IntervalSlotReader IntervalRecordCount SlotWeightFilter MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def compile (m : ℕ) (ws : List Window) := SlotVisibleFrame.compile (12*m) (windows m (ws.map shift))

theorem resources (m : ℕ) (ws : List Window) : (compile m ws).length=26*m+ws.length := by
  rw [compile,SlotVisibleFrame.window_count,window_count,List.length_map]; omega

private def encode (z : Fin m → Bool) : Path m := trace (SlotCompletion.hidden ∘ z)

private theorem edge (z : Fin m → Bool) (i : Fin m) :
    encode z i.succ-encode z i.castSucc=if z i then 6 else 3 := by
  have e := ((fixed_path (SlotCompletion.hidden ∘ z) (encode z)).mpr rfl).2 i
  have delta : ∀ (a b : Fin 9) (x : Bool), accumulate a (SlotCompletion.hidden x)=b ↔ b-a=(if x then 6 else 3) := by decide
  exact (delta ..).mp e

private theorem read (z : Fin m → Bool) : bit (encode z)=z := by funext i; simp [bit,edge]
private theorem write (p : Path m) (ok : signed p) (root : p 0=1) : encode (bit p)=p := by
  symm
  apply (fixed_path ..).mp ⟨root,?_⟩
  intro i
  have delta : ∀ a b : Fin 9, b-a=3 ∨ b-a=6 → accumulate a (SlotCompletion.hidden (decide (b-a=6)))=b := by decide
  exact delta _ _ (ok i)

private theorem checks (z : Fin m → Bool) (ws : List Window) (fit : ∀ w ∈ ws, Fits m w) :
    allowed (encode z) (ws.map shift) ↔ passes ws (List.ofFn z) := by
  have fit' : ∀ w ∈ ws, Fits (List.ofFn z).length w := by simpa using fit
  have start : encode z 0=1 := rfl
  rw [allowed,and_iff_right start,encode,checked,← oriented_tests _ _ fit',List.map_ofFn]

open scoped Classical in
theorem words (a b : Name) (r : Fin 3) (h : kind a b=directed r) (w : Fin m × Bool → R)
    (ws : List Window) (fit : ∀ v ∈ ws, Fits m v) :
    aeval (substitution a b r w) (unrestricted (3*(12*m)) (compile m ws)) =
      ∑ z : Fin m → Bool, if passes ws (List.ofFn z) then ∏ i, w (i,z i) else 0 := by
  classical
  rw [compile,signed_sum a b r h]
  let src := Finset.univ.image (encode (m:=m))
  have off (p : Path m) (_ : p∈Finset.univ) (out : p∉src) :
      (if allowed p (ws.map shift) ∧ signed p then ∏ i, w (i,bit p i) else 0)=0 := by
    apply ite_eq_right
    rintro ⟨g,sg⟩
    exact out (Finset.mem_image.mpr ⟨bit p,Finset.mem_univ _,write p sg g.1⟩)
  rw [← Finset.sum_subset (Finset.subset_univ src) off,Finset.sum_image (Function.LeftInverse.injective read).injOn]
  apply Finset.sum_congr rfl
  intro z _
  have sg : signed (encode z) := fun i => by rw [edge]; cases z i <;> simp
  simp only [checks z ws fit,read]
  split_ifs <;> tauto

theorem record_sum (a b : Name) (r : Fin 3) (h : kind a b=directed r) (w : Fin m → R)
    (ws : List Window) (fit : ∀ v ∈ ws, Fits m v) :
    aeval (substitution a b r (fun (p : Fin m × Bool) => if p.2 then w p.1 else 1))
      (unrestricted (3*(12*m)) (compile m ws)) =
      ∑ xs ∈ records m ws, bitTerm (List.ofFn w) xs := by
  classical
  rw [words _ _ _ h _ _ fit,records,Finset.sum_filter,Finset.sum_image List.ofFn_injective.injOn]
  apply Finset.sum_congr rfl
  intro z _
  simp only [SlotRegisterWeights.bit_product]

end D5.S3.Geometry.AngularReadouts.TwoSlotReturnRecords
