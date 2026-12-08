/- GID: D5/S3/Geometry/AngularReadouts/PrimitiveGateReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PrimitiveGateReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summation over primitive integer representatives of positive projective rays preserves the directed palette graph decision and the exact rational permanent projection. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal
import D5.S3.Geometry.AngularReadouts.SortedRayRecords
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnRook
import D5.S3.Geometry.AngularReadouts.TwoSlotGuardedDecision

namespace D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction
open BlueprintRayAddress ProjectiveRayTerminal SortedRayRecords IntervalBlueprintSlots
open IntervalSlotReader IntervalTape FreeSlotPolynomial FreeSlotPrefixSum MvPolynomial
open TwoSlotDifferenceClasses TwoSlotReturnBlock
set_option autoImplicit false

def unpack (c : Fin 3) (w : Word) := (SortedRayRecords.parse w).map (gates c)

private def digitsOf {n : ℕ} (c : Fin 3) (a : Fin n → Gate) : Fin (3*n) → Fin 4 :=
  let w := word (blocksFor c (List.ofFn a))
  fun j => w.get ⟨j.val,by simp [w,size]⟩

private theorem list_digits {n : ℕ} (c : Fin 3) (a : Fin n → Gate) :
    List.ofFn (digitsOf c a)=word (blocksFor c (List.ofFn a)) := by
  apply List.ext_get
  · simp [size]
  · intros; simp [List.get_eq_getElem,digitsOf]

private theorem inverse {n : ℕ} (c : Fin 3) (a : Fin n → Gate) :
    unpack c (List.ofFn (digitsOf c a))=some (List.ofFn a) := by
  simp [unpack,list_digits,parse_word,gates_blocksFor]

private noncomputable def tapeEquiv (n : ℕ) (c : Fin 3) : (Fin n → Gate) ≃ (Fin (3*n) → Fin 4) :=
  Equiv.ofBijective (digitsOf c) <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    have eq := congrArg (fun f => unpack c (List.ofFn f)) h
    change unpack c (List.ofFn (digitsOf c a))=unpack c (List.ofFn (digitsOf c b)) at eq
    rw [inverse,inverse] at eq
    exact List.ofFn_injective (Option.some.inj eq),by simp [pow_mul]⟩

def value {R : Type*} [Zero R] (weight : List Gate → R) (c : Fin 3) (w : Word) :=
  ((unpack c w).map weight).getD 0

def address (c : Fin 3) (gs : List Gate) : Ray := primitive (encode (word (blocksFor c gs)))

theorem address_bound (c : Fin 3) (gs : List Gate) :
    let cap := 3*2^(3*gs.length)
    address c gs≤((cap,cap,cap) : Ray) := by
  simpa only [address,size] using primitive_bound (word (blocksFor c gs))

theorem sum_tapes_bounded {R : Type*} [AddCommMonoid R] (cap n : ℕ) (c : Fin 3)
    (weight : List Gate → R) :
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((primitiveRead (3*n) p).map (value weight c)).getD 0 =
      ∑ a : Fin n → Gate, if address c (List.ofFn a)≤((cap,cap,cap) : Ray)
        then weight (List.ofFn a) else 0 := by
  rw [primitive_box_bounded]
  rw [← (tapeEquiv n c).sum_comp (fun b =>
    if primitive (encode (List.ofFn b))≤((cap,cap,cap) : Ray) then value weight c (List.ofFn b) else 0)]
  apply Finset.sum_congr rfl
  intro a _
  change (if primitive (encode (List.ofFn (digitsOf c a)))≤_ then
    ((unpack c (List.ofFn (digitsOf c a))).map weight).getD 0 else 0)=_
  rw [inverse,list_digits]
  rfl

theorem sum_tapes {R : Type*} [AddCommMonoid R] (n : ℕ) (c : Fin 3) (weight : List Gate → R) :
    let cap := 3*2^(3*n)
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((primitiveRead (3*n) p).map (value weight c)).getD 0 =
      ∑ a : Fin n → Gate, weight (List.ofFn a) := by
  dsimp only
  rw [sum_tapes_bounded]
  apply Finset.sum_congr rfl
  intro a _
  exact ite_eq_left (by simpa using address_bound c (List.ofFn a))

open scoped Classical in
/-- The family is defined by summing a product of frame variables at each
    primitive triple in the explicit coordinate box. -/
noncomputable def polynomial (n : ℕ) (ws : List Window) : MvPolynomial (Fin n × Name) ℚ :=
  let cap := 3*2^(3*n)
  let weight := fun gs : List Gate => if SlotCompletion.tests gs ws then
    SlotWeightFilter.term (List.ofFn (fun i : Fin n => fun s => X (R:=ℚ) (i,name s))) (gs.map slot)
    else 0
  ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((primitiveRead (3*n) p).map (value weight 0)).getD 0

theorem guarded (m : ℕ) (ws : List Window) :
    polynomial (3*m) (SlotVisibleFrame.compile m ws)=unrestricted (3*m) (SlotVisibleFrame.compile m ws) := by
  classical
  rw [polynomial,sum_tapes,TetrahedralFanWindows.fan_polynomial]
  apply Finset.sum_congr rfl
  intro a _
  rw [TetrahedralFanWindows.fan_witness,List.map_ofFn,term_fn]
  rfl

theorem graph (a b : Name) (r : Fin 3) (hard : kind a b=directed r)
    {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    let m := IntervalGraphCompiler.length es
    let ws := TwoSlotReturnRecords.compile m (IntervalGraphCompiler.compile es)
    0 < aeval (TwoSlotOrbit.labels a b (fun _ => (1:ℚ))) (polynomial (3*(12*m)) ws) ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  dsimp only
  unfold TwoSlotReturnRecords.compile
  rw [guarded]
  exact TwoSlotGuardedDecision.graph a b r hard es

theorem permanent {R : Type*} [CommRing R] [Algebra ℚ R] (a b : Name) (r : Fin 3)
    (hard : kind a b=directed r) {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    aeval (TwoSlotReturnRook.compact a b r A) (aeval (TwoSlotOrbit.labels a b (X (R:=ℚ)))
      (polynomial (TwoSlotReturnRook.frames k) (TwoSlotReturnRook.windows k))) = A.permanent := by
  unfold TwoSlotReturnRook.windows TwoSlotReturnRecords.compile
  rw [guarded]
  exact TwoSlotReturnRook.exact_permanent a b r hard A

end D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction
