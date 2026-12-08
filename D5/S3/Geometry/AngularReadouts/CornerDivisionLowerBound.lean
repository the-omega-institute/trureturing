/- GID: D5/S3/Geometry/AngularReadouts/CornerDivisionLowerBound
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CornerDivisionLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeated second corners force one full-width divider per raw digit and attain cubic work for the fixed-width shift-subtract implementation. -/
import D5.S3.Geometry.AngularReadouts.RectangularFileCharges

namespace D5.S3.Geometry.AngularReadouts.CornerDivisionLowerBound
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace BinaryDepthReader BinaryRayDivisionWork
set_option autoImplicit false

def ray (n : ℕ) := encode (List.replicate n 2)
private theorem step (n : ℕ) : ray (n+1)=lift 2 (ray n) := by simp [ray,List.replicate_succ,encode]
private theorem pos (n : ℕ) : positive (ray n) := encode_positive _

private theorem no_ones (n : ℕ) : ones (ray n)=0 := by
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨x,y,z⟩ := pos n
    apply Nat.div_eq_of_lt
    simp only [step,lift,mass]
    omega

private theorem unchanged (n : ℕ) : remainder (ray n)=ray n := by
  simpa [no_ones,extend] using decomposition _ (pos n)

private theorem decreases (n : ℕ) : peel (ray (n+1))=some (2,ray n) := by
  simpa [step,scale] using peel_lift 2 (ray n) (pos n)

section Division
variable {w : ℕ} (divide : Divider w) (charge : ℕ → ℕ)
    (spec : ∀ x d, 0 < d → divide x d = (x/d,x%d,charge (x/d).toNat))

include spec

private theorem next_value (n : ℕ) (h : mass (ray n)<2^w) :
    nextUsing divide (ray (n+1))=(some ((2,0),ray n),charge 0) := by
  have sp : spread (ray (n+1))≠0 := by
    intro zero
    obtain ⟨_,xy,_⟩ := (zero_spread _ (pos _)).mp zero
    simp only [step,lift,mass] at xy
    have good := (pos n).1
    omega
  simp [nextUsing,sp,decreases,corner_using divide charge spec _ _ (pos n) h,no_ones,unchanged]

theorem repeated_cost (m fuel : ℕ) (h : mass (ray m)<2^w) (cap : m≤fuel) :
    (walkUsing (nextUsing divide) fuel m (ray m)).2=charge 0*m := by
  induction m generalizing fuel with
  | zero => cases fuel <;> rfl
  | succ m ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel≠0 by omega)
    have small := (peel_mass _ _ _ (decreases m)).trans_lt h
    rw [walkUsing,next_value divide charge spec m small]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_pos,Nat.not_le_of_gt,ite_false,Nat.sub_zero]
      have t := ih f small (by omega)
      rw [t, Nat.mul_succ (charge 0) (m+1), Nat.add_comm]

end Division

private theorem depth_le (m : ℕ) : m≤potential (ray m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have con := corner_shrinks _ _ _ (decreases m) (by decide)
    rw [unchanged] at con
    exact Nat.succ_le_of_lt (ih.trans_lt (drop_potential _ _ (pos m) con))

theorem attained (m : ℕ) :
    let w := (mass (ray m)).size
    m ≤ 2 * w ∧ w ≤ m + 2 ∧ (BinaryRayDivisionWork.read m (ray m)).2=9*w^2*m := by
  let w := (mass (ray m)).size
  have pot : potential (ray m)≤2*w := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide)
  have depth := (depth_le m).trans pot
  have size : w ≤ m + 2 := by
    apply Nat.size_le.mpr
    have large := short_witness (List.replicate m 2)
    simp only [List.length_replicate] at large
    change mass (ray m)≤3*2^m at large
    have positive : 0<2^m := by positivity
    rw [pow_add]; omega
  refine ⟨depth,size,repeated_cost (w:=w) PackedQuotientCircuit.divide (fun _ => 9*w^2) PackedQuotientCircuit.divide_spec m (budget (ray m)) (Nat.lt_size_self _) ?_⟩
  change m≤(2*w+1)*(w+1)
  nlinarith

theorem cubic_floor (m : ℕ) :
    let w := (mass (ray m)).size
    9*w^2*(w-2)≤(BinaryRayDivisionWork.read m (ray m)).2 := by
  obtain ⟨_,bits,actual⟩ := attained m
  rw [actual]
  exact Nat.mul_le_mul_left _ (by omega)

open RectangularQueryFile RectangularFileCharges IntervalBlueprintSlots ProjectiveRayTerminal

/-- A query with k frames, no pins or windows, and the repeated-corner ray as its box. -/
def query (k : ℕ) : Query := ⟨k,ray (3*k),0,[],∅⟩

private theorem frame_word (k : ℕ) :
    word (List.replicate k (2,2,2)) = List.replicate (3*k) 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,word,List.flatMap_cons,← word,ih,Nat.mul_succ]
    simp [IntervalBlueprintSlots.digits,List.replicate_succ]

theorem file_size (k : ℕ) :
    (file (query k)).length ≤ 8*(mass (ray (3*k))).size+6 := by
  let p := ray (3*k)
  have depth := (attained (3*k)).1
  change 3*k ≤ 2*(mass p).size at depth
  have frameBits : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have x := Nat.size_le_size (show p.1 ≤ mass p by unfold mass; omega)
  have y := Nat.size_le_size (show p.2.1 ≤ mass p by unfold mass; omega)
  have z := Nat.size_le_size (show p.2.2 ≤ mass p by unfold mass; omega)
  rw [RectangularQueryFile.length]
  change ([k,p.1,p.2.1,p.2.2,0,0].map fun v => 2*v.size+1).sum ≤ 8*(mass p).size+6
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.size_zero]
  omega

/-- Arbitrarily large accepted files attain cubic divider work in their own bit length. -/
theorem accepted_files (k : ℕ) :
    let q := query k
    let L := (file q).length
    let r := inspect (file q) (ticket q.box)
    r.accepted = true ∧ k ≤ L ∧ r.dividerGates = 9*(mass q.box).size^2*(3*k) ∧
      9*((L-22)/8)^3 ≤ r.dividerGates := by
  dsimp only
  have obs := (observe_iff (3*k) (ray (3*k)) _).mpr
    (And.intro (List.length_replicate (n:=3*k) (a:=(2 : Fin 4))) ⟨1,1,by decide,by decide,rfl⟩)
  have checked : ProjectiveBoxWitness.check (query k).pins (query k).windows (query k).offset
      (query k).box = true := by
    apply (ProjectiveBoxWitness.check_iff ..).mpr
    refine ⟨List.replicate k (2,2,2),?_,?_,?_⟩
    · rw [frame_word]; exact obs
    · simp [query,SlotCompletion.tests]
    · intro x hx; exact (List.not_mem_nil hx).elim
  have yes := (accepted_bytes ..).mpr ⟨query k,(query k).box,rfl,rfl,le_rfl,checked⟩
  let p := ray (3*k)
  let L := (file (query k)).length
  let w := (mass p).size
  obtain ⟨depth,bits,actual⟩ := attained (3*k)
  have upper := file_size k
  have len := file_bound (query k)
  have axisBound : PackedRayBitBounds.axisBits p ≤ L := by
    unfold PackedRayBitBounds.axisBits
    change _ ≤ (file (query k)).length
    change k.size + (p.1.size+p.2.1.size+p.2.2.size) + _ + _ + _ ≤ _ at len
    omega
  have massBound := (PackedRayBitBounds.mass_bits p p le_rfl).trans (Nat.add_le_add_right axisBound 2)
  have header : 6 ≤ L := by
    dsimp only [L]; rw [RectangularQueryFile.length]
    change 6 ≤ ([k,p.1,p.2.1,p.2.2,0,0].map fun v => 2*v.size+1).sum
    simp
    omega
  change 3*k ≤ 2*w at depth
  change w ≤ 3*k+2 at bits
  change L ≤ 8*w+6 at upper
  change w ≤ L+2 at massBound
  have costEq := (on_ticket (query k) (query k).box le_rfl).trans actual
  refine ⟨(all_files ..).1.trans yes,by change k ≤ L; omega,costEq,?_⟩
  rw [costEq]
  change 9*((L-22)/8)^3 ≤ 9*w^2*(3*k)
  have a : (L-22)/8 ≤ w := by omega
  have b : (L-22)/8 ≤ 3*k := by omega
  rw [pow_succ _ 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left a 2)) b

end D5.S3.Geometry.AngularReadouts.CornerDivisionLowerBound
