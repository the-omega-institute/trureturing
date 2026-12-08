/- GID: D5/S3/Geometry/AngularReadouts/DirectedRayHeader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DirectedRayHeader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two transpose gates within any directed palette fix one coordinate ordering for all payloads, restore the residue register, and preserve the translated windows. -/
import D5.S3.Geometry.AngularReadouts.SortedRayRecords
import D5.S3.Geometry.AngularReadouts.TwoSlotAxisWidths

namespace D5.S3.Geometry.AngularReadouts.DirectedRayHeader
open BlueprintRayAddress BlueprintAxisInformation IntervalBlueprintSlots IntervalSlotReader
open SortedRayRecords TwoSlotAxisWidths IntervalTape SlotCompletion
set_option autoImplicit false

def transpose (g : Gate) : Gate := Fin.ofNat 64 (8*(g.val%8)+g.val/8)
def lead (g : Gate) := word (blocksFor 0 [g,transpose g])
def embed (ds : Word) (p : Ray) := ds.foldr lift p
private def asc (p : Ray) := p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2
private instance (p : Ray) : Decidable (asc p) := inferInstanceAs (Decidable (_ ∧ _))

/-- A common coordinate order on the three columns of the integer linear
    prefix map certifies the same order on every nonnegative combination. -/
def chamberTest (ds : Word) (i : Fin 6) :=
  [((1,0,0) : Ray),(0,1,0),(0,0,1)].all (fun p => decide (asc (axes (embed ds p) i)))

def certificate (g : Gate) := chamberTest (lead g)

private def combine (p a b c : Ray) : Ray :=
  let f (x y z : ℕ) := p.1*x+p.2.1*y+p.2.2*z
  (f a.1 b.1 c.1,f a.2.1 b.2.1 c.2.1,f a.2.2 b.2.2 c.2.2)

private theorem lift_combine (d : Fin 4) (p a b c : Ray) :
    lift d (combine p a b c)=combine p (lift d a) (lift d b) (lift d c) := by
  fin_cases d <;> simp [lift,combine,mass,Nat.mul_add,add_assoc,add_comm,add_left_comm]

private theorem embed_combine (ds : Word) (p a b c : Ray) :
    embed ds (combine p a b c)=combine p (embed ds a) (embed ds b) (embed ds c) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => change lift d (embed ds _) = _; rw [ih,lift_combine]; rfl

private theorem axes_combine (i : Fin 6) (p a b c : Ray) :
    axes (combine p a b c) i=combine p (axes a i) (axes b i) (axes c i) := by fin_cases i <;> rfl

private theorem combine_asc (p a b c : Ray) (ha : asc a) (hb : asc b) (hc : asc c) :
    asc (combine p a b c) := by
  have add (a b c x y z : ℕ) (h₁ : a≤x) (h₂ : b≤y) (h₃ : c≤z) :
      p.1*a+p.2.1*b+p.2.2*c ≤ p.1*x+p.2.1*y+p.2.2*z :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
      (Nat.mul_le_mul_left _ h₃)
  exact ⟨add _ _ _ _ _ _ ha.1 hb.1 hc.1,add _ _ _ _ _ _ ha.2 hb.2 hc.2⟩

def undo : Fin 6 → Fin 6 := ![0,2,1,3,4,5]

theorem restore_word (ds : Word) (i : Fin 6) (h : chamberTest ds i=true) (p : Ray) :
    axes (key (embed ds p)) (undo i)=embed ds p := by
  have col := h
  simp only [chamberTest,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at col
  have rep : p=combine p (1,0,0) (0,1,0) (0,0,1) := by simp [combine]
  have ordered : asc (axes (embed ds p) i) := by
    conv => arg 1; arg 1; arg 2; rw [rep]
    rw [embed_combine,axes_combine]
    exact combine_asc _ _ _ _ col.1 col.2.1 col.2.2
  have fixed (r : Ray) (hr : asc r) : key r=r := by
    obtain ⟨x,y,z⟩ := r
    simp [asc] at hr
    simp [key,Prod.ext_iff]
    omega
  rw [← key_invariant (embed ds p) i,fixed _ ordered]
  fin_cases i <;> rfl

theorem restore_header (g : Gate) (i : Fin 6) (h : certificate g i=true) (p : Ray) :
    axes (key (embed (lead g) p)) (undo i)=embed (lead g) p := restore_word (lead g) i h p

theorem same_slot_neutral : ∀ (g : Gate) (q : Fin 9),
    slot (transpose g)=slot g ∧ accumulate (accumulate q g) (transpose g)=q := by decide +kernel

private def forward (a : FreeSlotPolynomial.Name) : Gate := Fin.ofNat 64 (8*a.val.1.val+a.val.2.val)

/-- The candidate and its transpose stay in a single allowed slot. -/
theorem available : ∀ a b, isDirected a b=true →
    ∃ g : Gate, accepted a b g=true ∧ ∃ i, certificate g i=true := by
  have slotTest : ∀ a : FreeSlotPolynomial.Name, a.val.2.val-a.val.1.val ∈ ([1,2,4,5,7] : List ℕ) →
      (∃ i, certificate (forward a) i=true) ∨ (∃ i, certificate (transpose (forward a)) i=true) := by
    decide +kernel
  have gap : ∀ a b, isDirected a b=true →
      a.val.2.val-a.val.1.val ∈ ([1,2,4,5,7] : List ℕ) := by decide +kernel
  have same : ∀ a b, accepted a b (forward a)=true ∧ accepted a b (transpose (forward a))=true := by decide +kernel
  intro a b h
  rcases slotTest a (gap a b h) with yes|yes
  · exact ⟨_,(same a b).1,yes⟩
  · exact ⟨_,(same a b).2,yes⟩

theorem encode_append (u v : Word) : encode (u++v)=embed u (encode v) := by
  induction u with
  | nil => rfl
  | cons d ds ih => change lift d (encode (ds++v))=_; rw [ih]; rfl

def packed (g : Gate) (gs : List Gate) := key (encode (word (blocksFor 0 (g::transpose g::gs))))

theorem exact_read (g : Gate) (i : Fin 6) (h : certificate g i=true) (gs : List Gate) :
    readGates (gs.length+2) 0 (axes (packed g gs) (undo i))=some (g::transpose g::gs) := by
  let k := fromGate 0 g
  let l := fromGate (frameRead 0 k).2 (transpose g)
  let tail := word (blocksFor (frameRead (frameRead 0 k).2 l).2 gs)
  have join : word (blocksFor 0 (g::transpose g::gs)) = lead g ++ tail := rfl
  have coords : axes (packed g gs) (undo i)=encode (word (blocksFor 0 (g::transpose g::gs))) := by
    unfold packed
    rw [join,encode_append,restore_header g i h]
  rw [coords]
  simpa using read_encoded 0 (g::transpose g::gs)

def move (w : Window) : Window := ⟨w.first+2,w.last+2,w.color⟩

theorem windows (g : Gate) (gs : List Gate) (ws : List Window) :
    tests (g::transpose g::gs) (ws.map move) ↔ tests gs ws := by
  simp [tests,slice,move]

theorem one_gate_cannot_reset : ∀ a b, isDirected a b=true → ∀ g, accepted a b g=true →
    accumulate 1 g ≠ 1 := by decide +kernel

/-- The image test discards scaled representatives and independently checks
    input length and both header gates before returning a payload. -/
def verify (g : Gate) (i : Fin 6) (n : ℕ) (p : Ray) : Option (List Gate) := do
  let a::b::gs ← readGates (n+2) 0 (axes p (undo i)) | none
  if a=g ∧ b=transpose g ∧ gs.length=n ∧ packed g gs=p then some gs else none

theorem verifies_iff (g : Gate) (i : Fin 6) (h : certificate g i=true) (n : ℕ) (p : Ray) (gs : List Gate) :
    verify g i n p = some gs ↔ gs.length=n ∧ packed g gs=p := by
  constructor
  · intro ok
    unfold verify at ok
    cases res : readGates (n+2) 0 (axes p (undo i)) with
    | none => simp [res] at ok
    | some list =>
      cases list with
      | nil => simp [res] at ok
      | cons a tail =>
        cases tail with
        | nil => simp [res] at ok
        | cons b bs =>
          simp [res] at ok
          rcases ok with ⟨⟨_,_,len,hp⟩,rfl⟩
          exact ⟨len,hp⟩
  · rintro ⟨rfl,rfl⟩
    simp [verify,exact_read g i h gs]

theorem sorted_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (g : Gate) (i : Fin 6) (h : certificate g i=true)
    (records : Finset (Fin n → Gate)) (weight : List Gate → R) :
    ∑ p ∈ records.image (fun a => packed g (List.ofFn a)), ((verify g i n p).map weight).getD 0 =
      ∑ a ∈ records, weight (List.ofFn a) := by
  have readback (a : Fin n → Gate) : verify g i n (packed g (List.ofFn a))=some (List.ofFn a) :=
    (verifies_iff g i h n _ _).mpr ⟨List.length_ofFn,rfl⟩
  have inj : Function.Injective (fun a : Fin n → Gate => packed g (List.ofFn a)) := by
    intro a b eq
    have he := congrArg (verify g i n) eq
    change verify g i n (packed g (List.ofFn a))=verify g i n (packed g (List.ofFn b)) at he
    rw [readback,readback] at he
    exact List.ofFn_injective (Option.some.inj he)
  rw [Finset.sum_image inj.injOn]
  simp [readback]

end D5.S3.Geometry.AngularReadouts.DirectedRayHeader
