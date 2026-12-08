/- GID: D5/S3/Geometry/AngularReadouts/SlotOrderBox
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotOrderBox
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Permuting one corner frame through diagonal centre slots changes the exact minimum coordinate cap from seven to an exponential in the number of listed frames. -/
import D5.S3.Geometry.AngularReadouts.SparsePinnedRay

namespace D5.S3.Geometry.AngularReadouts.SlotOrderBox
open BlueprintRayAddress IntervalSlotReader IntervalBlueprintSlots ProjectiveRayTerminal
set_option autoImplicit false

private def block (center : Bool) : Block := if center then (0,0,0) else (1,1,1)
private def label (center : Bool) : Slot := if center then (7,7) else (0,0)

private theorem table : ∀ b, (frameRead 0 (block b)).2=0 ∧
    slot (frameRead 0 (block b)).1=label b ∧
    ∀ k, slot (frameRead 0 k).1=label b → k=block b := by decide

private theorem decode (ks : List Block) (bs : List Bool) :
    (gates 0 ks).map slot=bs.map label ↔ ks=bs.map block := by
  induction bs generalizing ks with
  | nil => cases ks <;> simp [gates]
  | cons b bs ih =>
    cases ks with
    | nil => simp [gates]
    | cons k ks =>
      simp only [gates,List.map_cons,List.cons.injEq]
      constructor
      · rintro ⟨head,tail⟩
        obtain rfl := (table b).2.2 k head
        exact ⟨rfl,(ih ks).mp (by simpa only [(table b).1] using tail)⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨(table b).2.1,by rw [(table b).1]; exact (ih _).mpr rfl⟩

/-- A completely prescribed list, with initial offset zero and no windows. -/
def reads (bs : List Bool) (r : Ray) :=
  ∃ ks, primitiveRead (3*bs.length) r=some (word ks) ∧ (gates 0 ks).map slot=bs.map label

/-- Register every prescribed position with the sparse native verifier. -/
def pins (bs : List Bool) : SparseSlotOrientations.Pins bs.length where
  entries := (List.finRange bs.length).map fun i => ⟨i,FreeSlotPolynomial.name (label bs[i])⟩
  nodupKeys := by simp [List.NodupKeys,List.keys,List.map_map,Function.comp_def,List.nodup_finRange]

theorem checked (bs : List Bool) (r : Ray) :
    SparsePinnedRay.verify (pins bs) [] 0 r=true ↔ reads bs r := by
  have canon : ∀ b, FreeSlotPolynomial.readName (FreeSlotPolynomial.name (label b))=label b := by decide
  rw [SparsePinnedRay.verify_iff]
  constructor
  · rintro ⟨ks,hr,_,hs⟩
    refine ⟨ks,hr,?_⟩
    have len := ((primitive_iff ..).mp hr).1
    rw [SortedRayRecords.word_size] at len
    apply List.ext_getElem
    · simp [gates_length]; omega
    · intro i hi hj
      have lt : i<bs.length := by simpa using hj
      let j : Fin bs.length := ⟨i,lt⟩
      have mem : (⟨j,FreeSlotPolynomial.name (label bs[j])⟩ : SparseSlotOrientations.Pin bs.length)
          ∈ (pins bs).entries := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
      have h := hs _ mem
      change ((gates 0 ks)[i]?).map slot=some _ at h
      simp only [List.getElem_map] at ⊢
      simpa [List.getElem?_eq_getElem (by simpa using hi : i<(gates 0 ks).length),canon,j] using h
  · rintro ⟨ks,hr,hs⟩
    refine ⟨ks,hr,by simp [SlotCompletion.tests],?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have eq := congrArg (fun xs : List Slot => xs[i.val]?) hs
    simpa [List.getElem?_map,i.isLt,canon] using eq

private def raw (bs : List Bool) := encode (word (bs.map block))

theorem unique (bs : List Bool) (r : Ray) : reads bs r ↔ r=primitive (raw bs) := by
  constructor
  · rintro ⟨ks,read,eq⟩
    rw [(decode ks bs).mp eq] at read
    exact ((primitive_iff ..).mp read).2
  · rintro rfl
    exact ⟨_,(primitive_iff ..).mpr ⟨by simp [SortedRayRecords.word_size],rfl⟩,(decode _ _).mpr rfl⟩

private def pair (p : Ray) := lift 0 (lift 0 (lift 0 (lift 0 (lift 0 (lift 0 p)))))
private theorem prepend (bs : List Bool) : raw (true::true::bs)=pair (raw bs) := rfl

private theorem pair_eq (a b : ℕ) : pair (a,b,b)=(22*a+42*b,21*a+43*b,21*a+43*b) := by
  simp only [pair,lift]
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

def centers (m : ℕ) := 2*(m+1)
def late (m : ℕ) := List.replicate (centers m) true ++ [false]
def early (m : ℕ) := false :: List.replicate (centers m) true

private theorem central (k : ℕ) : raw (List.replicate k true)=scale (8^k) (1,1,1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change lift 0 (lift 0 (lift 0 (raw (List.replicate k true))))=_
    rw [ih,pow_succ]
    simp only [lift,scale,mul_one]
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem early_ray (m : ℕ) (r : Ray) : reads (early m) r ↔ r=(7,1,1) := by
  rw [unique]
  change (r=primitive (lift 1 (lift 1 (lift 1 (raw (List.replicate (centers m) true)))))) ↔ _
  rw [central,lift_scale,lift_scale,lift_scale,primitive_scale _ (by positivity)]
  rfl

private def low : ℕ → ℕ
  | 0 => 95
  | m+1 => 64*low m+63

private theorem low_eq (m : ℕ) : low m+1=96*64^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [low,pow_succ]; omega

private theorem low_mod (m : ℕ) : low m%3=2 := by
  have h := low_eq m
  omega

private theorem late_raw (m : ℕ) : raw (late m)=scale 2 (low m+3,low m,low m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have eq : late (m+1)=true::true::late m := by
      simp [late,show centers (m+1)=centers m+1+1 by simp [centers]; omega,List.replicate_succ]
    rw [eq,prepend,ih]
    change pair (2*(low m+3),2*low m,2*low m)=_
    rw [pair_eq]
    simp only [scale,low,Prod.mk.injEq]
    omega

theorem late_ray (m : ℕ) (r : Ray) : reads (late m) r ↔ r=(low m+3,low m,low m) := by
  rw [unique,late_raw,primitive_scale 2 (by decide)]
  have co : content (low m+3,low m,low m)=1 := by
    change Nat.gcd (low m+3) (Nat.gcd (low m) (low m))=1
    rw [Nat.gcd_self,Nat.gcd_comm,Nat.add_comm,Nat.gcd_add_self_right,Nat.gcd_comm,Nat.gcd_rec,low_mod]
    decide
  simp [primitive,co]

def fits (B : ℕ) (bs : List Bool) := ∃ r : Ray, r≤(B,B,B) ∧ reads bs r

/-- The two inputs have identical slot counts and differ only in order. -/
theorem thresholds (m B : ℕ) :
    (fits B (early m) ↔ 7≤B) ∧ (fits B (late m) ↔ 96*64^m+2≤B) := by
  have eq := low_eq m
  have one (p : Ray) : (∃ r ≤ ((B,B,B) : Ray), r=p) ↔ p≤(B,B,B) := ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨p,h,rfl⟩⟩
  simp only [fits,early_ray,late_ray,one]
  change ((7≤B ∧ 1≤B ∧ 1≤B) ↔ _) ∧ ((low m+3≤B ∧ low m≤B ∧ low m≤B) ↔ _)
  omega

end D5.S3.Geometry.AngularReadouts.SlotOrderBox
