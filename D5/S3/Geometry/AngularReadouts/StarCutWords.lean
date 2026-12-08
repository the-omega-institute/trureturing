/- GID: D5/S3/Geometry/AngularReadouts/StarCutWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCutWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six named physical frames per edge encode exactly the cut vectors of an arbitrary ordered graph in the original alternating-star windows. -/
import D5.S3.Geometry.AngularReadouts.AlternatingStarColoring

namespace D5.S3.Geometry.AngularReadouts.StarCutWords
open EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring AlternatingStarColoring
set_option autoImplicit false
variable {V : Type}

def zero : Name := ⟨(0,0),by decide⟩
def unit : Name := ⟨(0,1),by decide⟩
def cross (b : Bool) : Name := if b then ⟨(0,2),by decide⟩ else zero

def word (cut : ℕ → Bool) (j : ℕ) : Name :=
  if j%6=3 then cross (cut (j/6)) else if j%3=2 then unit else zero

def records (cut : ℕ → Bool) (f : V → Bool) : List (V × V) → ℕ → Prop
  | [], _ => True
  | e::es,t => (f e.1 != f e.2)=cut t ∧ records cut f es (t+1)

private def decode (h z : Fin 9) := decide (z-h=1)
private def encode (b : Bool) : Fin 9 := if b then 1 else -1

private theorem chunk (cut : ℕ → Bool) (t : ℕ) (x h u v : Fin 9) :
    let m := fun j => some (word cut j)
    (block m (6*t) x h u ∧ block m (6*t+3) u v h) ↔
      x=h ∧ (u-h=1 ∨ u-h= -1) ∧ (v-h=1 ∨ v-h= -1) ∧ (decode h u != decode h v)=cut t := by
  dsimp only
  have form (r : Fin 6) : word cut (6*t+r.val) =
      if r.val=3 then cross (cut t) else if r.val%3=2 then unit else zero := by
    unfold word
    rw [show (6*t+r.val)%6=r.val by omega,show (6*t+r.val)/6=t by omega,
      show (6*t+r.val)%3=r.val%3 by omega]
  have a0 : word cut (6*t)=zero := (form 0)
  have a1 : word cut (6*t+1)=zero := (form 1)
  have a2 : word cut (6*t+2)=unit := (form 2)
  have a3 : word cut (6*t+3)=cross (cut t) := (form 3)
  have a4 : word cut (6*t+3+1)=zero := (form 4)
  have a5 : word cut (6*t+3+2)=unit := (form 5)
  have flat : ∀ x y : Fin 9, step (some zero) (y-x) ↔ y=x := by unfold step; decide
  have out : ∀ x y : Fin 9, step (some unit) (y-x) ↔ y-x=1 ∨ y-x= -1 := by unfold step; decide
  have back : ∀ x y : Fin 9, step (some unit) (x-y) ↔ y-x=1 ∨ y-x= -1 := by unfold step; decide
  have diff : ∀ b x u v, (u-x=1 ∨ u-x= -1) → (v-x=1 ∨ v-x= -1) →
      (step (some (cross b)) (v-u) ↔ (decode x u != decode x v)=b) := by unfold step; decide
  simp only [block,a0,a1,a2,a3,a4,a5,flat]
  constructor
  · rintro ⟨⟨⟨_,rfl,rfl⟩,hu⟩,⟨_,gap,rfl⟩,hv⟩
    exact ⟨rfl,(out ..).mp hu,(back ..).mp hv,(diff _ _ _ _ ((out ..).mp hu) ((back ..).mp hv)).mp gap⟩
  · rintro ⟨rfl,hu,hv,b⟩
    exact ⟨⟨⟨x,rfl,rfl⟩,(out ..).mpr hu⟩,⟨v,(diff _ _ _ _ hu hv).mpr b,rfl⟩,(back ..).mpr hv⟩

private theorem sound (cut : ℕ → Bool) (es : List (V × V)) (t : ℕ) (c : Option V → Fin 9) (x y : Fin 9)
    (hw : walk (fun j => some (word cut j)) c (spokes es) (6*t) x y) :
    records cut (fun v => decode (c none) (c (some v))) es t := by
  induction es generalizing t x with
  | nil => trivial
  | cons e es ih =>
    refine ⟨((chunk ..).mp ⟨hw.1,hw.2.1⟩).2.2.2,ih (t+1) (c none) ?_⟩
    rw [show 6*(t+1)=6*t+3+3 by omega]; exact hw.2.2

private theorem witness (cut : ℕ → Bool) (f : V → Bool) (es : List (V × V)) (t : ℕ)
    (rec : records cut f es t) :
    let c (v : Option V) := v.elim 1 (fun a => encode (f a)+1)
    walk (fun j => some (word cut j)) c (spokes es) (6*t) 1 1 := by
  have rad : ∀ b : Bool, encode b+1-1=1 ∨ encode b+1-1= -1 := by decide
  have inv : ∀ b : Bool, decode 1 (encode b+1)=b := by decide
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    have both := (chunk cut t 1 1 (encode (f e.1)+1) (encode (f e.2)+1)).mpr
      ⟨rfl,rad _,rad _,by simpa only [inv] using rec.1⟩
    exact ⟨both.1,both.2,by rw [show 6*t+3+3=6*(t+1) by omega]; exact ih (t+1) rec.2⟩

theorem cut_iff [DecidableEq V] (es : List (V × V)) (cut : ℕ → Bool) :
    feasible (n:=3*(spokes es).length) (fun i => some (word cut i.val)) (compile threeSlot (spokes es)) ↔
    ∃ f : V → Bool, records cut f es 0 := by
  rw [EdgeBlockPaths.native (fun j => some (word cut j)) (spokes es)]
  constructor
  · rintro ⟨c,y,hw⟩; exact ⟨_,sound cut es 0 c 1 y hw⟩
  · rintro ⟨f,h⟩; exact ⟨_,1,witness cut f es 0 h⟩

end D5.S3.Geometry.AngularReadouts.StarCutWords
