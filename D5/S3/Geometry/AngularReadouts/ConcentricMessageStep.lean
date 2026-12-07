/- GID: D5/S3/Geometry/AngularReadouts/ConcentricMessageStep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricMessageStep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reading one more physical frame updates the minimum deterministic message using just the previous message and the visible slot. -/
import D5.S3.Geometry.AngularReadouts.ConcentricCutMessages

namespace D5.S3.Geometry.AngularReadouts.ConcentricMessageStep
open ConcentricCutRank ConcentricCutMessages ConcentricSlotWindows FreeSlotPolynomial
set_option autoImplicit false
variable {k : ℕ} (m : Mask k) (i : Fin (Length k))

def mark : Mask k := fun j => m j || decide (j=i)

def extend (l : Side m true → Name) (x : Name) (j : Side (mark m i) true) :=
  if h : m j.val=true then l ⟨j.val,h⟩ else x

private def prepend (x : Name) (r : Side (mark m i) false → Name) (j : Side m false) :=
  if h : mark m i j.val=true then x else r ⟨j.val,h⟩

private theorem rejoin (l : Side m true → Name) (x : Name) (r : Side (mark m i) false → Name) :
    join (mark m i) (extend m i l x) r = join m l (prepend m i x r) := by
  funext j
  by_cases h : m j=true
  · have hm : mark m i j=true := by simp [mark,h]
    simp [join,extend,h,hm]
  · by_cases hm : mark m i j=true <;> simp [join,extend,prepend,h,hm]

variable (cs : Fin k → Fin 3)

/-- A reachable representative gives a finite transition table on the minimum message sets. -/
noncomputable def step (p : Message cs m) (x : Name) : Message cs (mark m i) :=
  encode cs (mark m i) (extend m i (Classical.choose (represented cs m p)) x)

theorem step_encode (l : Side m true → Name) (x : Name) :
    step m i cs (encode cs m l) x = encode cs (mark m i) (extend m i l x) := by
  apply decode_injective
  funext r
  simp only [step,correct,rejoin]
  rw [←correct,←correct,Classical.choose_spec (represented cs m (encode cs m l))]

/-- The input accessor is queried only at the successive positions of the supplied order. -/
noncomputable def run (cs : Fin k → Fin 3) (s : Fin (Length k) → Name) (m : Mask k)
    (p : Message cs m) : (order : List (Fin (Length k))) → Message cs (order.foldl mark m)
  | [] => p
  | j::js => run cs s (mark m j) (step m j cs p (s j)) js

theorem run_encode (s : Fin (Length k) → Name) (order : List (Fin (Length k))) :
    run cs s m (encode cs m (fun a => s a.val)) order =
      encode cs (order.foldl mark m) (fun a => s a.val) := by
  induction order generalizing m with
  | nil => rfl
  | cons j js ih =>
    have record : extend m j (fun a => s a.val) (s j) = fun a => s a.val := by
      funext a
      by_cases h : m a.val=true
      · simp [extend,h]
      · have hm : mark m j a.val=true := a.property
        have eq : a.val=j := by simpa [mark,h] using hm
        simp [extend,eq]
    simp only [run,step_encode,record,List.foldl_cons,ih]

end D5.S3.Geometry.AngularReadouts.ConcentricMessageStep
