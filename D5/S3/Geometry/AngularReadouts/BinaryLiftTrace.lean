/- GID: D5/S3/Geometry/AngularReadouts/BinaryLiftTrace
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryLiftTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite tableau of coordinate fields and ternary addition carries certifies every raw word's primitive address uniquely. -/
import D5.S3.Geometry.AngularReadouts.RayBinaryColumns

namespace D5.S3.Geometry.AngularReadouts.BinaryLiftTrace
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveLiftParity RayBinaryColumns
set_option autoImplicit false

def coord (p : Ray) : Fin 3 → ℕ := ![p.1,p.2.1,p.2.2]
abbrev Field (w : ℕ) := Fin 3 → Fin (2^w)
def ray {w : ℕ} (f : Field w) : Ray := ((f 0).val,(f 1).val,(f 2).val)

theorem coord_ray {w : ℕ} (f : Field w) (i : Fin 3) : coord (ray f) i=(f i).val := by
  fin_cases i <;> rfl

private theorem ray_injective (w : ℕ) : Function.Injective (ray (w:=w)) := by
  intro f g eq
  funext i
  exact Fin.ext (by simpa only [coord_ray] using congrArg (fun p => coord p i) eq)

/-- The selected operands are coordinate fields or zero padding. -/
def operands (d : Fin 4) (p : Ray) (i : Fin 3) : Ray :=
  let (x,y,z) := p
  match d with
  | 0 => ![(x,z,0),(x,y,0),(y,z,0)] i
  | 1 => ![(x,y,z),(y,0,0),(z,0,0)] i
  | 2 => ![(z,0,0),(x,y,z),(y,0,0)] i
  | 3 => ![(y,0,0),(z,0,0),(x,y,z)] i

private theorem total (d : Fin 4) (p : Ray) (i : Fin 3) :
    mass (operands d p i)=coord (lift d p) i := by
  fin_cases d <;> fin_cases i <;> simp [mass,operands,coord,lift]

abbrev Wires (w : ℕ) := Fin 3 → Carries (w+1)

def wiring {w : ℕ} (d : Fin 4) (p : Field w) : Wires w := fun i =>
  let a := operands d (ray p) i
  canonical a.1 a.2.1 a.2.2 (w+1)

def Rows {w : ℕ} (d : Fin 4) (p q : Field w) (t : Wires w) :=
  ∀ i : Fin 3, let a := operands d (ray p) i
    Columns (w+1) a.1 a.2.1 a.2.2 ((if halve d (ray p) then 2 else 1)*(q i).val) (t i)

theorem rows_iff {w : ℕ} (d : Fin 4) (p q : Field w) (t : Wires w) :
    Rows d p q t ↔ localStep d (ray p) (ray q) ∧ t=wiring d p := by
  have high : 2^w<2^(w+1) := by
    rw [pow_succ]
    have : 0<2^w := by positivity
    omega
  have each (i : Fin 3) :
      let a := operands d (ray p) i
      a.1<2^(w+1) ∧ a.2.1<2^(w+1) ∧ a.2.2<2^(w+1) := by
    have h (j : Fin 3) := (p j).isLt.trans high
    have h0 : 0<2^(w+1) := by positivity
    fin_cases d <;> fin_cases i <;> simp [operands,ray,h,h0]
  have col (i : Fin 3) := exact_columns (w+1) _ _ _ ((if halve d (ray p) then 2 else 1)*(q i).val)
    (each i).1 (each i).2.1 (each i).2.2 (by have := (q i).isLt; rw [pow_succ]; split <;> omega) (t i)
  have fields (i : Fin 3) : coord (scale (if halve d (ray p) then 2 else 1) (ray q)) i =
      (if halve d (ray p) then 2 else 1)*(q i).val := by fin_cases i <;> rfl
  constructor
  · intro h
    have eq (i) := ((col i).mp (h i)).1
    have outs (i) : coord (lift d (ray p)) i=coord (scale (if halve d (ray p) then 2 else 1) (ray q)) i := by
      rw [fields,← total]; exact (eq i).symm
    exact ⟨Prod.ext (outs 0) (Prod.ext (outs 1) (outs 2)),funext fun i => ((col i).mp (h i)).2⟩
  · rintro ⟨h,rfl⟩ i
    apply (col i).mpr
    exact ⟨by rw [← fields,← h,← total]; rfl,rfl⟩

abbrev Digits (l : ℕ) := Fin l → Fin 4
abbrev States (l : ℕ) := Fin (l+1) → Field (l+2)
abbrev CarriesAt (l : ℕ) := Fin l → Wires (l+2)

def Valid {l : ℕ} (ds : Digits l) (s : States l) (t : CarriesAt l) :=
  ray (s (Fin.last l))=(1,1,1) ∧ ∀ i : Fin l, Rows (ds i) (s i.succ) (s i.castSucc) (t i)

private def suffix {l : ℕ} (ds : Digits l) (i : Fin (l+1)) := (List.ofFn ds).drop i.val

def state {l : ℕ} (ds : Digits l) : States l := fun i j =>
  let p := primitive (encode (suffix ds i))
  ⟨coord p j,by
    have short := primitive_bound (suffix ds i)
    have len : (suffix ds i).length≤l := by simp [suffix]
    have lt : 3*2^(suffix ds i).length<2^(l+2) := by
      have := Nat.pow_le_pow_right (by decide : 0<2) len
      have : 0<2^l := by positivity
      rw [pow_add]; omega
    have h : coord p j≤3*2^(suffix ds i).length := by
      fin_cases j
      · exact short.1
      · exact short.2.1
      · exact short.2.2
    exact h.trans_lt lt⟩

theorem state_ray {l : ℕ} (ds : Digits l) (i : Fin (l+1)) :
    ray (state ds i)=primitive (encode (suffix ds i)) := rfl

def wires {l : ℕ} (ds : Digits l) : CarriesAt l := fun i => wiring (ds i) (state ds i.succ)

private theorem suffix_step {l : ℕ} (ds : Digits l) (i : Fin l) :
    suffix ds i.castSucc=ds i :: suffix ds i.succ := by
  unfold suffix
  simpa using List.drop_eq_getElem_cons (l:=List.ofFn ds) (i:=i.val) (by simp)

private theorem adjacent {l : ℕ} (ds : Digits l) (i : Fin l) :
    ray (state ds i.castSucc)=step (ds i) (ray (state ds i.succ)) := by
  rw [state_ray,state_ray,suffix_step,encode,lift_primitive _ _ (encode_positive _)]

/-- No auxiliary coordinate or carry can vary while the raw word is fixed. -/
theorem valid_iff {l : ℕ} (ds : Digits l) (s : States l) (t : CarriesAt l) :
    Valid ds s t ↔ s=state ds ∧ t=wires ds := by
  have last : ray (state ds (Fin.last l))=(1,1,1) := by
    rw [state_ray,show suffix ds (Fin.last l)=[] from List.drop_eq_nil_of_le (by simp)]
    decide
  have rule (i : Fin l) := local_iff (ds i) (ray (state ds i.succ)) (ray (s i.castSucc))
    (state_ray ds i.succ ▸ primitive_positive _ (encode_positive _))
    (state_ray ds i.succ ▸ primitive_content _ (encode_positive _))
  constructor
  · rintro ⟨terminal,rows⟩
    have eq (i : Fin (l+1)) : s i=state ds i := by
      induction i using Fin.reverseInduction with
      | last => exact ray_injective _ (terminal.trans last.symm)
      | cast i ih =>
        have h := ((rows_iff ..).mp (rows i)).1
        rw [ih] at h
        exact ray_injective _ (((rule i).mp h).trans (adjacent ds i).symm)
    exact ⟨funext eq,funext fun i => ((rows_iff ..).mp (rows i)).2.trans (congrArg _ (eq i.succ))⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨last,fun i => (rows_iff ..).mpr ⟨?_,rfl⟩⟩
    apply (local_iff ..).mpr (adjacent ds i)
    · rw [state_ray]; exact primitive_positive _ (encode_positive _)
    · rw [state_ray]; exact primitive_content _ (encode_positive _)

theorem initial {l : ℕ} (ds : Digits l) : ray (state ds 0)=primitive (encode (List.ofFn ds)) := by
  simp [state_ray,suffix]

end D5.S3.Geometry.AngularReadouts.BinaryLiftTrace
