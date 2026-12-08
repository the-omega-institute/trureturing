/- GID: D5/S3/Geometry/AngularReadouts/SparseSlotOrientations
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseSlotOrientations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One sign bit per off-diagonal prescribed slot suffices to certify binary-depth window feasibility by endpoint elimination, independently of the number of free frames. -/
import D5.S3.Geometry.AngularReadouts.PartialSlotFeasibility
import D5.S3.Geometry.AngularReadouts.EndpointElimination
import Mathlib.Data.List.AList

namespace D5.S3.Geometry.AngularReadouts.SparseSlotOrientations
open EndpointElimination FreeSlotPolynomial PartialSlotFeasibility
open IntervalTape IntervalRayColoring FreeSlotPrefixSum
set_option autoImplicit false

abbrev Pin (n : ℕ) := (_ : Fin n) × Name
abbrev Pins (n : ℕ) := AList (fun _ : Fin n => Name)
variable {n : ℕ}

private def edge (x : Pin n) (d : Fin 9) : Equation := ⟨x.1.val,x.1.val+1,d⟩
private def inc (p : Labels) (x : Pin n) := p (x.1.val+1)-p x.1.val

def width (xs : List (Pin n)) := xs.countP (fun x => decide (delta x.2≠0))

/-- Bits are consumed only for the two distinct residues of a non-diagonal slot. -/
def oriented : List (Pin n) → List Bool → Option (List Equation)
  | [],[] => some []
  | [],_::_ => none
  | x::xs,bs =>
    let d := delta x.2
    if d=0 then (oriented xs bs).map (edge x 0 :: ·)
    else match bs with
      | [] => none
      | b::tail => (oriented xs tail).map (edge x (if b then -d else d) :: ·)

theorem bit_length (xs : List (Pin n)) (bs : List Bool) (es : List Equation)
    (h : oriented xs bs=some es) : bs.length=width xs := by
  induction xs generalizing bs es with
  | nil => cases bs <;> simp_all [oriented,width]
  | cons x xs ih =>
    by_cases z : delta x.2=0
    · simp [oriented,z] at h
      obtain ⟨rest,hr,_⟩ := h
      simpa [width,z,List.countP_cons] using ih bs rest hr
    · cases bs with
      | nil => simp [oriented,z] at h
      | cons b bs =>
        simp [oriented,z] at h
        obtain ⟨rest,hr,_⟩ := h
        simpa [width,z,List.countP_cons] using ih bs rest hr

private theorem signs (xs : List (Pin n)) (p : Labels) :
    (∃ bs es, oriented xs bs=some es ∧ models p es) ↔
      ∀ x ∈ xs, step (some x.2) (inc p x) := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => ⟨[],[],rfl,by simp [models]⟩⟩
  | cons x xs ih =>
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨bs,es,h,ok⟩
      by_cases z : delta x.2=0
      · simp [oriented,z] at h
        obtain ⟨rs,hr,rfl⟩ := h
        exact ⟨Or.inl ((show inc p x=0 from ok (edge x 0) List.mem_cons_self).trans z.symm),ih.mp ⟨_,_,hr,fun e he => ok e (by simp [he])⟩⟩
      · cases bs with
        | nil => simp [oriented,z] at h
        | cons b bs =>
          simp [oriented,z] at h
          obtain ⟨rs,hr,rfl⟩ := h
          refine ⟨?_,ih.mp ⟨_,_,hr,fun e he => ok e (by simp [he])⟩⟩
          have first := ok _ List.mem_cons_self
          cases b
          · exact Or.inl first
          · exact Or.inr first
    · rintro ⟨hx,tail⟩
      obtain ⟨bs,rs,hr,rest⟩ := ih.mpr tail
      have consOk (d) (h : inc p x=d) : models p (edge x d::rs) := by
        simpa [models,holds,edge,inc,h] using And.intro h rest
      by_cases z : delta x.2=0
      · refine ⟨bs,_,by simp [oriented,z,hr],consOk 0 ?_⟩
        simpa [step,z] using hx
      · rcases hx with pos|neg
        · exact ⟨false::bs,_,by simp [oriented,z,hr],consOk _ pos⟩
        · exact ⟨true::bs,_,by simp [oriented,z,hr],consOk _ neg⟩

def windowEquations (n : ℕ) (ws : List Window) := equations (ws.map (clip n))

private theorem window_model (p : Labels) (ws : List Window) :
    models p (windowEquations n ws) ↔ ∀ w ∈ ws,
      p (cut n (max w.last w.first)).val-p (cut n w.first).val=obs w.color-1 := by
  simp [models,windowEquations,equations,clip,holds]

theorem sparse_paths (ps : Pins n) (ws : List Window) :
    feasible ps.lookup ws ↔ ∃ p : Labels, models p (windowEquations n ws) ∧
      ∀ x ∈ ps.entries, step (some x.2) (inc p x) := by
  rw [paths]
  constructor
  · rintro ⟨p,_,windows,pins⟩
    let f : Labels := fun j => p (cut n j)
    refine ⟨f,(window_model ..).mpr ?_,?_⟩
    · intro w hw
      have h := windows w hw
      unfold endpoint at h
      simp only [f,cut,Nat.min_assoc,Nat.min_self] at h ⊢
      linear_combination (norm := abel) h
    · rintro ⟨i,s⟩ mem
      have key : ps.lookup i=some s := AList.mem_lookup_iff.mpr mem
      have h := pins i
      rw [key] at h
      have a : cut n i.val=i.castSucc := Fin.ext (min_eq_left i.isLt.le)
      have b : cut n (i.val+1)=i.succ := Fin.ext (min_eq_left i.isLt)
      simpa [inc,f,a,b] using h
  · rintro ⟨p,windows,pinned⟩
    let f : Path n := fun j => 1+p j.val-p 0
    refine ⟨f,by simp [f],?_,?_⟩
    · intro w hw
      have eq := (window_model ..).mp windows w hw
      unfold endpoint
      dsimp only [f]
      rw [show obs w.color=1+(p (cut n (max w.last w.first)).val-p (cut n w.first).val) by rw [eq]; abel]
      abel
    · intro i
      cases h : ps.lookup i with
      | none => trivial
      | some s =>
        have loc := pinned ⟨i,s⟩ (AList.mem_lookup_iff.mp h)
        have sub : f i.succ-f i.castSucc=p (i.val+1)-p i.val := by
          change (1+p (i.val+1)-p 0)-(1+p i.val-p 0)=_; abel
        rwa [sub]

def solveBits (ps : Pins n) (ws : List Window) (bs : List Bool) :=
  (oriented ps.entries bs).bind fun es => solve (es++windowEquations n ws)

def checkBits (ps : Pins n) (ws : List Window) (bs : List Bool) := (solveBits ps ws bs).isSome

theorem solved_bits (ps : Pins n) (ws : List Window) (bs : List Bool) (h : checkBits ps ws bs=true) :
    ∃ p, solveBits ps ws bs=some p ∧ models p (windowEquations n ws) ∧
      ∀ x ∈ ps.entries, step (some x.2) (p (x.1.val+1)-p x.1.val) := by
  cases hr : oriented ps.entries bs with
    | none => simp [checkBits,solveBits,hr] at h
    | some es =>
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (by simpa [checkBits,solveBits,hr] using h :
        (solve (es++windowEquations n ws)).isSome=true)
      have ok := (specification _).1 _ hp
      obtain ⟨he,hw⟩ : models p es ∧ models p (windowEquations n ws) := by simpa only [models,List.forall_mem_append] using ok
      exact ⟨p,by simp [solveBits,hr,hp],hw,(signs ..).mp ⟨bs,es,hr,he⟩⟩

theorem certificate (ps : Pins n) (ws : List Window) :
    feasible ps.lookup ws ↔ ∃ bs, bs.length=width ps.entries ∧ checkBits ps ws bs=true := by
  rw [sparse_paths]
  constructor
  · rintro ⟨p,windows,pins⟩
    obtain ⟨bs,es,hr,edges⟩ := (signs ..).mpr pins
    have ok := (specification (es++windowEquations n ws)).2
      ⟨p,by simpa only [models,List.forall_mem_append] using And.intro edges windows⟩
    exact ⟨bs,bit_length _ _ _ hr,by simpa [checkBits,solveBits,hr] using ok⟩
  · rintro ⟨bs,_,h⟩
    exact (solved_bits ps ws bs h).imp fun p hp => ⟨hp.2.1,hp.2.2⟩

private def search (check : List Bool → Bool) : ℕ → List Bool → Bool
  | 0,bs => check bs
  | k+1,bs => search check k (false::bs) || search check k (true::bs)

private theorem search_iff (check : List Bool → Bool) (k : ℕ) (bs : List Bool) :
    search check k bs=true ↔ ∃ pre : List Bool, pre.length=k ∧ check (pre++bs)=true := by
  induction k generalizing bs with
  | zero => simp [search]
  | succ k ih =>
    rw [search,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨pre,len,h⟩|⟨pre,len,h⟩)
      · exact ⟨pre++[false],by simp [len],by simpa using h⟩
      · exact ⟨pre++[true],by simp [len],by simpa using h⟩
    · rintro ⟨pre,len,h⟩
      induction pre using List.reverseRecOn with
      | nil => simp at len
      | append_singleton pre b _ =>
        simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at len
        cases b
        · exact Or.inl ⟨pre,len,by simpa using h⟩
        · exact Or.inr ⟨pre,len,by simpa using h⟩

def decideMask (ps : Pins n) (ws : List Window) := search (checkBits ps ws) (width ps.entries) []

theorem decide_exact (ps : Pins n) (ws : List Window) :
    decideMask ps ws=true ↔ feasible ps.lookup ws := by
  simpa only [decideMask,search_iff,List.append_nil] using
    (certificate ps ws).symm

end D5.S3.Geometry.AngularReadouts.SparseSlotOrientations
