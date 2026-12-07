/- GID: D5/S3/Geometry/AngularReadouts/OrderedSlotProgram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OrderedSlotProgram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cutting an ordered matrix program with arbitrary single-frame rational polynomial labels gives a separated factorization of size at most its width. -/
import D5.S3.Geometry.AngularReadouts.SlotCutFactors

namespace D5.S3.Geometry.AngularReadouts.OrderedSlotProgram
open FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

abbrev Sq (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R
abbrev Poly (ι : Type) := MvPolynomial (ι × Name) ℚ

/-- A rational constant matrix can occur between any two frame reads. -/
inductive Command (ι : Type) (d : ℕ)
  | scalar (m : Sq d ℚ)
  | read (i : ι) (m : Sq d (MvPolynomial Name ℚ))

abbrev Program (ι : Type) (d : ℕ) := List (Command ι d)
variable {ι κ : Type} {d : ℕ}

def frame : Command ι d → Option ι
  | .scalar _ => none
  | .read i _ => some i

def order (p : Program ι d) := p.filterMap frame
noncomputable def layer : Command ι d → Sq d (Poly ι)
  | .scalar m => C.mapMatrix m
  | .read i m => (rename (fun s => (i,s))).toRingHom.mapMatrix m

noncomputable def run (p : Program ι d) : Sq d (Poly ι) := (p.map layer).prod

theorem append (p q : Program ι d) : run (p++q)=run p*run q := by simp [run]

def relabel (f : ι → κ) : Command ι d → Command κ d
  | .scalar m => .scalar m
  | .read i m => .read (f i) m

theorem relabel_run (f : ι → κ) (p : Program ι d) :
    run (p.map (relabel f))=(rename (Prod.map f id)).toRingHom.mapMatrix (run p) := by
  have step (x : Command ι d) : layer (relabel f x) =
      (rename (Prod.map f id)).toRingHom.mapMatrix (layer x) := by
    cases x with
    | scalar m => apply Matrix.ext; intro a b; exact (rename_C _ (m a b)).symm
    | read i m => apply Matrix.ext; intro a b; exact (rename_rename (fun s => (i,s)) (Prod.map f id) (m a b)).symm
  simp only [run,List.map_map,map_list_prod]
  congr 1
  exact List.map_congr_left (fun x _ => step x)

private theorem split (p : Program ι d) (l r : List ι) (h : order p=l++r) :
    ∃ u v : Program ι d, p=u++v ∧ order u=l ∧ order v=r := by
  induction p generalizing l with
  | nil =>
    have eq : l=[] ∧ r=[] := List.append_eq_nil_iff.mp h.symm
    exact ⟨[],[],rfl,eq.1.symm,eq.2.symm⟩
  | cons cmd p ih =>
    cases l with
    | nil => exact ⟨[],_,rfl,rfl,h⟩
    | cons i is =>
      cases cmd with
      | scalar m =>
        obtain ⟨u,v,eq,hu,hv⟩ := ih _ h
        exact ⟨.scalar m::u,v,congrArg _ eq,hu,hv⟩
      | read j m =>
        change j::order p=i::(is++r) at h
        obtain ⟨rfl,tail⟩ := List.cons.inj h
        obtain ⟨u,v,eq,hu,hv⟩ := ih _ tail
        exact ⟨.read j m::u,v,congrArg _ eq,congrArg _ hu,hv⟩

private theorem restrictFrames (f : ι → κ) (p : Program κ d)
    (h : ∀ i ∈ order p, ∃ j, f j=i) : ∃ q : Program ι d, q.map (relabel f)=p := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons cmd p ih =>
    cases cmd with
    | scalar m =>
      obtain ⟨q,eq⟩ := ih h
      exact ⟨.scalar m::q,congrArg _ eq⟩
    | read i m =>
      obtain ⟨j,rfl⟩ := h i (List.mem_cons_self ..)
      obtain ⟨q,eq⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      exact ⟨.read j m::q,congrArg _ eq⟩

theorem cut {c n : ℕ} (p : Program (Fin (c+n)) d) (src dst : Fin d)
    (ordered : order p=List.ofFn id) :
    ∃ (l : Fin d → Poly (Fin c)) (r : Fin d → Poly (Fin n)),
      run p src dst=∑ a, rename (Prod.map (Fin.castAdd n) id) (l a) *
        rename (Prod.map (Fin.natAdd c) id) (r a) := by
  rw [List.ofFn_add] at ordered
  obtain ⟨u,v,rfl,hu,hv⟩ := split p _ _ ordered
  obtain ⟨l,rfl⟩ := restrictFrames (Fin.castAdd n) u (by
    intro i hi; rw [hu] at hi; exact List.mem_ofFn.mp hi)
  obtain ⟨r,rfl⟩ := restrictFrames (Fin.natAdd c) v (by
    intro i hi; rw [hv] at hi; exact List.mem_ofFn.mp hi)
  refine ⟨(run l src),fun a => run r a dst,?_⟩
  rw [append,relabel_run,relabel_run]
  rfl

end D5.S3.Geometry.AngularReadouts.OrderedSlotProgram
