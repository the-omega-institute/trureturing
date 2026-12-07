/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotOccurrences
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotOccurrences
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Concrete first-occurrence windows give exactly one coloring of each used vertex, with optional pins fixing its prescribed residue. -/
import D5.S3.Geometry.AngularReadouts.DiagonalSlotWiring

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotOccurrences
open IntervalTape FreeSlotPrefixSum DiagonalSlotTransfer DiagonalSlotWiring
set_option autoImplicit false
variable {n : ℕ} {V R : Type*} [DecidableEq V] [CommRing R]

abbrev Used (ns : List V) := {v : V // v ∈ ns}
instance (ns : List V) : Fintype (Used ns) := Fintype.ofFinset ns.toFinset (fun _ => List.mem_toFinset)

def equalityWindows (ns : List V) : List Window := ns.mapIdx (fun i v => ⟨ns.idxOf v,i,0⟩)
def pin (ns : List V) (v : V) (c : Fin 3) : List Window :=
  if v ∈ ns then [⟨0,ns.idxOf v,c⟩] else []

def name (ns : List V) (size : ns.length=n+1) (i : Fin (n+1)) : Used ns :=
  ⟨ns.get (i.cast size.symm),List.get_mem ..⟩
private def anchor (ns : List V) (size : ns.length=n+1) (v : Used ns) : Fin (n+1) :=
  ⟨ns.idxOf v.val,by rw [← size]; exact List.idxOf_lt_length_of_mem v.property⟩

private theorem rep (ns : List V) (size : ns.length=n+1) (v : Used ns) :
    name ns size (anchor ns size v)=v := Subtype.ext (List.idxOf_get ..)

private theorem earlier (ns : List V) (i : Fin ns.length) : ns.idxOf (ns.get i) ≤ i.val := by
  by_contra! h
  have bad := List.not_of_lt_findIdx (p:=fun v => v == ns.get i) h
  simp at bad

private theorem same (ns : List V) (size : ns.length=n+1) :
    equalityWindows ns=ties (name ns size) (anchor ns size) := by
  apply List.ext_getElem
  · simp [equalityWindows,ties,size]
  · intro i hi hj
    have bound : i<ns.length := by simpa [equalityWindows] using hi
    have h : ns.idxOf ns[i] ≤ i := earlier ns ⟨i,bound⟩
    simp only [equalityWindows,List.getElem_mapIdx,ties,List.getElem_ofFn]
    change (⟨ns.idxOf ns[i],i,0⟩ : Window)=⟨min i (ns.idxOf ns[i]),max i (ns.idxOf ns[i]),0⟩
    rw [Nat.min_eq_right h,Nat.max_eq_left h]

def valAt (ns : List V) (c : Used ns → Color) (v : V) : Color :=
  if h : v ∈ ns then c ⟨v,h⟩ else 0

private theorem pins (ns : List V) (size : ns.length=n+1) (c : Used ns → Color)
    (start : (c ∘ name ns size) 0=1) (v : V) (t : Fin 3) :
    (∀ w ∈ pin ns v t, endpoint (c ∘ name ns size) w) ↔
      (v ∈ ns → valAt ns c v=IntervalRayColoring.obs t) := by
  by_cases hv : v ∈ ns
  · let a := anchor ns size ⟨v,hv⟩
    have ha : cut n (ns.idxOf v)=a := by
      apply Fin.ext
      exact Nat.min_eq_left (by have h := List.idxOf_lt_length_of_mem hv; omega)
    have read : (c ∘ name ns size) a=valAt ns c v := by simp [a,Function.comp_apply,rep,valAt,hv]
    simp only [pin,hv,ite_true,List.forall_mem_singleton,endpoint,Nat.max_zero,ha]
    have zero : cut n 0=0 := Fin.ext (by simp [cut])
    rw [zero,start,read]
    simp
  · simp [pin,hv]

theorem contract (ns : List V) (size : ns.length=n+1) (t d : V) (f : Path n → R) :
    (∑ p : Path n, if allowed p (equalityWindows ns ++ pin ns t 1 ++ pin ns d 2) then f p else 0) =
    ∑ c : Used ns → Color,
      if c (name ns size 0)=1 ∧ (t ∈ ns → valAt ns c t=4) ∧ (d ∈ ns → valAt ns c d=7)
      then f (c ∘ name ns size) else 0 := by
  classical
  rw [same ns size,List.append_assoc,contract_weight _ _ (rep ns size)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases start : (c ∘ name ns size) 0=1
  · have test (t : Fin 3) : IntervalRayColoring.obs t=if t=0 then 1 else if t=1 then 4 else 7 := rfl
    have eq : c (name ns size 0)=1 := start
    simp only [allowed,List.forall_mem_append,pins ns size c start,start,eq,true_and]
    simp [test]
  · simp [allowed,Function.comp_apply] at start ⊢
    simp [start]

end D5.S3.Geometry.AngularReadouts.DiagonalSlotOccurrences
