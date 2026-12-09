/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedPortBlock
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedPortBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In the original projected weights each active group block is a forward unit chain with a forbidden diagonal at its first exit. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleProjection
import D5.S3.Geometry.AngularReadouts.ExactOnePortChainMinor

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedPortBlock
open ExactOneOrientedTripleCover ExactOneOrientedTripleProjection ExactOnePortChainMinor
set_option autoImplicit false
variable {q : ℕ} {R : Type*} [CommSemiring R]

abbrev ports (s : Slot (q*q)) := ring (triples q) (group (triples q) s)
private abbrev ins (s : Slot (q*q)) := entrances (triples q) (group (triples q) s)
private abbrev outs (s : Slot (q*q)) := exits (triples q) (group (triples q) s)

private theorem has_exit (s : Slot (q*q)) : 0 < (outs s).length :=
  List.length_pos_of_mem ((mem_exits _ _ (parent s)).mpr ⟨rfl,rfl⟩)

private theorem has_entrance (s : Slot (q*q)) : 0 < (ins s).length := by
  let a : Anchor (q*q) := (s,s.2.succAbove 0)
  exact List.length_pos_of_mem ((mem_entrances _ _ a).mpr ⟨rfl,Fin.succAbove_ne s.2 0⟩)

def pivot (s : Slot (q*q)) : Fin (ports s).length := ⟨(ins s).length,by
  change _ < (ins s++outs s).length
  rw [List.length_append]
  have := has_exit s
  omega⟩

def port (s : Slot (q*q)) (i : Fin (ports s).length) := (ports s).get i

private theorem port_inj (s : Slot (q*q)) : Function.Injective (port s) :=
  (List.nodup_iff_injective_get.mp (ring_nodup ..))

private theorem belongs (s : Slot (q*q)) (i) : group (triples q) (port s i).1=group (triples q) s :=
  (mem_ring ..).mp (List.get_mem ..)

theorem exit_iff (s : Slot (q*q)) (i) : (port s i).2=(port s i).1.2 ↔ pivot s ≤ i := by
  have idx := i.isLt
  change i.val < (ins s++outs s).length at idx
  rw [List.length_append] at idx
  by_cases pre : i.val < (ins s).length
  · have h : port s i=(ins s)[i.val] := List.getElem_append_left pre
    have ne := ((mem_entrances ..).mp (List.getElem_mem (l:=ins s) (n:=i.val) pre)).2
    rw [h]
    exact iff_of_false ne (not_le.mpr pre)
  · have ix : i.val-(ins s).length < (outs s).length := by omega
    have h : port s i=(outs s)[i.val-(ins s).length] := List.getElem_append_right (Nat.le_of_not_gt pre)
    have eq := ((mem_exits ..).mp (List.getElem_mem (l:=outs s) (n:=i.val-(ins s).length) ix)).2
    rw [h]
    exact iff_of_true eq (Nat.le_of_not_gt pre)

private def code : Option (Fin 3 × Fin q) → Fin 4 := Option.elim' 0 (fun e => e.1.succ)

private theorem code_group (s : Slot (q*q)) : code (group (triples q) s)=s.2 := by
  rcases s with ⟨h,z⟩
  exact Fin.cases rfl (fun _ => rfl) z

private theorem active_at (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2) (i) :
    active (port s i)=true := by
  have eq := congrArg code (belongs s i)
  rw [code_group,code_group] at eq
  exact decide_eq_true (eq ▸ enable)

private theorem first_at (s : Slot (q*q)) (i) : firstExit (port s i)=true ↔ i=pivot s := by
  have hs := has_exit s
  generalize eo : outs s=L at hs
  cases L with
  | nil => simp at hs
  | cons b tail =>
    have out : b∈outs s := eo ▸ List.mem_cons_self
    have bExit := ((mem_exits ..).mp out).2
    have prefixOK (a) (h : a∈ins s) : !(a.1.2==a.2)=true := by
      have ne := ((mem_entrances ..).mp h).2
      simpa using Ne.symm ne
    have find : (ports s).find? (fun a => a.1.2==a.2)=some b :=
      List.find?_eq_some_iff_append.mpr ⟨by simp [bExit],ins s,tail,by change ins s++outs s=_; rw [eo],prefixOK⟩
    have p : port s (pivot s)=b := by
      have bound : (ins s).length<(ins s++outs s).length := by rw [List.length_append,eo]; simp
      change (ins s ++ outs s)[(ins s).length]'bound=b
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp [eo]
    unfold firstExit
    rw [belongs]
    change ((ports s).find? _ == some (port s i))=true ↔ _
    rw [find,beq_iff_eq,Option.some.injEq,← p,(port_inj s).eq_iff]
    exact eq_comm

private theorem next_index (s : Slot (q*q)) (i) : next (triples q) (port s i) =
    port s ⟨(i.val+1)%(ports s).length,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  unfold next
  rw [belongs]
  exact List.formPerm_apply_getElem _ (ring_nodup ..) i.val i.isLt

/-- The actual rectangular array of weights on an active group has exactly this square block. -/
theorem block (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2) (i j) :
    weights X (number (.inr (port s i))) (number (.inr (port s j)))=chain (pivot s) i j := by
  simp only [weights,Equiv.symm_apply_apply,entry]
  by_cases same : i=j
  · subst j
    simp [chain,active_at s enable,first_at]
  · have different := (port_inj s).ne same
    simp only [different,ite_false,active_at s enable,true_and,next_index,
      (port_inj s).eq_iff,chain,same,false_and,false_or]
    congr 1
    apply propext
    have ex (z) : (port s z).1.2=(port s z).2 ↔ pivot s ≤ z := eq_comm.trans (exit_iff s z)
    simp only [ne_eq,ex]
    by_cases forward : i.val+1 < (ports s).length
    · rw [Fin.ext_iff]
      simp only [Nat.mod_eq_of_lt forward]
      constructor
      · rintro ⟨eq,_⟩; exact eq.symm
      · intro eq
        exact ⟨eq.symm,by change ¬((pivot s).val ≤ i.val) ∨ (pivot s).val ≤ j.val; omega⟩
    · have last : i.val+1=(ports s).length := by omega
      rw [Fin.ext_iff]
      simp only [last,Nat.mod_self]
      have inside := (pivot s).isLt
      have positive : 0 < (pivot s).val := has_entrance s
      change _ ∧ (¬((pivot s).val ≤ i.val) ∨ (pivot s).val ≤ j.val) ↔ _
      omega

def square (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) :
    Matrix (Fin (ports s).length) (Fin (ports s).length) R :=
  fun i j => weights X (number (.inr (port s i))) (number (.inr (port s j)))

theorem square_eq (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2) :
    square X s=chain (pivot s) := by ext i j; exact block X s enable i j

/-- Skip a port in the existing group numbering, including when its length is not syntactically a successor. -/
def skipPort {n : ℕ} (b : Fin n) : Fin (n-1) → Fin n := match n with
  | 0 => Fin.elim0 b
  | _+1 => b.succAbove

private theorem single {n : ℕ} (p a b : Fin n) :
    ((chain (R:=R) p).submatrix (skipPort b) (skipPort a)).permanent = if a≤p ∧ p≤b then 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n => exact one_hole p a b

theorem one_pair (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2)
    (a b : Fin (ports s).length) :
    ((square X s).submatrix (skipPort b) (skipPort a)).permanent =
      if a≤pivot s ∧ pivot s≤b then 1 else 0 := by
  rw [square_eq X s enable,single]

theorem unused (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2) :
    (square X s).permanent=0 := by rw [square_eq X s enable,no_holes]

theorem multiple_pairs {k : ℕ} (X : Matrix (Fin q) (Fin q) R) (s : Slot (q*q)) (enable : s.2=1 ∨ s.2=2)
    (r c : Fin k → Fin (ports s).length) (hr : StrictMono r) (hc : StrictMono c)
    (rows : ∀ x < pivot s, ∃ i, r i=x) (cols : ∀ x ≥ pivot s, ∃ i, c i=x)
    (holes : k+1 < (ports s).length) : ((square X s).submatrix r c).permanent=0 := by
  rw [square_eq X s enable,multiple_holes _ _ _ hr hc rows cols holes]

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedPortBlock
