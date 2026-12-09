/- GID: D5/S3/Geometry/AngularReadouts/SlabRookFrameProduct
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookFrameProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Specializing the original independent frame variables on each accepted decoded tape produces its row-selection monomial over any rational algebra. -/
import D5.S3.Geometry.AngularReadouts.SlabRookFrameLabels

namespace D5.S3.Geometry.AngularReadouts.SlabRookFrameProduct
open SlabRookTapeEquiv SlabRookWindowWiring SlabRookFrameLabels SlabRookPathReadback
open SlabRookIncidences SlabRookTransitions SlabIncidenceTile IntervalSlotReader FreeSlotPolynomial
open MvPolynomial
set_option autoImplicit false

def site {k : ℕ} (vs : List Symbol) (p : Site k) := atSite vs k p.1.1 p.1.2 p.2.1 p.2.2
def letter (v : Symbol) (a : Fin 3) : Gate := ![left v.1,middle v,right v.2] a

theorem roles_iff (vs : List Symbol) (k : ℕ) :
    roles vs k ↔ ∀ p : Site k, (site vs p).1=bitAt p.2.2 (site vs p).2 := by
  constructor
  · rintro h ⟨⟨i,j⟩,s,a⟩
    fin_cases s
    · exact (h i j a).1
    · exact (h j i a).2
  · exact fun h i j a => ⟨h ((i,j),0,a),h ((j,i),1,a)⟩

theorem ends_iff (vs : List Symbol) (k : ℕ) :
    ends vs k ↔ ∀ p : Site k, leftOK p (site vs p).1 := by
  cases k with
  | zero => exact ⟨fun _ p => Fin.elim0 p.1.1,fun _ => trivial⟩
  | succ n =>
    constructor
    · rintro h ⟨⟨i,j⟩,s,a⟩
      fin_cases s
      · constructor
        · rintro rfl hj
          obtain rfl : j=0 := Fin.ext hj
          exact (h i).1
        · rintro rfl hj
          obtain rfl : j=Fin.last n := Fin.ext (by change j.val+1=n+1 at hj; exact Nat.succ.inj hj)
          exact (h i).2.1
      · constructor
        · rintro rfl hi
          obtain rfl : i=0 := Fin.ext hi
          exact (h j).2.2.1
        · rintro rfl hi
          obtain rfl : i=Fin.last n := Fin.ext (by change i.val+1=n+1 at hi; exact Nat.succ.inj hi)
          exact (h j).2.2.2
    · intro h i
      exact ⟨(h ((i,0),0,0)).1 rfl rfl,(h ((i,Fin.last n),0,2)).2 rfl rfl,
        (h ((0,i),1,0)).1 rfl rfl,(h ((Fin.last n,i),1,2)).2 rfl rfl⟩

private theorem nth_word (vs : List Symbol) (t : Fin vs.length) (a : Fin 3) :
    (tape vs)[3*t.val+a.val]?=some (letter vs[t.val] a) := by
  induction vs with
  | nil => exact Fin.elim0 t
  | cons v vs ih =>
    induction t using Fin.cases with
    | zero => fin_cases a <;> rfl
    | succ t =>
      change (word v++tape vs)[3*(t.val+1)+a.val]?=some (letter vs[t.val] a)
      rw [List.getElem?_append_right (by change 3≤_; omega)]
      convert ih t using 1; congr 1; change _-3=_; omega

private theorem nth_tail (vs : List Symbol) (a : Fin 3) :
    (tape vs)[3*vs.length+a.val]?=some (tailGate a) := by
  induction vs with
  | nil => fin_cases a <;> rfl
  | cons v vs ih =>
    change (word v++tape vs)[3*(vs.length+1)+a.val]?=_
    rw [List.getElem?_append_right (by change 3≤_; omega)]
    convert ih using 1; congr 1; change _-3=_; omega

def gates {k : ℕ} (vs : List Symbol) (i : Fin (frames k)) := ((tape vs)[i.val]?).getD 0

theorem gates_list {k : ℕ} (vs : List Symbol) (len : vs.length=6*(k*k)) :
    List.ofFn (gates (k:=k) vs)=tape vs := by
  have lens : (tape vs).length=frames k := by rw [tape_length,len,frames]; ring
  apply List.ext_getElem (List.length_ofFn.trans lens.symm)
  intro i _ hi
  simp [gates,List.getElem?_eq_getElem hi]

theorem gates_pos {k : ℕ} (vs : List Symbol) (len : vs.length=6*(k*k)) (p : Site k) (a : Fin 3) :
    gates vs (pos p a)=letter (site vs p) a := by
  let t := (offset k p).val
  have ht : t < vs.length := by rw [len]; exact (offset k p).isLt
  have addr : (pos p a).val=3*t+a.val := by change a.val+3*t=_; omega
  have siteEq : site vs p=vs[t] := by
    unfold site atSite
    rw [←offset_index p,List.getElem?_eq_getElem ht]
    rfl
  unfold gates
  rw [addr,siteEq,nth_word vs ⟨t,ht⟩ a]
  rfl

theorem gates_tail {k : ℕ} (vs : List Symbol) (len : vs.length=6*(k*k)) (a : Fin 3) :
    gates vs (tailPos k a)=tailGate a := by
  have addr : (tailPos k a).val=3*vs.length+a.val := by rw [tail_val,len]; ring
  simp [gates,addr,nth_tail]

def value {k : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin k) (Fin k) R) : Label k → R
  | .zero => 0 | .one => 1 | .entry i j => A i j

theorem supported_iff {k : ℕ} (vs : List Symbol) (len : vs.length=6*(k*k)) :
    (∀ i, nativeLabel i (gates (k:=k) vs i)≠.zero) ↔ roles vs k ∧ ends vs k := by
  rw [roles_iff,ends_iff]
  constructor
  · intro h
    have first (p : Site k) := h (pos p 0)
    have mid (p : Site k) := h (pos p 1)
    simp only [gates_pos vs len] at first mid
    constructor
    · intro p
      specialize mid p
      change nativeLabel _ (middle (site vs p))≠.zero at mid
      rw [middle_label] at mid
      split at mid <;> simp_all
    · intro p
      specialize first p
      change nativeLabel _ (left (site vs p).1)≠.zero at first
      rw [left_label] at first
      split at first <;> simp_all
  · rintro ⟨bits,endpoints⟩ i
    obtain ⟨u,rfl⟩ := (layout k).surjective i
    rcases u with ⟨p,a⟩|a
    · change nativeLabel (pos p a) (gates vs (pos p a))≠_
      rw [gates_pos vs len]
      fin_cases a
      · simp [letter,left_label,endpoints]
      · change nativeLabel (pos p 1) (middle (site vs p))≠.zero
        rw [middle_label,ite_eq_left (bits p)]
        split <;> simp
      · simp [letter,right_label]
    · change nativeLabel (tailPos k a) (gates vs (tailPos k a))≠_
      rw [gates_tail vs len,tail_label,ite_eq_left rfl]
      simp

theorem frame_product {k : ℕ} {R : Type*} [CommMonoidWithZero R]
    (A : Matrix (Fin k) (Fin k) R) (vs : List Symbol) (h : Accepted k vs) :
    (∏ i, substitution A (i,name (slot (gates vs i))))=
      ∏ j, ∏ i, if (row vs i j 1).1 then A i j else 1 := by
  let f (i : Fin (frames k)) := value A (nativeLabel i (gates vs i))
  change (∏ i, f i)=_
  have tail (a : Fin 3) : f (tailPos k a)=1 := by
    unfold f
    rw [gates_tail _ h.1,tail_label,ite_eq_left rfl]
    rfl
  have words (p : Site k) : (∏ a : Fin 3, f (pos p a))=
      if p.2.1=0 ∧ p.2.2=1 ∧ (site vs p).1=true then A p.1.1 p.1.2 else 1 := by
    rw [Fin.prod_univ_three]
    simp only [f,gates_pos _ h.1]
    change value A (nativeLabel _ (left _))*value A (nativeLabel _ (middle _))*
      value A (nativeLabel _ (right _))=_
    rw [left_label,ite_eq_left ((ends_iff ..).mp h.2.2.2 p),middle_label,
      ite_eq_left ((roles_iff ..).mp h.2.2.1 p),right_label]
    split <;> simp [value]
  rw [←(layout k).prod_comp f,Fintype.prod_sum_type]
  change (∏ pa : Site k × Fin 3, f (pos pa.1 pa.2))*(∏ a, f (tailPos k a))=_
  simp only [tail,Finset.prod_const_one,mul_one]
  rw [Fintype.prod_prod_type]
  simp_rw [words]
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type_right]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type,Fin.prod_univ_two]
  simp [Fin.prod_univ_three,site,row]

theorem term_weight {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (vs : List Symbol) (h : Accepted k vs) :
    aeval (substitution A) (AxisFramePolynomial.term (frames k) (tape vs))=
      ∏ j, ∏ i, if (row vs i j 1).1 then A i j else 1 := by
  rw [←gates_list vs h.1,AxisFramePolynomial.term_on,map_prod]
  simpa only [aeval_X] using frame_product A vs h

end D5.S3.Geometry.AngularReadouts.SlabRookFrameProduct
