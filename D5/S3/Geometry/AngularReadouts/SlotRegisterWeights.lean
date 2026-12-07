/- GID: D5/S3/Geometry/AngularReadouts/SlotRegisterWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotRegisterWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each sparse register or terminal weight occupies a different frame, so the unrestricted slot filter places a single variable or a unit at each payload position. -/
import D5.S3.Geometry.AngularReadouts.SlotWeightFilter

namespace D5.S3.Geometry.AngularReadouts.SlotRegisterWeights
open IntervalDifferenceCompiler IntervalWeightedSum IntervalTerminalWeight IntervalRecordCount SlotWeightFilter
set_option autoImplicit false
variable {R : Type*} [CommSemiring R] {n : ℕ}

def place (es : List (Ban n)) : Option (Fin n) → Fin (length es+1)
  | none => Fin.last (length es)
  | some i => ⟨slot i,by have := i.isLt; simp only [slot,length]; omega⟩

theorem place_injective (es : List (Ban n)) : Function.Injective (place es) := by
  have lt (i : Fin n) : slot i<length es := by have := i.isLt; simp only [slot,length]; omega
  intro x y h
  have eq := congrArg Fin.val h
  cases x <;> cases y
  · rfl
  · exact False.elim ((lt _).ne' eq)
  · exact False.elim ((lt _).ne eq)
  · simp only [place,slot] at eq
    congr 1
    apply Fin.ext
    omega

noncomputable def frameAt (es : List (Ban n)) (v : Option (Fin n) → R) (j : Fin (length es+1)) : R := by
  classical
  exact if h : ∃ i, place es i=j then v h.choose else 1

theorem at_place (es : List (Ban n)) (v : Option (Fin n) → R) (i : Option (Fin n)) :
    frameAt es v (place es i)=v i := by
  classical
  unfold frameAt
  split
  · rename_i h
    rw [(place_injective es) h.choose_spec]
  · rename_i h
    exact False.elim (h ⟨i,rfl⟩)

private theorem bit_product {m : ℕ} (w : Fin m → R) (a : Fin m → Bool) :
    bitTerm (List.ofFn w) (List.ofFn a) = ∏ i, if a i then w i else 1 := by
  induction m with
  | zero => simp [bitTerm]
  | succ m ih =>
    rw [List.ofFn_succ (f:=w),List.ofFn_succ (f:=a),Fin.prod_univ_succ,bitTerm,ih]

theorem read_weights (es : List (Ban n)) (v : Option (Fin n) → R) (bs : List Bool) (hl : bs.length=length es+1) :
    bitTerm (List.ofFn (frameAt es v)) bs =
      monomial (fun i => v (some i)) (decode bs) *
      (if bs[length es]?.getD false then v none else 1) := by
  classical
  obtain ⟨a,rfl⟩ := represent hl
  rw [bit_product]
  let f (j : Fin (length es+1)) := if a j then frameAt es v j else 1
  have eq : (∏ j, f j) = ∏ i : Option (Fin n), f (place es i) := by
    calc
      _ = ∏ j ∈ Finset.univ.image (place es), f j := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro j _ hj
        have absent : ¬ ∃ i, place es i=j := by simpa using hj
        simp [f,frameAt,absent]
      _ = _ := Finset.prod_image (place_injective es).injOn
  have value (i : Option (Fin n)) : f (place es i) = if a (place es i) then v i else 1 := by
    simp only [f,at_place]
  change (∏ j, f j) = _
  rw [eq,Fintype.prod_option]
  simp only [value]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hi : slot i < length es+1 := (place es (some i)).isLt
    simp only [decode,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some,place]
    rfl
  · simp only [place,List.getElem?_ofFn,dite_eq_left (Nat.lt_succ_self _),Option.getD_some]
    rfl

end D5.S3.Geometry.AngularReadouts.SlotRegisterWeights
