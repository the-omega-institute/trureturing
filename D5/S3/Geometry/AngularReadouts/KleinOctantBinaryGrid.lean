/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryGrid
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dense folded-grid instance and its certificate have unambiguous binary layouts. The total two-word verifier rejects malformed lengths and zero denominators and agrees with geometric admissibility. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryFrame

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryGrid
set_option autoImplicit false

open KleinOctantBinaryFrame KleinOctantUniformVerifier KleinOctantSynchronousRows KleinOctantGridReadback
open KleinOctantSynchronousWeights KleinOctantResidueAutomaton TernarySupportTransfer
variable {m b : ℕ}

abbrev File := Frame denseInputBits
abbrev Addr (m b : ℕ) := ((Fin (m+1) × Fin 107) × Fin b) × Digit
def permIndex : Addr m b ≃ Fin ((m+1)*107*b*2) :=
  (Equiv.prodCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

def cellIndex : Cell m ≃ Fin ((m+1)*107+2) :=
  (Equiv.sumCongr finProdFinEquiv finTwoEquiv.symm).trans finSumFinEquiv

def wordIndex : Fin b × Cell m ≃ Fin (witnessBits m b) :=
  (Equiv.prodCongr (Equiv.refl _) cellIndex).trans finProdFinEquiv

private def field (d : Fin b → Digit) (P : Permit m b) : Fin b ⊕ Fin ((m+1)*107*b*2) → Bool :=
  Sum.elim (fun h => finTwoEquiv (d h)) (fun k => let a := permIndex.symm k; P a.1.1.1 a.1.1.2 a.1.2 a.2)

def grid (d : Fin b → Digit) (P : Permit m b) : File :=
  ⟨m,b,field d P ∘ finSumFinEquiv.symm⟩

def den (a : File) (h : Fin a.second) : Digit :=
  finTwoEquiv.symm (a.data (finSumFinEquiv (.inl h)))
def permit (a : File) : Permit a.first a.second := fun i j h x =>
  a.data (finSumFinEquiv (.inr (permIndex (((i,j),h),x))))

theorem den_grid (d : Fin b → Digit) (P : Permit m b) : den (grid d P)=d := by
  funext h
  exact (congrArg (fun q => finTwoEquiv.symm (field d P q))
    ((@finSumFinEquiv b ((m+1)*107*b*2)).symm_apply_apply (.inl h))).trans (finTwoEquiv.symm_apply_apply _)

theorem permit_grid (d : Fin b → Digit) (P : Permit m b) : permit (grid d P)=P := by
  funext i j h x
  let a : Addr m b := (((i,j),h),x)
  exact (congrArg (field d P) ((@finSumFinEquiv b ((m+1)*107*b*2)).symm_apply_apply (.inr (permIndex a)))).trans
    (congrArg (fun u : Addr m b => P u.1.1.1 u.1.1.2 u.1.2 u.2) (permIndex.symm_apply_apply a))

def cert (w : Word m b) := List.ofFn fun k : Fin (witnessBits m b) =>
  let p := wordIndex.symm k
  finTwoEquiv (w p.1 p.2)

def word (v : Bits (witnessBits m b)) : Word m b :=
  fun h j => finTwoEquiv.symm (v (wordIndex (h,j)))

theorem word_roundtrip (w : Word m b) :
    word (fun k => let p := wordIndex.symm k; finTwoEquiv (w p.1 p.2))=w := by
  funext h j
  simp [word]

theorem cert_roundtrip (v : Bits (witnessBits m b)) : cert (word v)=List.ofFn v := by
  unfold cert
  apply congrArg List.ofFn
  funext k
  simp [word]

def positive (a : File) := (List.finRange a.second).any fun h => decide (den a h≠0)

theorem positive_iff (a : File) : positive a=true ↔ 0<readWord (den a) := by
  simp [positive,Nat.pos_iff_ne_zero,KleinOctantResidueFormula.read_zero]

def check (A : Machine) (xs ys : List Bool) : Bool :=
  match parse denseInputBits xs with
  | none => false
  | some a => positive a && match vector (witnessBits a.first a.second) ys with
    | none => false
    | some v => masked A (den a) (permit a) (word v)

def fitsFile (a : File) (w : Word a.first a.second) :=
  0<readWord (den a) ∧ admissible (den a) w ∧
    ∀ i j h, permit a i j h (w h (physical i j))=true

def language (xs : List Bool) := ∃ (a : File) (w : Word a.first a.second), xs=pack a ∧ fitsFile a w

theorem accepted : ∃ A : Machine, ∀ xs ys, check A xs ys=true ↔
    ∃ (a : File) (w : Word a.first a.second), xs=pack a ∧ ys=cert w ∧ fitsFile a w := by
  obtain ⟨A,test⟩ := correct
  refine ⟨A,fun xs ys => ?_⟩
  constructor
  · intro ok
    cases ha : parse denseInputBits xs with
    | none => simp [check,ha] at ok
    | some a =>
      cases hv : vector (witnessBits a.first a.second) ys with
      | none => simp [check,ha,hv] at ok
      | some v =>
        obtain ⟨pos,pass⟩ : positive a=true ∧ masked A (den a) (permit a) (word v)=true := by
          simpa [check,ha,hv] using ok
        obtain ⟨good,allowed⟩ := (mask_check ..).1 pass
        have hd := (positive_iff a).1 pos
        exact ⟨a,word v,canonical ha,((vector_eq _ _).1 hv).trans (cert_roundtrip v).symm,
          hd,(test _ _ hd).1 good,allowed⟩
  · rintro ⟨a,w,rfl,rfl,hd,hw,hp⟩
    let v : Bits (witnessBits a.first a.second) := fun k => let p := wordIndex.symm k; finTwoEquiv (w p.1 p.2)
    have hv : vector (witnessBits a.first a.second) (cert w)=some v := (vector_eq _ _).2 rfl
    simp only [check,parse_pack,hv,(positive_iff a).2 hd,Bool.true_and]
    rw [show word v=w from word_roundtrip w]
    exact (mask_check ..).2 ⟨(test _ _ hd).2 hw,hp⟩

theorem bounded_verifier : ∃ A : Machine, ∀ xs, language xs ↔
    ∃ ys : List Bool, ys.length≤xs.length ∧ check A xs ys=true := by
  obtain ⟨A,test⟩ := accepted
  refine ⟨A,fun xs => ?_⟩
  constructor
  · rintro ⟨a,w,rfl,h⟩
    refine ⟨cert w,?_,(test _ _).2 ⟨a,w,rfl,rfl,h⟩⟩
    rw [length_pack]
    simp only [cert,List.length_ofFn]
    have := (witness_length a.first a.second).2
    omega
  · rintro ⟨ys,_,ok⟩
    obtain ⟨a,w,h,_,good⟩ := (test _ _).1 ok
    exact ⟨a,w,h,good⟩

theorem pack_language (a : File) : language (pack a) ↔ ∃ w, fitsFile a w := by
  constructor
  · rintro ⟨a',w,eq,h⟩
    have same := congrArg (parse denseInputBits) eq
    rw [parse_pack,parse_pack] at same
    obtain rfl := Option.some.inj same
    exact ⟨w,h⟩
  · rintro ⟨w,h⟩
    exact ⟨a,w,rfl,h⟩

theorem empty_rejected : ¬ language [] := by
  rintro ⟨a,_,eq,_⟩
  have h := congrArg List.length eq
  rw [length_pack] at h
  simp only [List.length_nil] at h
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryGrid
