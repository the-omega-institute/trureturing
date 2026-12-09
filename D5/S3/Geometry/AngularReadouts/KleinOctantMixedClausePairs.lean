/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMixedClausePairs
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMixedClausePairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every dense CNF matrix, including zero variables, empty clauses and zero clauses, has a parsimonious signed-monotone presentation by complementary variable pairs and one forced bit. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantDenseClauseVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMixedClausePairs
set_option autoImplicit false

open KleinOctantClauseBits KleinOctantClauseReduction KleinOctantClauseWeights TernarySupportTransfer
variable {c n : ℕ}
abbrev Matrix (c n : ℕ) := Fin c → Fin n → Bool → Bool
def models (f : Matrix c n) (x : Fin n → Bool) := ∀ r, ∃ j, f r j (x j)=true
abbrev V (n : ℕ) := (Fin n × Bool) ⊕ Fin 1
abbrev Rows (c n : ℕ) := (Fin c ⊕ (Fin n × Bool)) ⊕ Fin 1

def pairs (n : ℕ) : Fin n × Bool ≃ Fin (n*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
def vars (n : ℕ) : V n ≃ Fin (n*2+1) := (Equiv.sumCongr (pairs n) (Equiv.refl _)).trans finSumFinEquiv
def rows (c n : ℕ) : Rows c n ≃ Fin (c+n*2+1) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (pairs n)).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

def selected (f : Matrix c n) : Rows c n → V n → Bool
  | .inl (.inl r), .inl (j,t) => f r j t
  | .inl (.inr (i,_)), .inl (j,_) => decide (i=j)
  | .inr _, .inr _ => true
  | _,_ => false

def sign : Rows c n → Bool
  | .inl (.inr (_,p)) => p
  | _ => true

def clauseSet (f : Matrix c n) : Clauses (c+n*2) (n*2+1) :=
  fun r j => selected f ((rows c n).symm r) ((vars n).symm j)
def signs (c n : ℕ) (r : Fin (c+n*2+1)) := sign ((rows c n).symm r)
def hits (f : Matrix c n) (z : V n → Bool) := ∀ r, ∃ j, selected f r j=true ∧ z j=sign r

def extension (x : Fin n → Bool) : V n → Bool
  | .inl (j,t) => decide (x j=t)
  | .inr _ => true
def read (z : V n → Bool) (j : Fin n) := z (.inl (j,true))

private theorem extend_hits (f : Matrix c n) (x : Fin n → Bool) (h : models f x) : hits f (extension x) := by
  rintro ((r|⟨j,p⟩)|u)
  · obtain ⟨i,ok⟩ := h r
    exact ⟨.inl (i,x i),ok,by simp [extension,sign]⟩
  · exact ⟨.inl (j,if p then x j else !(x j)),by simp [selected],by cases p <;> cases e : x j <;> simp [extension,sign,e]⟩
  · exact ⟨.inr u,rfl,rfl⟩

private theorem pair_hit (z : V n → Bool) {f : Matrix c n} (h : hits f z) (i : Fin n) (p : Bool) :
    ∃ t, z (.inl (i,t))=p := by
  obtain ⟨v,ok,hv⟩ := h (.inl (.inr (i,p)))
  rcases v with ⟨j,t⟩|u
  · have e : i=j := by simpa [selected] using ok
    subst j
    exact ⟨t,hv⟩
  · exact Bool.noConfusion ok

theorem recover {f : Matrix c n} {z : V n → Bool} (h : hits f z) :
    models f (read z) ∧ extension (read z)=z := by
  have pair (j : Fin n) : z (.inl (j,false))= !(z (.inl (j,true))) := by
    obtain ⟨a,ha⟩ := pair_hit z h j true
    obtain ⟨b,hb⟩ := pair_hit z h j false
    cases a <;> cases b <;> simp_all
  have inv : extension (read z)=z := by
    funext v
    rcases v with ⟨j,t⟩|u
    · cases t <;> cases e : z (.inl (j,true)) <;> simp [extension,read,pair,e]
    · obtain ⟨k,hk,yes⟩ := h (.inr u)
      rcases k with k|v
      · exact Bool.noConfusion hk
      · have eq : v=u := Subsingleton.elim _ _
        exact eq ▸ yes.symm
  refine ⟨fun r => ?_,inv⟩
  obtain ⟨v,sel,yes⟩ := h (.inl (.inl r))
  rcases v with ⟨j,t⟩|u
  · rw [←inv] at yes
    have eq : read z j=t := by simpa [extension,sign] using yes
    exact ⟨j,eq ▸ sel⟩
  · exact Bool.noConfusion sel

def toBits (z : V n → Bool) (i : Fin (n*2+1)) := finTwoEquiv.symm (z ((vars n).symm i))
def fromBits (x : Bits (n*2+1)) (j : V n) := finTwoEquiv (x (vars n j))

private theorem row_sat (p : Bool) {N : ℕ} (s : KleinOctantClauseBits.Mask N) (x : Bits N) :
    sat p s x ↔ ∃ i, s i=true ∧ finTwoEquiv (x i)=p := by
  cases p <;> unfold sat <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply exists_congr <;> intro i <;> apply and_congr_right <;> intro _ <;> generalize x i=d <;> fin_cases d <;> decide

theorem hits_iff (f : Matrix c n) (x : Bits (n*2+1)) :
    (∀ r, sat (signs c n r) (clauseSet f r) x) ↔ hits f (fromBits x) := by
  constructor
  · intro h r
    obtain ⟨i,hi,eq⟩ := (row_sat ..).1 (h (rows c n r))
    refine ⟨(vars n).symm i,?_,?_⟩
    · simpa [clauseSet] using hi
    · simpa [fromBits,signs] using eq
  · intro h r
    obtain ⟨j,sel,ok⟩ := h ((rows c n).symm r)
    exact (row_sat ..).2 ⟨vars n j,by simpa [clauseSet] using sel,ok⟩

def solutionEquiv (f : Matrix c n) :
    {x : Fin n → Bool // models f x} ≃ Solutions (clauseSet f) (signs c n) where
  toFun x := ⟨toBits (extension x.val),(hits_iff ..).2 (by
    have eq : fromBits (toBits (extension x.val))=extension x.val := by funext j; simp [fromBits,toBits]
    rw [eq]; exact extend_hits f x.val x.property)⟩
  invFun y := ⟨read (fromBits y.val),(recover ((hits_iff ..).1 y.property)).1⟩
  left_inv x := Subtype.ext (by funext j; simp [read,fromBits,toBits,extension])
  right_inv y := Subtype.ext (by
    have inv := (recover ((hits_iff ..).1 y.property)).2
    funext i
    change finTwoEquiv.symm (extension (read (fromBits y.val)) _)=_
    rw [inv]; simp [fromBits])

theorem inhabited_rows {f : Matrix c n} {x : Fin n → Bool} (hx : models f x) :
    ∀ r, 0<full (clauseSet f r) := by
  intro r
  obtain ⟨j,sel,_⟩ := extend_hits f x hx ((rows c n).symm r)
  have bit : clauseSet f r (vars n j)=true := by simpa [clauseSet] using sel
  apply Nat.pos_of_ne_zero
  intro zero
  have bad := (KleinOctantResidueFormula.read_zero (ones (clauseSet f r))).1 zero (vars n j)
  simp [ones,bit] at bad


end D5.S3.Geometry.AngularReadouts.KleinOctantMixedClausePairs
