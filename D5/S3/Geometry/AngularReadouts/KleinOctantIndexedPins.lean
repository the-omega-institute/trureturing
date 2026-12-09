/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIndexedPins
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIndexedPins
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One physical permission bit is evaluated from row and column indices, the queried digit, interval comparisons and at most one lookup in the original dense CNF word. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBlueIntervals

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIndexedPins
set_option autoImplicit false

open KleinOctantBlueIntervals KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClausePinTable
open KleinOctantDenseClauseVerifier KleinOctantMixedClausePairs KleinOctantBinaryTests KleinOctantThirdsLink
open TernarySupportTransfer
variable {c n : ℕ}

/-- The original occurrence columns are interleaved by sign, followed by a dummy. -/
def selectedAt (c n : ℕ) (source : ℕ → Bool) (r j : ℕ) : Bool :=
  if r<c then decide (j<2*n) && source (r*(2*n)+j)
  else if r<c+2*n then decide (j<2*n ∧ (r-c)/2=j/2)
  else decide (j=2*n)

def negativeRow (c n r : ℕ) := decide (c≤r ∧ r<c+2*n ∧ (r-c)%2=0)

def blue (c n r h : ℕ) :=
  let H := height (c+2*n) (2*n+1)
  if negativeRow c n r then negativeBit H (2*r+2*((r-c)/2)) h else decide (h=H)

private theorem dummyCol (u : Fin 1) : (vars n (.inr u)).val=n*2 := by
  change n*2+u.val=n*2; omega

private theorem dummyRow (u : Fin 1) : (rows c n (.inr u)).val=c+n*2 := by
  change c+n*2+u.val=c+n*2; omega

private theorem signBound (b : Bool) : b.toNat<2 := by cases b <;> decide
private theorem selected_spec (f : Matrix c n) (source : ℕ → Bool)
    (reads : ∀ (i : Fin c) (j : Fin n) (p : Bool), source (i.val*(2*n)+(2*j.val+p.toNat))=f i j p)
    (i : Fin (c+n*2+1)) (k : Fin (n*2+1)) :
    selectedAt c n source i.val k.val=clauseSet f i k := by
  obtain ⟨(r|⟨j,p⟩)|u,rfl⟩ := (rows c n).surjective i <;>
    obtain ⟨⟨v,b⟩|w,rfl⟩ := (vars n).surjective k <;>
    simp only [selectedAt,clauseSet,Equiv.symm_apply_apply,selected,rowOriginal,rowPair,columnNumber,dummyCol,dummyRow]
  · rw [ite_eq_left r.isLt,decide_eq_true (by have := signBound b; omega),Bool.true_and]
    exact reads r v b
  · rw [ite_eq_left r.isLt,decide_eq_false (by omega),Bool.false_and]
  · have bp := signBound p
    have bb := signBound b
    rw [ite_eq_right (by omega),ite_eq_left (by omega),decide_eq_decide,Fin.ext_iff]
    omega
  · have bp := signBound p
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact decide_eq_false (by omega)
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact decide_eq_false (by have := signBound b; omega)
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact decide_eq_true (by omega)

private theorem sign_spec (i : Fin (c+n*2+1)) : negativeRow c n i.val= !(signs c n i) := by
  obtain ⟨(r|⟨j,p⟩)|u,rfl⟩ := (rows c n).surjective i <;>
    simp only [negativeRow,signs,Equiv.symm_apply_apply,sign,rowOriginal,rowPair]
  · simp [show ¬c≤r.val from Nat.not_le_of_gt r.isLt]
  · cases p <;> simp [Bool.toNat]
    omega
  · rw [dummyRow]
    exact decide_eq_false (by omega)

private theorem blue_spec (i : Fin (c+n*2+1)) (h : ℕ) : blue c n i.val h=blueBit i h := by
  unfold blue
  rw [sign_spec]
  obtain ⟨(r|⟨j,p⟩)|u,rfl⟩ := (rows c n).surjective i <;>
    simp only [blueBit,signs,Equiv.symm_apply_apply,sign]
  · simp [Nat.mul_comm]
  · cases p <;> simp [Nat.mul_comm,shift,rowPair]
  · simp [Nat.mul_comm]

private theorem mask_test {N : ℕ} (k top : ℕ) (s : Fin N → Bool) (h : ℕ) (v : Bool) :
    atBit k top s h v ↔ if h<k then v=false else if e : h-k<N then (s ⟨h-k,e⟩=true ∨ v=false)
      else v=top.testBit (h-(k+N)) := by
  unfold atBit
  split_ifs with low mid
  · constructor
    · exact fun ok => ok.1 low
    · intro eq
      exact ⟨fun _ => eq,fun _ _ _ => eq,fun j hj => (by omega : False).elim⟩
  · have splitAt : h=k+(h-k) := by omega
    constructor
    · intro ok
      cases e : s ⟨h-k,mid⟩
      · exact Or.inr (ok.2.1 _ splitAt e)
      · exact Or.inl rfl
    · intro ok
      refine ⟨fun bad => (low bad).elim,fun j hj bad => ?_,fun j hj => (by omega : False).elim⟩
      have same : j=⟨h-k,mid⟩ := Fin.ext (show j.val=h-k by omega)
      rcases ok with yes|no
      · rw [same,yes] at bad; contradiction
      · exact no
  · have loc : h=k+N+(h-(k+N)) := by omega
    exact ⟨fun ok => ok.2.2 _ loc,fun eq =>
      ⟨fun bad => (low bad).elim,fun j hj _ => (by omega : False).elim,fun j hj => by
        have : h-(k+N)=j := by omega
        rwa [←this]⟩⟩

/-- Fixed anchor columns of the 107-coordinate layout. -/
def anchor (x : ℕ) := decide ((21≤x ∧ x<27) ∨ (30≤x ∧ x<33))

private theorem anchor_spec (j : Fin 107) :
    (∃ v : Vertex, (v=8 ∨ v=7 ∨ v=10) ∧ ∃ t : Color, j=coord v t) ↔ anchor j.val := by
  decide +revert


private theorem topPow (m : ℕ) : 32*4^m=2^(2*m+5) := by rw [pow_add,pow_mul]; ring

private theorem rootTest (m N h : ℕ) (v : Bool) :
    atBit 0 (rootTop m) (fun _ : Fin N => true) h v ↔ h<N ∨ v=decide (h=N ∨ h=height m N) := by
  rw [mask_test]
  simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,Nat.zero_add,rootTop,topPow]
  by_cases less : h<N
  · simp [less]
  · have room : 1<(2:ℕ)^(2*m+5) := Nat.one_lt_two_pow (by omega)
    have t := Nat.testBit_two_pow_mul_add 1 room (h-N)
    have o (i : ℕ) : Nat.testBit 1 i=decide (i=0) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp only [Nat.mul_one,o] at t
    simp only [less,dite_false,false_or,t]
    by_cases hh : h-N<2*m+5
    · simp only [ite_eq_left hh]
      have eq : decide (h-N=0)=decide (h=N ∨ h=height m N) := by rw [decide_eq_decide]; unfold height; omega
      rw [eq]
    · simp only [ite_eq_right hh]
      have eq : decide (h-N-(2*m+5)=0)=decide (h=N ∨ h=height m N) := by rw [decide_eq_decide]; unfold height; omega
      rw [eq]

def window (k N h : ℕ) (mask : ℕ → Bool) (high v : Bool) : Bool :=
  if h<k then !v else if h<k+N then !v || mask (h-k) else v == high

private theorem window_spec {N : ℕ} (k top h : ℕ) (s : Fin N → Bool) (v high : Bool) (mask : ℕ → Bool)
    (occ : ∀ z : Fin N, mask z.val=s z) (hi : k+N≤h → high=top.testBit (h-(k+N))) :
    window k N h mask high v=true ↔ atBit k top s h v := by
  rw [mask_test]
  unfold window
  by_cases a : h<k
  · simp [a]
  · by_cases b : h<k+N
    · have d : h-k<N := by omega
      simp [a,b,d,←occ,or_comm]
    · have d : ¬h-k<N := by omega
      simp [a,b,d,hi (by omega)]

private def rules (c n : ℕ) (source : ℕ → Bool) (r x h : ℕ) (v : Bool) : Bool :=
  let N := 2*n+1
  let H := height (c+2*n) N
  let k := 2*r
  decide ((r=0 → x=12 → h<N ∨ v=decide (h=N ∨ h=H)) ∧
    (anchor x → v=decide (h=H)) ∧
    (x=11 → v=blue c n r h) ∧
    (x=10 → window k N h (selectedAt c n source r) (decide (h=H)) v=true) ∧
    (x=70 → window k N h (fun t => !(selectedAt c n source r t)) (decide (h=k+N)) v=true) ∧
    (x=9 → h=H → v=negativeRow c n r))

/-- Dispatch by physical coordinate before consulting a source occurrence. -/
def bit (c n : ℕ) (source : ℕ → Bool) (r x h : ℕ) (v : Bool) : Bool :=
  let N := 2*n+1
  let H := height (c+2*n) N
  let k := 2*r
  if x=10 then window k N h (selectedAt c n source r) (decide (h=H)) v
  else if x=70 then window k N h (fun t => !(selectedAt c n source r t)) (decide (h=k+N)) v
  else if x=11 then decide (v=blue c n r h)
  else if x=12 ∧ r=0 then decide (h<N ∨ v=decide (h=N ∨ h=H))
  else if anchor x then decide (v=decide (h=H))
  else if x=9 ∧ h=H then decide (v=negativeRow c n r) else true

private theorem bit_rules (c n : ℕ) (s : ℕ → Bool) (r x h : ℕ) (v : Bool) :
    bit c n s r x h v=rules c n s r x h v := by
  by_cases g : x=10
  · subst x; simp [bit,rules,anchor]
  by_cases e : x=70
  · subst x; simp [bit,rules,anchor]
  by_cases b : x=11
  · subst x; simp [bit,rules,anchor]
  by_cases root : x=12
  · subst x; by_cases rr : r=0 <;> simp [bit,rules,anchor,rr]
  by_cases a : anchor x
  · have nr : x≠9 := by rintro rfl; simp [anchor] at a
    simp [bit,rules,g,e,b,root,nr,a]
  · simp [bit,rules,g,e,b,root,a,Bool.or_assoc]

theorem bit_spec (f : Matrix c n) (source : ℕ → Bool)
    (reads : ∀ (i : Fin c) (j : Fin n) (p : Bool), source (i.val*(2*n)+(2*j.val+p.toNat))=f i j p)
    (i : Fin (c+n*2+1)) (x : Fin 107) (h : Fin (width (c+n*2) (n*2+1))) (v : Digit) :
    bit c n source i.val x.val h.val (decide (v.val=1))=permission (clauseSet f) (signs c n) i x h v := by
  let N := n*2+1
  let H := height (c+n*2) N
  let k := shift i
  let val := decide (v.val=1)
  have pin : ∀ z, selectedAt c n source i.val z.val=clauseSet f i z := selected_spec f source reads i
  have green (room : k+N≤h.val) : decide (h.val=H)=(greenTop i).testBit (h.val-(k+N)) := by
    rw [greenTop,topPow,Nat.testBit_two_pow]
    rw [decide_eq_decide]
    dsimp [H,height,k,shift,N] at *
    omega
  have edge (room : k+N≤h.val) : decide (h.val=k+N)=Nat.testBit 1 (h.val-(k+N)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
  have gr := window_spec k (greenTop i) h.val (clauseSet f i) val (decide (h.val=H)) _ pin green
  have sl := window_spec k 1 h.val (fun z => !(clauseSet f i z)) val (decide (h.val=k+N)) (fun t => !(selectedAt c n source i.val t))
    (fun z => congrArg Bool.not (pin z)) edge
  have scaleBit : (scale (c+n*2) N).testBit h.val=decide (h.val=H) := by
    rw [←power,Nat.testBit_two_pow,decide_eq_decide]; exact eq_comm
  have anc : (anchor x.val → val=decide (h.val=H)) ↔
      ∀ a : Vertex, a=8 ∨ a=7 ∨ a=10 → ∀ t, x=coord a t → val=(scale (c+n*2) N).testBit h.val := by
    rw [←anchor_spec,scaleBit]
    exact ⟨fun ok a ha t eq => ok ⟨a,ha,t,eq⟩,fun ok ⟨a,ha,t,eq⟩ => ok a ha t eq⟩
  rw [bit_rules]
  unfold rules permission
  rw [decide_eq_decide]
  change _ ↔ permits (clauseSet f) (signs c n) i x h.val val
  unfold permits
  rw [show 2*n=n*2 by omega]
  change ((i.val=0 → x.val=12 → h.val<N ∨ val=decide (h.val=N ∨ h.val=H)) ∧
    (anchor x.val → val=decide (h.val=H)) ∧ (x.val=11 → val=blue c n i.val h.val) ∧
    (x.val=10 → window k N h.val (selectedAt c n source i.val) (decide (h.val=H)) val=true) ∧
    (x.val=70 → window k N h.val (fun t => !(selectedAt c n source i.val t)) (decide (h.val=k+N)) val=true) ∧
    (x.val=9 → h.val=H → val=negativeRow c n i.val)) ↔ _
  rw [anc,gr,sl,rootTest,blue_spec,blueBit_spec f,sign_spec]
  simp only [Fin.ext_iff]
  rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantIndexedPins
