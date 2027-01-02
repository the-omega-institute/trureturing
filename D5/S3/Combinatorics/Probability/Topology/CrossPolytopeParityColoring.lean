/- GID: D5/S3/Combinatorics/Probability/Topology/CrossPolytopeParityColoring
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CrossPolytopeParityColoring
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact signed cross-polytope orientation flag coloring with corrected doubled negacyclic signedPrefix classes. -/
import D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
import Mathlib.Tactic

open Equiv Equiv.Perm Finset
namespace D5.S3.Combinatorics.Probability.Topology.CrossPolytopeParityColoring
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
noncomputable section
set_option autoImplicit false
variable {N d : ℕ}

def posInitial (k : ℕ) : Finset (Fin N) := univ.filter fun i=>i.val<k

def posShift (s : Finset (Fin N)) (a : Fin N) : Finset (Fin N) :=
  s.image (fun i=>i+a)

def skipTwo [NeZero N] : Finset (Fin N) := {0,2}
def skipFour [NeZero N] : Finset (Fin N) := {0,1,2,4}

theorem interval_shift_inj (hN : 2≤N) (k : ℕ) (hk : 0<k) (hk' : k<N) :
    Function.Injective (posShift (posInitial (N:=N) k)) := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+2 := ⟨N-2,by omega⟩
  exact SimplexParityFlagColoring.shifted_interval_injective k hk hk'

theorem skip_two_shift_inj [NeZero N] (hN : 6≤N) :
    Function.Injective (posShift (skipTwo (N:=N))) := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+6 := ⟨N-6,by omega⟩
  exact SimplexParityFlagColoring.shifted_skippedPair_injective

theorem skip_two_not_interval [NeZero N] (hN : 6≤N) (a b : Fin N)
    (k : ℕ) (hk : 0<k) (hk' : k<N) :
    posShift skipTwo a≠posShift (posInitial k) b := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+6 := ⟨N-6,by omega⟩
  exact SimplexParityFlagColoring.shifted_skippedPair_not_interval a b k hk hk'

theorem skip_four_not_interval [NeZero N] (hN : 6≤N) (a b : Fin N)
    (k : ℕ) (hk : 0<k) (hk' : k<N) :
    posShift skipFour a≠posShift (posInitial k) b := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+6 := ⟨N-6,by omega⟩
  exact SimplexParityFlagColoring.shifted_skippedFour_not_interval a b k hk hk'

theorem skip_four_shift_inj [NeZero N] (hN : 10≤N) :
    Function.Injective (posShift (skipFour (N:=N))) := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+10 := ⟨N-10,by omega⟩
  intro a b h
  change SimplexParityFlagColoring.shiftSet SimplexParityFlagColoring.skippedFour a=
    SimplexParityFlagColoring.shiftSet SimplexParityFlagColoring.skippedFour b at h
  have hb:=congrArg SimplexParityFlagColoring.leftBoundary h
  rw [SimplexParityFlagColoring.boundary_shiftSet,SimplexParityFlagColoring.boundary_shiftSet,
    SimplexParityFlagColoring.skippedFour_boundary] at hb
  have ha : a∈SimplexParityFlagColoring.shiftSet ({0,4} : Finset (Fin (m+10))) b := by
    rw [←hb,SimplexParityFlagColoring.mem_shiftSet]
    simp
  have hc : b∈SimplexParityFlagColoring.shiftSet ({0,4} : Finset (Fin (m+10))) a := by
    rw [hb,SimplexParityFlagColoring.mem_shiftSet]
    simp
  rw [SimplexParityFlagColoring.mem_shiftSet] at ha hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hc
  rcases ha with ha|ha
  · exact sub_eq_zero.mp ha
  · rcases hc with hc|hc
    · exact (sub_eq_zero.mp hc).symm
    · have hz : (4 : Fin (m+10))+4=0 := by
        calc
          _ = (a-b)+(b-a) := by rw [ha,hc]
          _ = 0 := by abel
      have hv:=congrArg Fin.val hz
      have hval : ((4 : Fin (m+10))+4).val=8 := by
        change (4 % (m+10)+4 % (m+10)) % (m+10)=8
        have h4 : 4 % (m+10)=4 := Nat.mod_eq_of_lt (by omega)
        rw [h4,Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hv
      change 8=0 at hv
      omega

theorem swap_pos_two [NeZero N] (hN : 6≤N) (k : ℕ) :
    (posInitial (N:=N) k).image (Equiv.swap 1 2)=if k=2 then skipTwo else posInitial k := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+6 := ⟨N-6,by omega⟩
  exact SimplexParityFlagColoring.swap_two_prefix k

theorem swap_pos_four [NeZero N] (hN : 6≤N) (k : ℕ) :
    (posInitial (N:=N) k).image (Equiv.swap 3 4)=if k=4 then skipFour else posInitial k := by
  obtain ⟨m,rfl⟩ : ∃ m,N=m+6 := ⟨N-6,by omega⟩
  exact SimplexParityFlagColoring.swap_four_prefix k

/-- Actual unordered signed signedPrefix; no forgetting of the vertex signs. -/
def signedPrefix (w : SignedWord d) (k : ℕ) : Finset (SignedVertex d) :=
  (posInitial (N:=d) k).image (vertex w)

theorem prefix_extended (w : SignedWord d) (k : ℕ) (hk : k≤d) :
    signedPrefix w k=(posInitial (N:=d+d) k).image (extendedWord w) := by
  ext v
  simp only [signedPrefix,posInitial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨i.castAdd d,hi,?_⟩
    rwa [extended_first]
  · rintro ⟨i,hi,he⟩
    let j : Fin d := ⟨i.val,lt_of_lt_of_le hi hk⟩
    have hj : j.castAdd d=i := Fin.ext rfl
    refine ⟨j,hi,?_⟩
    rwa [←hj,extended_first] at he

variable {n : ℕ}

theorem prefix_rotate (w : SignedWord (n+1)) (a : Fin ((n+1)+(n+1))) (k : ℕ) (hk : k≤n+1) :
    signedPrefix (negaRotate w a) k=(posShift (posInitial k) a).image (extendedWord w) := by
  rw [prefix_extended _ _ hk]
  unfold posShift
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact nega_rotate_extended w a i

theorem nega_prefix_separation (w : SignedWord (n+1)) (a b : Fin ((n+1)+(n+1)))
    (hne : a≠b) (k : ℕ) (hk : 0<k) (hk' : k≤n+1) :
    signedPrefix (negaRotate w a) k≠signedPrefix (negaRotate w b) k := by
  intro h
  rw [prefix_rotate _ _ _ hk',prefix_rotate _ _ _ hk'] at h
  exact hne (interval_shift_inj (by omega) k hk (by omega)
    (Finset.image_injective (extendedWord w).injective h))

theorem canonical_even_orientation (w : SignedWord (n+1)) (hn : Even (n+1)) :
    orientation (canonical w)=orientation w := by
  rw [canonical,nega_rotate_orientation,hn.neg_one_pow]
  simp

theorem even_prefix_coloring (hn : 1≤n) (he : Even (n+1)) (e : ℤˣ) :
    ∃ c : {w : SignedWord (n+1) // orientation w=e}→Fin (2^(n-1)*n.factorial),
      ∀ w v,w≠v→c w=c v→∀ k,0<k→k≤n+1→signedPrefix w.val k≠signedPrefix v.val k := by
  let E := Fintype.equivFinOfCardEq (canonical_sign_card n hn e)
  refine ⟨fun w=>E ⟨⟨canonical w.val,canonical_first w.val⟩,
    (canonical_even_orientation w.val he).trans w.property⟩,?_⟩
  intro w v hne hcolor k hk hk'
  have hc : canonical w.val=canonical v.val :=
    congrArg (fun x : CanonicalSign n e=>x.val.val) (E.injective hcolor)
  let a:= -((extendedWord w.val).symm (0,false))
  let b:= -((extendedWord v.val).symm (0,false))
  have hw : w.val=negaRotate (canonical w.val) a := (rotate_canonical w.val).symm
  have hv : v.val=negaRotate (canonical w.val) b := by rw [hc]; exact (rotate_canonical v.val).symm
  have hab : a≠b := by intro h; apply hne; apply Subtype.ext; rw [hw,hv,h]
  rw [hw,hv]
  exact nega_prefix_separation _ _ _ hab k hk hk'

section Correction
variable {m : ℕ}

private theorem small_ne (a b : ℕ) (ha : a<m+5) (hb : b<m+5) (h : a≠b) :
    Fin.ofNat (m+5) a≠Fin.ofNat (m+5) b := by
  intro he
  have hv:=congrArg Fin.val he
  change a % (m+5)=b % (m+5) at hv
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hv
  exact h hv

def specialWord (w : SignedWord (m+5)) : Prop := w.1 1=0 ∨ w.1 2=0

local instance (w : SignedWord (m+5)) : Decidable (specialWord w) := by unfold specialWord; infer_instance

def correctWord (w : SignedWord (m+5)) : SignedWord (m+5) :=
  if specialWord w then reindex w (Equiv.swap 3 4) else reindex w (Equiv.swap 1 2)

theorem special_word_inverse (w : SignedWord (m+5)) :
    specialWord w ↔ w.1.symm 0=1 ∨ w.1.symm 0=2 := by
  unfold specialWord
  constructor
  · rintro (h|h)
    · exact Or.inl (w.1.injective (by simpa using h.symm))
    · exact Or.inr (w.1.injective (by simpa using h.symm))
  · rintro (h|h)
    · exact Or.inl (by rw [←h]; simp)
    · exact Or.inr (by rw [←h]; simp)

theorem correct_anchor_vertex (w : SignedWord (m+5)) (i : Fin (m+5)) (hi : w.1 i=0) :
    vertex (correctWord w) i=vertex w i := by
  unfold correctWord
  split_ifs with h
  · have hh : i=1 ∨ i=2 := by
      rcases h with h|h
      · exact Or.inl (w.1.injective (hi.trans h.symm))
      · exact Or.inr (w.1.injective (hi.trans h.symm))
    rw [reindex_vertex,Equiv.swap_apply_of_ne_of_ne]
    · rcases hh with hh|hh
      · rw [hh]; exact small_ne 1 3 (by omega) (by omega) (by omega)
      · rw [hh]; exact small_ne 2 3 (by omega) (by omega) (by omega)
    · rcases hh with hh|hh
      · rw [hh]; exact small_ne 1 4 (by omega) (by omega) (by omega)
      · rw [hh]; exact small_ne 2 4 (by omega) (by omega) (by omega)
  · rw [reindex_vertex,Equiv.swap_apply_of_ne_of_ne]
    · intro he; exact h (Or.inl (he ▸ hi))
    · intro he; exact h (Or.inr (he ▸ hi))

theorem correct_anchor_unsigned (w : SignedWord (m+5)) :
    (correctWord w).1.symm 0=w.1.symm 0 := by
  apply (correctWord w).1.injective
  have he := congrArg Prod.fst (correct_anchor_vertex w (w.1.symm 0) (w.1.apply_symm_apply 0))
  change (correctWord w).1 (w.1.symm 0)=w.1 (w.1.symm 0) at he
  rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]

theorem correct_special_word (w : SignedWord (m+5)) : specialWord (correctWord w)↔specialWord w := by
  simp only [special_word_inverse,correct_anchor_unsigned]

theorem correct_word_involutive : Function.Involutive (correctWord (m:=m)) := by
  intro w
  by_cases h : specialWord w
  · have h' := (correct_special_word w).2 h
    have he : correctWord (correctWord w)=reindex (correctWord w) (Equiv.swap 3 4) := ite_eq_left h'
    rw [he,correctWord,ite_eq_left h,reindex_reindex]
    simp [reindex]
  · have h' : ¬specialWord (correctWord w) := fun hh=>h ((correct_special_word w).1 hh)
    have he : correctWord (correctWord w)=reindex (correctWord w) (Equiv.swap 1 2) := ite_eq_right h'
    rw [he,correctWord,ite_eq_right h,reindex_reindex]
    simp [reindex]

theorem correct_word_orientation (w : SignedWord (m+5)) : orientation (correctWord w)= -orientation w := by
  unfold correctWord
  split_ifs
  · have h : (3 : Fin (m+5))≠4 := small_ne 3 4 (by omega) (by omega) (by omega)
    rw [reindex_orientation,Perm.sign_swap h]
    simp
  · have h : (1 : Fin (m+5))≠2 := small_ne 1 2 (by omega) (by omega) (by omega)
    rw [reindex_orientation,Perm.sign_swap h]
    simp

theorem correct_extended_anchor (w : SignedWord (m+5)) :
    (extendedWord (correctWord w)).symm (0,false)=(extendedWord w).symm (0,false) := by
  let i := (extendedWord w).symm (0,false)
  have hi : extendedWord w i=(0,false) := (extendedWord w).apply_symm_apply _
  apply (extendedWord (correctWord w)).injective
  rw [Equiv.apply_symm_apply]
  change (0,false)=extendedWord (correctWord w) i
  obtain ⟨s,hs⟩:=finSumFinEquiv.surjective i
  rcases s with j|j
  · rw [←hs,finSumFinEquiv_apply_left,extended_first] at hi ⊢
    have hcoord : w.1 j=0 := congrArg Prod.fst hi
    rw [correct_anchor_vertex w j hcoord,hi]
  · rw [←hs,finSumFinEquiv_apply_right,extended_second] at hi ⊢
    have hcoord : w.1 j=0 := congrArg Prod.fst hi
    rw [correct_anchor_vertex w j hcoord,hi]

theorem correct_canonical_orientation (w : SignedWord (m+5)) :
    orientation (canonical (correctWord w))= -orientation (canonical w) := by
  rw [canonical,canonical,nega_rotate_orientation,nega_rotate_orientation,
    correct_extended_anchor,correct_word_orientation]
  simp

theorem prefix_reindex_swap (w : SignedWord d) (a b : Fin d) (k : ℕ) (hk : k≤d) :
    signedPrefix (reindex w (Equiv.swap a b)) k=
      ((posInitial (N:=d+d) k).image (Equiv.swap (a.castAdd d) (b.castAdd d))).image (extendedWord w) := by
  rw [prefix_extended _ _ hk,Finset.image_image]
  apply Finset.image_congr
  intro i hi
  have hiv : i.val<k := by simpa [posInitial] using hi
  let j : Fin d := ⟨i.val,lt_of_lt_of_le hiv hk⟩
  have hj : j.castAdd d=i := Fin.ext rfl
  rw [←hj,extended_first,reindex_vertex]
  change vertex w (Equiv.swap a b j)=extendedWord w (Equiv.swap (a.castAdd d) (b.castAdd d) (j.castAdd d))
  rw [←Function.Injective.map_swap (Fin.castAdd_injective d d),extended_first]

private theorem cast_numeral (k : ℕ) (hk : k<m+5) :
    (Fin.ofNat (m+5) k).castAdd (m+5)=Fin.ofNat ((m+5)+(m+5)) k := by
  apply Fin.ext
  change k % (m+5)=k % ((m+5)+(m+5))
  rw [Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (by omega)]

theorem correct_prefix (w : SignedWord (m+5)) (k : ℕ) (hk : k≤m+5) :
    signedPrefix (correctWord w) k=
      if specialWord w then (if k=4 then skipFour else posInitial k).image (extendedWord w)
      else (if k=2 then skipTwo else posInitial k).image (extendedWord w) := by
  unfold correctWord
  split
  · rw [prefix_reindex_swap _ _ _ _ hk]
    have h3 : (3 : Fin (m+5)).castAdd (m+5)=(3 : Fin ((m+5)+(m+5))) := cast_numeral 3 (by omega)
    have h4 : (4 : Fin (m+5)).castAdd (m+5)=(4 : Fin ((m+5)+(m+5))) := cast_numeral 4 (by omega)
    rw [h3,h4,swap_pos_four (by omega)]
  · rw [prefix_reindex_swap _ _ _ _ hk]
    have h1 : (1 : Fin (m+5)).castAdd (m+5)=(1 : Fin ((m+5)+(m+5))) := cast_numeral 1 (by omega)
    have h2 : (2 : Fin (m+5)).castAdd (m+5)=(2 : Fin ((m+5)+(m+5))) := cast_numeral 2 (by omega)
    rw [h1,h2,swap_pos_two (by omega)]

def correctedRow (w : SignedWord (m+5)) (e : ℤˣ) : SignedWord (m+5) :=
  if orientation w=e then w else correctWord w

def correctedShape (w : SignedWord (m+5)) (e : ℤˣ) (k : ℕ) :
    Finset (Fin ((m+5)+(m+5))) :=
  if orientation w=e then posInitial k
  else if specialWord w then if k=4 then skipFour else posInitial k
  else if k=2 then skipTwo else posInitial k

theorem corrected_row_prefix (w : SignedWord (m+5)) (e : ℤˣ) (k : ℕ) (hk : k≤m+5) :
    signedPrefix (correctedRow w e) k=(correctedShape w e k).image (extendedWord w) := by
  unfold correctedRow correctedShape
  split
  · exact prefix_extended w k hk
  · rw [correct_prefix w k hk]
    split <;> rfl

theorem rotated_image (s : Finset (Fin ((m+5)+(m+5)))) (w : SignedWord (m+5))
    (a : Fin ((m+5)+(m+5))) : s.image (extendedWord (negaRotate w a))=(posShift s a).image (extendedWord w) := by
  unfold posShift
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact nega_rotate_extended w a i

theorem shape_two (w : SignedWord (m+5)) (e : ℤˣ) :
    correctedShape w e 2=if orientation w≠e ∧ ¬specialWord w then skipTwo else posInitial 2 := by
  unfold correctedShape
  by_cases h:orientation w=e <;> by_cases hs:specialWord w <;> simp [h,hs]

theorem shape_four (w : SignedWord (m+5)) (e : ℤˣ) :
    correctedShape w e 4=if orientation w≠e ∧ specialWord w then skipFour else posInitial 4 := by
  unfold correctedShape
  by_cases h:orientation w=e <;> by_cases hs:specialWord w <;> simp [h,hs]

theorem shape_other (w : SignedWord (m+5)) (e : ℤˣ) (k : ℕ) (h2:k≠2) (h4:k≠4) :
    correctedShape w e k=posInitial k := by
  unfold correctedShape
  by_cases h:orientation w=e <;> by_cases hs:specialWord w <;> simp [h,hs,h2,h4]

/-- On the actual doubled signed vertex cycle, every corrected prefix of two
distinct starts is distinct, including rank four at order five. Using the
2d signed positions rather than unsigned residues makes the wrap exact. -/
theorem corrected_orbit_separation (w : SignedWord (m+5)) (a b : Fin ((m+5)+(m+5)))
    (hne : a≠b) (e : ℤˣ) (k : ℕ) (hk : 0<k) (hk' : k≤m+5) :
    signedPrefix (correctedRow (negaRotate w a) e) k≠
      signedPrefix (correctedRow (negaRotate w b) e) k := by
  intro h
  rw [corrected_row_prefix _ _ _ hk',corrected_row_prefix _ _ _ hk',
    rotated_image,rotated_image] at h
  have he:=Finset.image_injective (extendedWord w).injective h
  by_cases h2:k=2
  · subst k
    rw [shape_two,shape_two] at he
    split_ifs at he
    · exact hne (skip_two_shift_inj (by omega) he)
    · exact skip_two_not_interval (by omega) a b 2 (by omega) (by omega) he
    · exact skip_two_not_interval (by omega) b a 2 (by omega) (by omega) he.symm
    · exact hne (interval_shift_inj (by omega) 2 (by omega) (by omega) he)
  · by_cases h4:k=4
    · subst k
      rw [shape_four,shape_four] at he
      split_ifs at he
      · exact hne (skip_four_shift_inj (by omega) he)
      · exact skip_four_not_interval (by omega) a b 4 (by omega) (by omega) he
      · exact skip_four_not_interval (by omega) b a 4 (by omega) (by omega) he.symm
      · exact hne (interval_shift_inj (by omega) 4 (by omega) (by omega) he)
    · rw [shape_other _ _ _ h2 h4,shape_other _ _ _ h2 h4] at he
      exact hne (interval_shift_inj (by omega) k hk (by omega) he)

def chosenOrbitMember (w : SignedWord (m+5)) : SignedWord (m+5) :=
  if orientation (canonical w)=1 then w else correctWord w

def parityColor (w : SignedWord (m+5)) : SignedWord (m+5) := canonical (chosenOrbitMember w)

theorem parity_color_first (w : SignedWord (m+5)) : vertex (parityColor w) 0=(0,false) := canonical_first _

theorem parity_color_sign (w : SignedWord (m+5)) : orientation (parityColor w)=1 := by
  unfold parityColor chosenOrbitMember
  split_ifs with h
  · exact h
  · rw [correct_canonical_orientation]
    rw [(Int.units_eq_one_or (orientation (canonical w))).resolve_left h]
    decide

theorem chosen_recover (w : SignedWord (m+5)) :
    correctedRow (chosenOrbitMember w) (orientation w)=w := by
  unfold chosenOrbitMember
  split_ifs
  · simp [correctedRow]
  · have hne : orientation (correctWord w)≠orientation w := by
      rw [correct_word_orientation]
      exact fun h=>SimplexParityFlagColoring.units_ne_neg _ h.symm
    unfold correctedRow
    rw [ite_eq_right hne,correct_word_involutive]

theorem parity_color_separation (w v : SignedWord (m+5)) (hs : orientation w=orientation v)
    (hne : w≠v) (hcolor : parityColor w=parityColor v)
    (k : ℕ) (hk : 0<k) (hk' : k≤m+5) : signedPrefix w k≠signedPrefix v k := by
  let x:=chosenOrbitMember w
  let y:=chosenOrbitMember v
  let a:= -((extendedWord x).symm (0,false))
  let b:= -((extendedWord y).symm (0,false))
  have hxy : canonical x=canonical y := hcolor
  have hx : x=negaRotate (canonical x) a := (rotate_canonical x).symm
  have hy : y=negaRotate (canonical x) b := by rw [hxy]; exact (rotate_canonical y).symm
  have hab : a≠b := by
    intro h
    have he:x=y := by rw [hx,hy,h]
    apply hne
    calc
      w=correctedRow x (orientation w) := (chosen_recover w).symm
      _=correctedRow y (orientation v) := by rw [he,hs]
      _=v := chosen_recover v
  have hw : w=correctedRow (negaRotate (canonical x) a) (orientation w) := by rw [←hx]; exact (chosen_recover w).symm
  have hv : v=correctedRow (negaRotate (canonical x) b) (orientation w) := by rw [←hy,hs]; exact (chosen_recover v).symm
  rw [hw,hv]
  exact corrected_orbit_separation _ _ _ hab _ _ hk hk'

theorem corrected_prefix_coloring (e : ℤˣ) :
    ∃ c : {w : SignedWord (m+5) // orientation w=e}→Fin (2^(m+3)*(m+4).factorial),
      ∀ w v,w≠v→c w=c v→∀ k,0<k→k≤m+5→signedPrefix w.val k≠signedPrefix v.val k := by
  let E := Fintype.equivFinOfCardEq (canonical_sign_card (m+4) (by omega) 1)
  refine ⟨fun w=>E ⟨⟨parityColor w.val,parity_color_first _⟩,parity_color_sign _⟩,?_⟩
  intro w v hne he k hk hk'
  have hh:=congrArg (fun x : CanonicalSign (m+4) 1=>x.val.val) (E.injective he)
  exact parity_color_separation _ _ (w.property.trans v.property.symm)
    (fun h=>hne (Subtype.ext h)) hh k hk hk'

end Correction

abbrev Code3 := Fin 3 × Fin 2 × Bool × Bool × Bool

def codeWord3 (c : Code3) : SignedWord 3 :=
  (decomposeFin.symm (c.1,decomposeFin.symm (c.2.1,1)),![c.2.2.1,c.2.2.2.1,c.2.2.2.2])

def code3OfWord (w : SignedWord 3) : Code3 :=
  ((decomposeFin w.1).1,(decomposeFin (decomposeFin w.1).2).1,w.2 0,w.2 1,w.2 2)

theorem code3_word_recover (w : SignedWord 3) : codeWord3 (code3OfWord w)=w := by
  have he : (1 : Perm (Fin 1))=(decomposeFin (decomposeFin w.1).2).2 := Subsingleton.elim _ _
  apply Prod.ext
  · unfold codeWord3 code3OfWord
    dsimp only
    rw [he,Prod.mk.eta,Equiv.symm_apply_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  · funext i
    fin_cases i <;> rfl

def codeVertex3 (c : Code3) (i : Fin 3) : SignedVertex 3 :=
  if i=0 then (c.1,c.2.2.1) else if i=1 then
    (swap 0 c.1 (swap 0 c.2.1 0).succ,c.2.2.2.1) else
    (swap 0 c.1 (swap 0 c.2.1 1).succ,c.2.2.2.2)

theorem code3_vertex (c : Code3) (i : Fin 3) : vertex (codeWord3 c) i=codeVertex3 c i := by
  fin_cases i <;>
    simp [vertex,codeWord3,codeVertex3,decomposeFin_symm_apply_zero,decomposeFin_symm_of_one]
  change decomposeFin.symm (c.1,swap 0 c.2.1) (1:Fin 2).succ = _
  exact decomposeFin_symm_apply_succ _ _ _

def codeOrient3 (c : Code3) : Bool :=
  (decide (c.1≠0)) ^^ (decide (c.2.1≠0)) ^^ c.2.2.1 ^^ c.2.2.2.1 ^^ c.2.2.2.2

theorem code3_orientation (c : Code3) : orientation (codeWord3 c)=signUnit (codeOrient3 c) := by
  rcases c with ⟨i,j,a,b,c⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> cases c <;>
    simp [orientation,codeWord3,codeOrient3,decomposeFin.symm_sign,Fin.prod_univ_three,signUnit]

def codePrefix3 (c : Code3) (k : ℕ) : Finset (SignedVertex 3) :=
  (univ.filter fun i:Fin 3=>i.val<k).image (codeVertex3 c)

theorem code3_prefix (c : Code3) (k : ℕ) : signedPrefix (codeWord3 c) k=codePrefix3 c k := by
  unfold signedPrefix codePrefix3
  apply Finset.image_congr
  intro i _
  exact code3_vertex c i

def codeColor3 (c : Code3) : Fin 4 :=
  let table : Fin 48 → Fin 4 := ![2,1,0,1,2,1,0,1,2,3,0,3,2,3,0,3,0,1,0,1,0,2,0,2,3,3,2,2,1,1,3,3,1,1,2,2,3,3,1,1,0,3,0,3,0,2,0,2]
  table ⟨c.1.val*16+c.2.1.val*8+(if c.2.2.1 then 4 else 0)+(if c.2.2.2.1 then 2 else 0)+(if c.2.2.2.2 then 1 else 0),by
    have hi:=c.1.isLt
    have hj:=c.2.1.isLt
    split <;> split <;> split <;> omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem code3_separation : ∀ u v : Code3,u≠v→codeOrient3 u=codeOrient3 v→codeColor3 u=codeColor3 v→
    ∀ k:Fin 3,codePrefix3 u (k.val+1)≠codePrefix3 v (k.val+1) := by decide

theorem dimension_three_prefix_coloring (e : ℤˣ) :
    ∃ c : {w : SignedWord 3 // orientation w=e}→Fin 4,
      ∀ w v,w≠v→c w=c v→∀ k,0<k→k≤3→signedPrefix w.val k≠signedPrefix v.val k := by
  refine ⟨fun w=>codeColor3 (code3OfWord w.val),?_⟩
  intro w v hne hc k hk hk'
  have hword : code3OfWord w.val≠code3OfWord v.val := by
    intro he; apply hne; apply Subtype.ext
    rw [←code3_word_recover w.val,←code3_word_recover v.val,he]
  have horient : codeOrient3 (code3OfWord w.val)=codeOrient3 (code3OfWord v.val) := by
    have he:=w.property.trans v.property.symm
    rw [←code3_word_recover w.val,←code3_word_recover v.val,code3_orientation,code3_orientation] at he
    cases h₁:codeOrient3 (code3OfWord w.val) <;>
      cases h₂:codeOrient3 (code3OfWord v.val) <;> simp_all [signUnit]
  have he:=code3_separation _ _ hword horient hc ⟨k-1,by omega⟩
  have hk0 : k-1+1=k := by omega
  rw [hk0] at he
  rw [←code3_prefix,←code3_prefix,code3_word_recover,code3_word_recover] at he
  exact he

theorem all_prefix_coloring (n : ℕ) (hn : 2≤n) (e : ℤˣ) :
    ∃ c : {w : SignedWord (n+1) // orientation w=e}→Fin (2^(n-1)*n.factorial),
      ∀ w v,w≠v→c w=c v→∀ k,0<k→k≤n+1→signedPrefix w.val k≠signedPrefix v.val k := by
  by_cases h:n=2
  · subst n; exact dimension_three_prefix_coloring e
  · by_cases h':n=3
    · subst n; exact even_prefix_coloring (n:=3) (by omega) (by decide) e
    · obtain ⟨m,hm⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
      subst n
      exact corrected_prefix_coloring (m:=m) e

end
end D5.S3.Combinatorics.Probability.Topology.CrossPolytopeParityColoring
