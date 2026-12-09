/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMaskTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMaskTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A one-tape machine reads 107 zero flags per block. Tracking the subset of surviving signed residues checks the lift component in one pass, with exactly one instruction per input bit and one final halt. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantResidueAutomaton
import D5.S3.Geometry.AngularReadouts.FiniteControlBitScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMaskTape
set_option autoImplicit false

open KleinOctantResidueAutomaton
open KleinOctantSynchronousWeights KleinOctantSynchronousRows KleinOctantGridReadback
open KleinOctantResidueReadback TernarySupportTransfer
abbrev Buffer := {x : List Bool // x.length < 107}

instance : Finite Buffer := by
  let f : (Σ n : Fin 107, Fin n.val → Bool) → Buffer := fun ⟨n,u⟩ => ⟨List.ofFn u,by simp⟩
  apply Finite.of_surjective f
  intro x
  refine ⟨⟨⟨x.val.length,x.property⟩,x.val.get⟩,Subtype.ext ?_⟩
  exact List.ofFn_get x.val

def encode (s : Support) := List.ofFn fun j : Fin 107 => decide (j∈s)
def decode (bits : List Bool) : Support := Finset.univ.filter fun j => bits[j.val]?.getD false

theorem decode_encode (s : Support) : decode (encode s)=s := by
  ext j
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and,encode,List.getElem?_ofFn,dite_eq_left j.isLt,
    Option.getD_some,decide_eq_true_eq]

theorem encode_length (s : Support) : (encode s).length=107 := List.length_ofFn

abbrev Active (A : Machine) := Finset (Fin A.modulus)
abbrev Control (A : Machine) := Buffer × Active A
def clean : Buffer := ⟨[],by decide⟩
def update (A : Machine) (live : Active A) (s : Support) : Active A :=
  (live.filter (fun r => (s,r)∈A.table)).image (advance A)

theorem survivors (A : Machine) (ss : List Support) (live : Active A) :
    (ss.foldl (update A) live).Nonempty ↔ ∃ r∈live, path A r ss=true := by
  induction ss generalizing live with
  | nil => simp [path,Finset.Nonempty]
  | cons s ss ih =>
    rw [List.foldl_cons,ih]
    simp only [update,Finset.mem_image,Finset.mem_filter,path,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨r,⟨hr,pass⟩,rfl⟩,tail⟩
      exact ⟨r,hr,pass,tail⟩
    · rintro ⟨r,hr,pass,tail⟩
      exact ⟨_,⟨r,⟨hr,pass⟩,rfl⟩,tail⟩

def step (A : Machine) (state : Control A) (bit : Bool) : Control A :=
  let bits := state.1.val++[bit]
  if h : bits.length < 107 then (⟨bits,h⟩,state.2) else (clean,update A state.2 (decode bits))

def start (A : Machine) : Control A := (clean,A.initial.toFinset)
def finish (A : Machine) (st : Control A) := st.1.val.isEmpty && decide st.2.Nonempty
def readBits (A : Machine) (xs : List Bool) := finish A (xs.foldl (step A) (start A))

private theorem consume (A : Machine) (xs : List Bool) (p : Buffer) (live : Active A)
    (len : p.val.length+xs.length=107) :
    xs.foldl (step A) (p,live)=(clean,update A live (decode (p.val++xs))) := by
  induction xs generalizing p with
  | nil => have := p.property; simp only [List.length_nil,Nat.add_zero] at len; omega
  | cons x xs ih =>
    simp only [List.length_cons] at len
    by_cases h : (p.val++[x]).length < 107
    · rw [List.foldl_cons]
      simp only [step,dite_eq_left h]
      simpa only [List.append_assoc,List.singleton_append] using
        ih ⟨p.val++[x],h⟩ (by simp; omega)
    · have full : p.val.length+1≥107 := by simpa using h
      have ex : xs=[] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      simp only [List.foldl_cons,List.foldl_nil,step,dite_eq_right h]

private theorem blocks (A : Machine) (ss : List Support) (live : Active A) :
    (ss.flatMap encode).foldl (step A) (clean,live)=(clean,ss.foldl (update A) live) := by
  induction ss generalizing live with
  | nil => rfl
  | cons s ss ih =>
    have full := consume A (encode s) clean live (by simpa only [clean,List.length_nil,Nat.zero_add] using encode_length s)
    change (encode s).foldl (step A) (clean,live)=(clean,update A live (decode ([]++encode s))) at full
    rw [List.nil_append,decode_encode] at full
    rw [List.flatMap_cons,List.foldl_append,full,List.foldl_cons,ih]

theorem encoded (A : Machine) (ss : List Support) :
    readBits A (ss.flatMap encode)=acceptsMasks A ss := by
  unfold readBits start
  rw [blocks]
  apply Bool.eq_iff_iff.mpr
  simp [finish,clean,survivors,acceptsMasks]

theorem alignment (A : Machine) (xs : List Bool) (st : Control A) :
    (xs.foldl (step A) st).1.val.length=(st.1.val.length+xs.length)%107 := by
  induction xs generalizing st with
  | nil => simpa using (Nat.mod_eq_of_lt st.1.property).symm
  | cons b xs ih =>
    rw [List.foldl_cons,ih]
    have lim := st.1.property
    simp only [step,List.length_append,List.length_cons,List.length_nil]
    split
    · simp; omega
    · simp [clean]; omega

theorem truncated (A : Machine) (xs : List Bool) (bad : xs.length%107≠0) : readBits A xs=false := by
  have len := alignment A xs (start A)
  simp only [start,clean,List.length_nil,Nat.zero_add] at len
  have nz : (xs.foldl (step A) (start A)).1.val≠[] := by
    intro e
    have h := congrArg List.length e
    change (xs.foldl (step A) (start A)).1.val.length=0 at h
    exact bad (len ▸ h)
  simp [readBits,finish,nz]

noncomputable def tape (A : Machine) : Complexity.Machine := by
  let _ := Fintype.ofFinite (Control A)
  exact FiniteControlBitScan.machine (start A) (step A) (finish A)

theorem time (A : Machine) (xs : List Bool) :
    (∃ t, Complexity.runInput (tape A) (xs.length+1) xs=some (readBits A xs,t)) ∧
    (∀ fuel≤xs.length, Complexity.runInput (tape A) fuel xs=none) := by
  let _ := Fintype.ofFinite (Control A)
  exact FiniteControlBitScan.exact_time (start A) (step A) (finish A) xs

theorem binary_in_p (A : Machine) : Complexity.InP (fun xs => readBits A xs=true) := by
  let _ := Fintype.ofFinite (Control A)
  exact FiniteControlBitScan.in_p (start A) (step A) (finish A)

theorem packed_length (ss : List Support) : (ss.flatMap encode).length=107*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [List.flatMap_cons,List.length_append,encode_length,ih,List.length_cons]; omega

theorem grid_tape : ∃ A : Machine, ∀ {m b} (d : Fin b → Digit) (w : Word m b), 0<readWord d →
    (admissible d w ↔ rowsMatch lines d w (fun _ => 0) ∧ pinned w ∧ ¬zeroAt w tipCell ∧
      ∃ t, Complexity.runInput (tape A) (107*(m+1)+1) ((List.ofFn (maskOf w)).flatMap encode)=some (true,t)) := by
  obtain ⟨A,ok⟩ := fixed_machine
  refine ⟨A,?_⟩
  intro m b d w hd
  rw [ok d w hd]
  repeat' apply and_congr_right; intro _
  let ss := List.ofFn (maskOf w)
  have len : (ss.flatMap encode).length=107*(m+1) := by rw [packed_length]; simp only [ss,List.length_ofFn]
  obtain ⟨t,ht⟩ := (time A (ss.flatMap encode)).1
  rw [len,encoded] at ht
  constructor
  · intro h
    change acceptsMasks A ss=true at h
    exact ⟨t,h ▸ ht⟩
  · rintro ⟨u,hu⟩
    exact congrArg Prod.fst (Option.some.inj (ht.symm.trans hu))


end D5.S3.Geometry.AngularReadouts.KleinOctantMaskTape
