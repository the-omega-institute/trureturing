/- GID: D5/S3/Geometry/AngularReadouts/CentralTailRecords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CentralTailRecords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A primitive frame record appears exactly at the first sampled diagonal hit. Every later record appends central gates, with a sparse restriction and an exact compatibility test for late pins. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveProfileBounds
import D5.S3.Geometry.AngularReadouts.ProjectiveBoxWitness
import D5.S3.Geometry.AngularReadouts.BoundedSlotDepth

namespace D5.S3.Geometry.AngularReadouts.CentralTailRecords
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots SortedRayRecords IntervalSlotReader
open SparseSlotOrientations FreeSlotPolynomial IntervalTape
set_option autoImplicit false
variable {m k : ℕ}

def blocks (n : ℕ) (p : Ray) := (primitiveRead (3*n) p).bind parse

theorem blocks_iff (n : ℕ) (p : Ray) (bs : List Block) :
    blocks n p=some bs ↔ bs.length=n ∧ p=primitive (encode (word bs)) := by
  have e : blocks n p=some bs ↔ primitiveRead (3*n) p=some (word bs) := by
    unfold blocks
    cases h : primitiveRead (3*n) p with
    | none => simp
    | some ds =>
      simp only [Option.bind_some,Option.some.injEq]
      exact ⟨parse_inverse ds bs,fun eq => eq ▸ parse_word bs⟩
  rw [e,primitive_iff,word_size,Nat.mul_right_inj (by decide : (3:ℕ)≠0)]

private theorem parse_full (n : ℕ) (ds : Word) (h : ds.length = 3*n) : (parse ds).isSome := by
  induction n generalizing ds with
  | zero => have nil : ds=[] := List.length_eq_zero_iff.mp (by omega); simp [nil,parse]
  | succ n ih =>
    match ds with
    | [] => simp at h
    | [_] => simp only [List.length_cons,List.length_nil] at h; omega
    | [_,_] => simp only [List.length_cons,List.length_nil] at h; omega
    | a::b::c::rest =>
      simp only [List.length_cons] at h
      simpa [parse] using ih rest (by omega)

theorem hit (n : ℕ) (p : Ray) : (blocks n p).isSome = true ↔
    content p=1 ∧ ∃ v, ProjectiveDepthProfile.profile p=some v ∧ v.firstDepth≤3*n := by
  have track := ProjectiveDepthProfile.threshold p (3*n)
  have obs := congrArg Option.isSome (ProjectiveBoxWitness.read_spec (3*n) p)
  change ((ProjectiveDepthProfile.read (3*n) p).map _).isSome=_ at obs
  simp only [Option.isSome_map] at obs
  rw [←track,obs]
  by_cases one : content p=1
  · simp only [blocks,primitiveRead,one,ite_true,true_and]
    cases h : observe (3*n) p with
    | none => simp
    | some ds => simp [(parse_full n ds ((observe_iff ..).mp h).1)]
  · simp [blocks,primitiveRead,one]

theorem padded (p : Ray) (bs : List Block) (ok : blocks m p=some bs) (k : ℕ) :
    blocks (m+k) p=some (bs++List.replicate k (0,0,0)) := by
  induction k with
  | zero => simpa using ok
  | succ k ih =>
    obtain ⟨len,pt⟩ := (blocks_iff ..).mp ih
    apply (blocks_iff ..).mpr
    constructor
    · have := (blocks_iff ..).mp ok; simp [this.1]
    · rw [List.replicate_succ',←List.append_assoc,BoundedSlotDepth.pad_ray]; exact pt

theorem gates_pad (bs : List Block) (c : Fin 3) (k : ℕ) :
    gates c (bs++List.replicate k (0,0,0))=gates c bs++List.replicate k 63 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ',←List.append_assoc,BoundedSlotDepth.pad_gates,ih,List.append_assoc,List.replicate_succ' (a:=63)]

private def narrow (m : ℕ) {n : ℕ} (x : Pin n) : Option (Pin m) :=
  if h : x.1.val < m then some ⟨⟨x.1.val,h⟩,x.2⟩ else none

/-- Scan the listed pins, without enumerating the unpinned prefix. -/
def prefixPins (m : ℕ) (ps : Pins (m+k)) : Pins m := (ps.entries.filterMap (narrow m)).toAList

private theorem lookup_prefix_aux (xs : List (Pin (m+k))) (i : Fin m) :
    (xs.filterMap (narrow m)).dlookup i=xs.dlookup (i.castAdd k) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,s⟩ := a
    by_cases inside : j.val < m
    · by_cases eq : i.val=j.val
      · have e' : j=i.castAdd k := Fin.ext eq.symm
        subst j; simp [narrow]
      · have e : (⟨j.val,inside⟩ : Fin m)≠i := fun h => eq (congrArg Fin.val h).symm
        have e' : j≠i.castAdd k := fun h => eq (congrArg Fin.val h).symm
        simp only [List.filterMap_cons,narrow,dite_eq_left inside]
        rw [List.dlookup_cons_ne _ _ e.symm,List.dlookup_cons_ne _ _ e'.symm]; exact ih
    · have e' : j≠i.castAdd k := by intro e; subst j; exact inside i.isLt
      simp only [List.filterMap_cons,narrow,dite_eq_right inside]
      rw [List.dlookup_cons_ne _ _ e'.symm]; exact ih

theorem prefix_lookup (ps : Pins (m+k)) (i : Fin m) :
    (prefixPins m ps).lookup i=ps.lookup (i.castAdd k) := by
  rw [prefixPins,AList.lookup_to_alist,lookup_prefix_aux]; rfl

def tailOK (m : ℕ) (ps : Pins (m+k)) : Bool :=
  ps.entries.all (fun x => decide (m≤x.1.val → slot 63=readName x.2))

theorem pins_split (ps : Pins (m+k)) (ws : List Window) (gs : List Gate) (len : gs.length=m) :
    BoundedSlotDepth.good ps ws gs ↔ BoundedSlotDepth.good (prefixPins m ps) ws gs ∧ tailOK m ps=true := by
  simp only [BoundedSlotDepth.good,tailOK,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨win,all⟩
    refine ⟨⟨win,?_⟩,?_⟩
    · rintro ⟨i,s⟩ mem
      have h := AList.mem_lookup_iff.mp ((prefix_lookup ps i) ▸ (AList.mem_lookup_iff.mpr mem))
      exact all ⟨i.castAdd k,s⟩ h
    · rintro ⟨i,s⟩ mem late
      have h := all ⟨i,s⟩ mem
      change slot (gs[i.val]?.getD 63)=readName s at h
      have past : gs[i.val]?=none := List.getElem?_eq_none (len ▸ late)
      rw [past] at h; exact h
  · rintro ⟨⟨win,early⟩,late⟩
    refine ⟨win,?_⟩
    rintro ⟨i,s⟩ mem
    by_cases fit : i.val < m
    · let j : Fin m := ⟨i.val,fit⟩
      have eq : j.castAdd k=i := Fin.ext rfl
      have lookup : (prefixPins m ps).lookup j=some s := by rw [prefix_lookup,eq]; exact AList.mem_lookup_iff.mpr mem
      exact early ⟨j,s⟩ (AList.mem_lookup_iff.mp lookup)
    · change slot (gs[i.val]?.getD 63)=readName s
      have past : gs[i.val]?=none := List.getElem?_eq_none (by omega)
      rw [past]; exact late ⟨i,s⟩ mem (show m ≤ i.val by omega)

theorem good_pad (ps : Pins (m+k)) (ws : List Window) (gs : List Gate) :
    BoundedSlotDepth.good ps ws (gs++List.replicate k 63) ↔ BoundedSlotDepth.good ps ws gs := by
  suffices ∀ j, BoundedSlotDepth.good ps ws (gs++List.replicate j 63) ↔ BoundedSlotDepth.good ps ws gs from this k
  intro j; induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ',←List.append_assoc,BoundedSlotDepth.good_pad,ih]

end D5.S3.Geometry.AngularReadouts.CentralTailRecords
