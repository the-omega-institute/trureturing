/- GID: D5/S3/Geometry/AngularReadouts/MixedStarParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/MixedStarParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One named spoke per occurring leaf restricts its residue to two signs. Each connector then becomes an allowed parity of two signs. -/
import D5.S3.Geometry.AngularReadouts.MixedStarGaps

namespace D5.S3.Geometry.AngularReadouts.MixedStarParity
open MixedStarGaps EdgeBlockPaths PartialSlotFeasibility FreeSlotPolynomial FixedSlotColoring
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

/-- Use the first named spoke of each leaf; unpinned connectors need no special treatment. -/
def pin (m : Mask) : List (Spoke V) → ℕ → V → Option Name
  | [], _, _ => none
  | e::es,t,v => if e.2=v then (m (t+2)).or (pin m es (t+3) v) else pin m es (t+3) v

private theorem pin_ok (m : Mask) (c : V → Fin 9) (ss : List (Spoke V)) (t : ℕ)
    (prev : Option (Option V)) (ok : ∀ q ∈ checks m ss t prev, passes c q) (v : V) (s : Name)
    (found : pin m ss t v=some s) : step (some s) (c v) := by
  induction ss generalizing t prev with
  | nil => simp [pin] at found
  | cons e es ih =>
    have split : passes c ⟨none,some e.2,.one (m (t+2))⟩ ∧
        ∀ q ∈ checks m es (t+3) (some (ends e).2), passes c q := by
      cases prev with
      | none => exact List.forall_mem_cons.mp ok
      | some p => exact List.forall_mem_cons.mp (List.forall_mem_cons.mp ok).2
    by_cases eq : e.2=v
    · cases name : m (t+2) with
      | none => exact ih _ _ split.2 (by simpa [pin,eq,name] using found)
      | some a =>
        have hit : a=s := by simpa [pin,eq,name] using found
        simpa [passes,value,allows,eq,name,hit] using split.1
    · exact ih _ _ split.2 (by simpa [pin,eq] using found)

omit [DecidableEq V] in
private theorem vertices (m : Mask) (ss : List (Spoke V)) (t : ℕ) (prev : Option (Option V)) (q : Check V)
    (hq : q ∈ checks m ss t prev) (v : V) (hit : q.src=some v ∨ q.dst=some v) :
    prev=some (some v) ∨ v ∈ ss.map Prod.snd := by
  have endLeaf (e : Spoke V) (eq : (ends e).1=some v ∨ (ends e).2=some v) : v=e.2 := by
    obtain ⟨side,i⟩ := e
    cases side <;> simpa [ends,eq_comm] using eq
  induction ss generalizing prev t with
  | nil => simp [checks] at hq
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons]
    have base (eq : q=⟨none,some e.2,.one (m (t+2))⟩) : v=e.2 := by subst q; simpa [eq_comm] using hit
    have tail (h : q ∈ checks m es (t+3) (some (ends e).2)) : v=e.2 ∨ v ∈ es.map Prod.snd := by
      rcases ih _ _ h with ep|rest
      · exact Or.inl (endLeaf e (Or.inr (Option.some.inj ep)))
      · exact Or.inr rest
    cases prev with
    | none =>
      rcases List.mem_cons.mp hq with eq|h
      · exact Or.inr (Or.inl (base eq))
      · exact Or.inr (tail h)
    | some p =>
      rcases List.mem_cons.mp hq with eq|h
      · subst q
        rcases hit with left|right
        · exact Or.inl (congrArg some left)
        · exact Or.inr (Or.inl (endLeaf e (Or.inl right)))
      · rcases List.mem_cons.mp h with eq|h
        · exact Or.inr (Or.inl (base eq))
        · exact Or.inr (tail h)

def covered (m : Mask) (ss : List (Spoke V)) :=
  ∀ v ∈ ss.map Prod.snd, (pin m ss 0 v).isSome=true

def radius (m : Mask) (ss : List (Spoke V)) (v : V) : Fin 9 :=
  ((pin m ss 0 v).map delta).getD 0

def signed (r : Fin 9) (b : Bool) := if b then -r else r

structure Parity (V : Type) where
  src : Option V
  dst : Option V
  equalOK : Bool
  oppositeOK : Bool

def reduce (r : V → Fin 9) (q : Check V) : Parity V :=
  ⟨q.src,q.dst,decide (allows q.gap (value r q.dst-value r q.src)),
    decide (allows q.gap (-value r q.dst-value r q.src))⟩

def bit (f : V → Bool) (v : Option V) := v.elim false f
def holds (f : V → Bool) (p : Parity V) :=
  (if bit f p.src=bit f p.dst then p.equalOK else p.oppositeOK)=true

omit [DecidableEq V] in
private theorem readSign (r : V → Fin 9) (f : V → Bool) (q : Check V) :
    passes (fun v => signed (r v) (f v)) q ↔ holds f (reduce r q) := by
  have atEnd (o : Option V) : value (fun v => signed (r v) (f v)) o=signed (value r o) (bit f o) := by
    cases o <;> rfl
  simp only [passes,atEnd,holds,reduce]
  have classify (g : Gap) (x y : Fin 9) (a b : Bool) :
      allows g (signed y b-signed x a) ↔
      (if a=b then decide (allows g (y-x)) else decide (allows g (-y-x)))=true := by
    cases a <;> cases b <;> simp [signed]
    · rw [show y+x= -(-y-x) by abel,sign]
    · rw [show -y+x= -(y-x) by abel,sign]
  exact classify ..

theorem reduction (m : Mask) (ss : List (Spoke V)) (h : covered m ss) :
    feasible (n:=3*(ss.map ends).length) (fun j => m j.val) (compile threeSlot (ss.map ends)) ↔
      ∃ f : V → Bool, ∀ p ∈ (checks m ss 0 none).map (reduce (radius m ss)), holds f p := by
  rw [MixedStarGaps.native]
  simp only [List.forall_mem_map,←readSign]
  constructor
  · rintro ⟨c,ok⟩
    let r := radius m ss
    let f (v : V) := decide (c v≠r v)
    have agree (v : V) (mem : v ∈ ss.map Prod.snd) : signed (r v) (f v)=c v := by
      obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (h v mem)
      have rr : r v=delta s := by simp [r,radius,hs]
      have choices := pin_ok m c ss 0 none ok v s hs
      rcases choices with hp|hn
      · simp [signed,f,rr,hp]
      · by_cases same : c v=r v
        · simp [signed,f,same]
        · rw [show f v=true from decide_eq_true same]; simpa only [signed,ite_true,rr] using hn.symm
    refine ⟨f,fun q hq => ?_⟩
    have eq (o : Option V) (which : o=q.src ∨ o=q.dst) :
        value (fun v => signed (r v) (f v)) o=value c o := by
      cases o with
      | none => rfl
      | some v =>
        have mem := vertices m ss 0 none q hq v (which.imp Eq.symm Eq.symm)
        exact agree v (mem.resolve_left (by simp))
    change allows q.gap (value (fun v => signed (r v) (f v)) q.dst-value (fun v => signed (r v) (f v)) q.src)
    rw [eq q.src (Or.inl rfl),eq q.dst (Or.inr rfl)]; exact ok q hq
  · exact fun ⟨f,ok⟩ => ⟨_,ok⟩

theorem complete_covered (m : Mask) (ss : List (Spoke V)) (t : ℕ)
    (all : ∀ j, (m (t+3*j+2)).isSome=true) :
    ∀ v ∈ ss.map Prod.snd, (pin m ss t v).isSome=true := by
  induction ss generalizing t with
  | nil => simp
  | cons e es ih =>
    intro v mem
    have tail (j : ℕ) : (m (t+3+3*j+2)).isSome=true := by
      rw [show t+3+3*j+2=t+3*(j+1)+2 by omega]; exact all (j+1)
    by_cases eq : e.2=v
    · obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (all 0)
      simp only [Nat.mul_zero,Nat.add_zero] at hs
      simp [pin,eq,hs]
    · exact (by simpa [pin,eq] using ih (t+3) tail v (List.mem_cons.mp mem |>.resolve_left (Ne.symm eq)))

end D5.S3.Geometry.AngularReadouts.MixedStarParity
