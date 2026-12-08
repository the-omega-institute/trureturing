/- GID: D5/S3/Geometry/AngularReadouts/SectionRaySeeds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRaySeeds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each residual ray has a computable shortest word or is impossible at every depth. Enumerating a transverse rectangle bounds the parameter independently of the long axis and depth. -/
import D5.S3.Geometry.AngularReadouts.WidthTwoRays

namespace D5.S3.Geometry.AngularReadouts.SectionRaySeeds
open BlueprintRayAddress ProjectiveRayTerminal CanonicalRayTerminal QuotientRayWalk WidthTwoRays
set_option autoImplicit false

private def rank (M : ℕ) (p : Ray) := mass p*(M+1)+(M-spread p)

private theorem descends (M : ℕ) {p q : Ray} (pos : positive p) (bound : mass p≤M)
    (off : ¬balanced p) {d : Fin 4} (step : peel p=some (d,q)) :
    mass q≤M ∧ rank M q < rank M p := by
  by_cases center : d=0
  · subst d
    obtain ⟨same,twice⟩ := central_change _ _ step
    have nz := (zero_spread _ pos).not.mpr off
    have small := spread_le q
    simp only [rank,same,twice]
    omega
  · have changeMass := corner_mass _ _ d step center
    obtain ⟨_,y,z⟩ := peel_positive _ _ d step
    have shrink : mass q+1 ≤ mass p := by omega
    have separated := Nat.mul_le_mul_right (M+1) shrink
    rw [Nat.add_mul,one_mul] at separated
    unfold rank
    omega

private def shortest : ℕ → Ray → Option Word
  | 0,p => if balanced p then some [] else none
  | t+1,p => if balanced p then some [] else do
      let (d,q) ← peel p
      (shortest t q).map (d::·)

private theorem shortest_length {p : Ray} {t : ℕ} {w : Word} (ok : shortest t p=some w) :
    w.length≤t := by
  induction t generalizing p w with
  | zero => simp only [shortest] at ok; split at ok <;> cases ok; rfl
  | succ t ih =>
    simp only [shortest] at ok
    split at ok
    · cases ok; simp
    · cases step : peel p with
      | none => simp [step] at ok
      | some pair =>
        obtain ⟨d,q⟩ := pair
        rw [step] at ok
        change (shortest t q).map (d::·)=some w at ok
        rw [Option.map_eq_some_iff] at ok
        obtain ⟨s,hit,rfl⟩ := ok
        exact Nat.succ_le_succ (ih hit)

private theorem shortest_correct (t M : ℕ) (p : Ray) (pos : positive p) (bound : mass p≤M)
    (enough : rank M p≤t) (n : ℕ) : observe n p=(shortest t p).bind (pad n) := by
  by_cases bal : balanced p
  · have endWord := BinaryDepthReader.diagonal_walk n p bal
    cases t <;> simp [observe,endWord,bal,shortest,pad]
  · induction t generalizing p n with
    | zero =>
      have m : 0 < mass p := by have := pos.1; unfold mass; omega
      have posRank : 0 < mass p*(M+1) := Nat.mul_pos m (by omega)
      unfold rank at enough
      omega
    | succ t ih =>
      simp only [shortest,ite_eq_right bal]
      cases step : peel p with
      | none => cases n <;> simp [observe,walk,step,bal]
      | some pair =>
        obtain ⟨d,q⟩ := pair
        obtain ⟨lim,lt⟩ := descends M pos bound bal step
        have point (k : ℕ) : observe k q=(shortest t q).bind (pad k) := by
          by_cases done_ : balanced q
          · have stop : shortest t q=some [] := by cases t <;> simp [shortest,done_]
            simp [observe,BinaryDepthReader.diagonal_walk _ _ done_,done_,stop,pad]
          · exact ih q (peel_positive _ _ d step) lim (by omega) k done_
        cases n with
        | zero => cases h : shortest t q <;> simp [observe,walk,bal,h,pad]
        | succ n =>
          rw [UnitWidthRay.nextRead,step]
          cases h : shortest t q with
          | none => simp [point,h]
          | some s =>
            by_cases fit : s.length≤n <;> simp [point,h,pad,fit]

def fuel (M : ℕ) := M*(M+1)+M

def seed (p : Ray) := if content p=1 then shortest (fuel (mass p)) p else none

theorem exact_read (p : Ray) (pos : positive p) (n : ℕ) :
    primitiveRead n p=(seed p).bind (pad n) := by
  have bound : rank (mass p) p≤fuel (mass p) := by unfold rank fuel; omega
  by_cases one : content p=1 <;> simp [primitiveRead,seed,one,shortest_correct _ _ p pos le_rfl bound n]

theorem length_bound {p : Ray} {w : Word} (ok : seed p=some w) : w.length≤fuel (mass p) := by
  unfold seed at ok
  split at ok
  · exact shortest_length ok
  · contradiction

/-- Enumerate positive residuals with x at most y+z. -/
def residuals (Y Z : ℕ) : List Ray := (List.range Y).flatMap fun y => (List.range Z).flatMap fun z =>
  (List.range (y+z+2)).map fun x => (x+1,y+1,z+1)

theorem in_section (Y Z : ℕ) (q : Ray) : q∈residuals Y Z ↔
    positive q ∧ q.1≤q.2.1+q.2.2 ∧ q.2.1≤Y ∧ q.2.2≤Z := by
  obtain ⟨x,y,z⟩ := q
  simp only [residuals,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,positive]
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl⟩
    omega
  · rintro ⟨⟨_,_,_⟩,_,_,_⟩
    exact ⟨y-1,by omega,z-1,by omega,x-1,by omega,by omega,by omega,by omega⟩

/-- The leading run and residual are uniquely recoverable, also for weighted sums. -/
theorem recover {Y Z : ℕ} {q : Ray} (hq : q∈residuals Y Z) (s : ℕ) :
    ones (extend s q)=s ∧ remainder (extend s q)=q := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨⟨hx,hy,hz⟩,bx,_,_⟩ := (in_section ..).mp hq
  change 0<x at hx
  change 0<y at hy
  change x≤y+z at bx
  have sub : x+s*(y+z)-1=(x-1)+s*(y+z) := by omega
  have lo : x-1<y+z := by omega
  simp only [extend,ones,remainder,sub,Nat.add_mul_div_right _ _ (by omega : 0<y+z),
    Nat.div_eq_of_lt lo,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lo,Prod.mk.injEq,and_true]
  exact ⟨trivial,Nat.sub_add_cancel hx⟩

theorem bounded {Y Z : ℕ} {q : Ray} (hq : q∈residuals Y Z) : mass q≤2*(Y+Z) := by
  obtain ⟨_,x,y,z⟩ := (in_section ..).mp hq
  unfold mass
  omega

open SparseSlotOrientations SparsePinnedRay IntervalTape in
theorem verified_seed {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) {X Y Z : ℕ}
    {p : Ray} (box : p≤((X,Y,Z) : Ray)) (yes : verify ps ws c p=true) :
    remainder p∈residuals Y Z ∧ ∃ w, seed (remainder p)=some w ∧
      ones p+w.length≤3*n ∧ extend (ones p) (remainder p)=p := by
  obtain ⟨ks,rd,_,_⟩ := (verify_iff ..).mp yes
  have eq := ((primitive_iff ..).mp rd).2
  have pos : positive p := eq ▸ primitive_positive _ (encode_positive _)
  let q := remainder p
  let s := ones p
  have back : extend s q=p := decomposition p pos
  obtain ⟨good,bx⟩ := residual p pos
  have member : q∈residuals Y Z := (in_section ..).mpr ⟨good,bx,box.2⟩
  rw [←back,translate q good] at rd
  split at rd <;> try contradiction
  rw [exact_read q good] at rd
  cases se : seed q with
  | none => simp [se] at rd
  | some w =>
    have bound : w.length≤3*n-s := by by_contra h; simp [se,pad,h] at rd
    exact ⟨member,w,rfl,by omega,back⟩

open SparseSlotOrientations SparsePinnedRay BoxWitnessSearch IntervalTape in
theorem rectangle {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) (X Y Z : ℕ) :
    rectangular ps ws c (X,Y,Z)=true ↔ ∃ q∈residuals Y Z, ∃ w : Word, seed q=some w ∧ ∃ s : ℕ,
      s+w.length≤3*n ∧ (extend s q).1≤X ∧ verify ps ws c (extend s q)=true := by
  rw [accepts]
  constructor
  · rintro ⟨p,box,yes⟩
    obtain ⟨member,w,se,fit,back⟩ := verified_seed ps ws c box yes
    exact ⟨_,member,w,se,_,fit,by rw [back]; exact box.1,by rw [back]; exact yes⟩
  · rintro ⟨q,hq,w,_,s,_,le,yes⟩
    exact ⟨_,⟨le,((in_section ..).mp hq).2.2⟩,yes⟩

end D5.S3.Geometry.AngularReadouts.SectionRaySeeds
