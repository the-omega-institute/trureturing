/- GID: D5/S3/Geometry/AngularReadouts/BookColumnCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BookColumnCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grouping the original six frame variables per leaf gives shared arithmetic wires of linear total size for the native star-first book-graph polynomial. -/
import D5.S3.Geometry.AngularReadouts.BookColumnPackets

namespace D5.S3.Geometry.AngularReadouts.BookColumnCircuit
open BookColumnPackets EdgeBlockPaths BookGraphOrders FreeSlotPolynomial FixedSlotColoring MvPolynomial
set_option autoImplicit false
abbrev Triple := Fin 3 → Name
abbrev Side := Bool × Fin 3
abbrev Column := Side → Name
abbrev Address (k : ℕ) := Fin 3 ⊕ Fin k × Side
abbrev Tape (k : ℕ) := Fin (3*(grouped k).length)
private theorem size_eq (k : ℕ) : 3*(grouped k).length=6*k+3 := by rw [(sizes k).1]; omega

/-- Encode the original physical variable index, with false in the first star and true in the second. -/
def frame (k : ℕ) : Address k → Tape k
  | .inl j => ⟨j.val,by rw [size_eq]; omega⟩
  | .inr (i,false,j) => ⟨3+3*i.val+j.val,by rw [size_eq]; omega⟩
  | .inr (i,true,j) => ⟨3+3*k+3*i.val+j.val,by rw [size_eq]; omega⟩

private theorem bijective (k : ℕ) : Function.Bijective (frame k) := by
  constructor
  · intro a b eq
    have h := congrArg Fin.val eq
    rcases a with a|⟨i,f,j⟩ <;> rcases b with b|⟨u,g,v⟩
    · exact congrArg Sum.inl (Fin.ext h)
    · cases g <;> simp only [frame] at h <;> omega
    · cases f <;> simp only [frame] at h <;> omega
    · cases f <;> cases g <;> simp only [frame] at h
      all_goals first
        | exfalso; omega
        | have x : i=u := Fin.ext (by omega)
          have y : j=v := Fin.ext (by omega)
          simp [x,y]
  · intro i
    have lim := lt_of_lt_of_eq i.isLt (size_eq k)
    by_cases h : i.val<3
    · exact ⟨.inl ⟨i.val,h⟩,Fin.ext rfl⟩
    by_cases lo : i.val<3+3*k
    · let s := i.val-3
      refine ⟨.inr (⟨s/3,by dsimp [s]; omega⟩,false,⟨s%3,Nat.mod_lt _ (by decide)⟩),Fin.ext ?_⟩
      simp only [frame,s]; omega
    · let s := i.val-(3+3*k)
      refine ⟨.inr (⟨s/3,by dsimp [s]; omega⟩,true,⟨s%3,Nat.mod_lt _ (by decide)⟩),Fin.ext ?_⟩
      simp only [frame,s]; omega

private noncomputable def frames (k : ℕ) : Address k ≃ Tape k := Equiv.ofBijective _ (bijective k)
private noncomputable def unpack (k : ℕ) : (Tape k → Name) ≃ Triple × (Fin k → Column) :=
  (((frames k).symm.arrowCongr (Equiv.refl Name)).trans (Equiv.sumArrowEquivProdArrow ..)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry ..))

private def localMask (s : Column) : Mask := fun j =>
  if j<3 then some (s (false,Fin.ofNat 3 j)) else some (s (true,Fin.ofNat 3 (j-3)))
def next (s : Column) (first : Bool) (u : Packet) := advance (localMask s) 0 3 first u

private theorem locality (m : Mask) (l r : ℕ) (s : Column)
    (left : ∀ j : Fin 3, m (l+j.val)=some (s (false,j)))
    (right : ∀ j : Fin 3, m (r+j.val)=some (s (true,j)))
    (first : Bool) (u : Packet) : advance m l r first u=next s first u := by
  have h₁ (x a z : Fin 9) : block m l x a z ↔ block (localMask s) 0 x a z := by
    unfold block
    rw [show m l=_ from left 0,show m (l+1)=_ from left 1,show m (l+2)=_ from left 2]; rfl
  have h₂ (x a z : Fin 9) : block m r x a z ↔ block (localMask s) 3 x a z := by
    unfold block
    rw [show m r=_ from right 0,show m (r+1)=_ from right 1,show m (r+2)=_ from right 2]; rfl
  simp only [next,advance,h₁,h₂]

def reads : (n : ℕ) → (Fin n → Column) → Bool → Packet → Bool
  | 0, _, _, u => decide (∃ q ∈ u, q.2.2=q.2.1)
  | n+1, s, f, u => reads n (fun i => s i.succ) false (next (s 0) f u)

private theorem agrees (m : Mask) (n l r : ℕ) (s : Fin n → Column) (first : Bool) (u : Packet)
    (left : ∀ i j, m (l+3*i.val+j.val)=some (s i (false,j)))
    (right : ∀ i j, m (r+3*i.val+j.val)=some (s i (true,j))) :
    run m n l r first u=reads n s first u := by
  induction n generalizing l r first u with
  | zero => rfl
  | succ n ih =>
    rw [run,reads,locality m l r (s 0) (by simpa using left 0) (by simpa using right 0)]
    apply ih <;> intro i j
    · convert left i.succ j using 2; simp [Nat.mul_succ]; omega
    · convert right i.succ j using 2; simp [Nat.mul_succ]; omega

private theorem physical (k : ℕ) (s : Tape k → Name) :
    accepts (complete s) k=reads k ((unpack k s).2) true (seed (some ((unpack k s).1 2))) := by
  unfold accepts
  have atFrame (p : Address k) : complete s (frame k p).val=some (s (frame k p)) := by
    simp [complete,(frame k p).isLt]
  have initEq := atFrame (.inl 2)
  change complete s 2=some ((unpack k s).1 2) at initEq
  rw [initEq]
  exact agrees _ _ _ _ _ _ _ (fun i j => atFrame (.inr (i,false,j))) (fun i j => atFrame (.inr (i,true,j)))

variable {R : Type} [CommSemiring R]

/-- Each column uses the value of one next-layer wire for the resulting packet. -/
def wires : (n : ℕ) → (Fin n → Column → R) → Bool → Packet → R
  | 0, _, _, u => if ∃ q ∈ u, q.2.2=q.2.1 then 1 else 0
  | n+1, v, f, u => ∑ s : Column, v 0 s * wires n (fun i => v i.succ) false (next s f u)

private theorem expansion (n : ℕ) (v : Fin n → Column → R) (f : Bool) (u : Packet) :
    wires n v f u = ∑ s : Fin n → Column, if reads n s f u then ∏ i, v i (s i) else 0 := by
  induction n generalizing f u with
  | zero => simp [wires,reads]
  | succ n ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Column)).sum_comp,Fintype.sum_prod_type]
    simp only [wires,ih,Finset.mul_sum,reads,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      Fin.prod_univ_succ,mul_ite,mul_zero]

def output (k : ℕ) (v : Tape k → Name → R) : R :=
  ∑ t : Triple, (∏ j, v (frame k (.inl j)) (t j)) *
    wires k (fun i c => ∏ j : Side, v (frame k (.inr (i,j))) (c j)) true (seed (some (t 2)))

theorem polynomial (k : ℕ) :
    output k (fun i s => X (i,s)) = unrestricted (3*(grouped k).length) (compile threeSlot (grouped k)) := by
  classical
  rw [BookColumnPackets.polynomial]
  unfold output
  simp only [expansion,Finset.mul_sum,mul_ite,mul_zero]
  let term (p : Triple × (Fin k → Column)) : MvPolynomial (Tape k × Name) ℚ :=
    if reads k p.2 true (seed (some (p.1 2))) then
      (∏ j, X (frame k (.inl j),p.1 j)) * ∏ i, ∏ j, X (frame k (.inr (i,j)),p.2 i j) else 0
  change (∑ a, ∑ b, term (a,b))=_
  rw [←Fintype.sum_prod_type term]
  symm
  apply Fintype.sum_equiv (unpack k)
  intro s
  unfold term
  rw [physical]
  congr 1
  rw [←(frames k).prod_comp,Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

/-- Binary arithmetic gate budget, allowing a separate six-factor product per transition.
The constant wires 0 and 1 serve all terminal states. -/
def gateBudget (k : ℕ) :=
  2 + 4*Fintype.card Triple + k*(7*Fintype.card Packet*Fintype.card Column)

theorem size (k : ℕ) : gateBudget k = 2+4*36^3+k*(7*2^729*36^6) := by
  simp only [gateBudget,BookColumnPackets.count,Triple,Column,Side,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,FreeSlotPolynomial.names]

end D5.S3.Geometry.AngularReadouts.BookColumnCircuit
