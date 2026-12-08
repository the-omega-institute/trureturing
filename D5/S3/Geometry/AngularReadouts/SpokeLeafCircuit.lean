/- GID: D5/S3/Geometry/AngularReadouts/SpokeLeafCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SpokeLeafCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted chronological tests factor into one arithmetic program per owner, each indexed by a subset of nine residues. -/
import D5.S3.Geometry.AngularReadouts.SpokeLeafPackets

namespace D5.S3.Geometry.AngularReadouts.SpokeLeafCircuit
open SpokeLeafFactors SpokeLeafPackets PartialSlotFeasibility FreeSlotPolynomial EdgeBlockPaths
set_option autoImplicit false
variable {k : ℕ} {R : Type} [CommSemiring R]

def width : Test → ℕ
  | .incoming .. => 2
  | .outgoing .. => 1

def offset : Test → ℕ
  | .incoming i _ | .outgoing i _ => i

abbrev Letters (q : Test) := Fin (width q) → Name

private def put (q : Test) (s : Letters q) : Mask := fun i =>
  if h : i-offset q<width q then some (s ⟨i-offset q,h⟩) else none

def refinePool (q : Test) (s : Letters q) (d : Fin 9) (p : Pool) : Pool :=
  p.filter fun z => allows (put q s) d z q

def weight (v : ℕ → Name → R) (q : Test) (s : Letters q) :=
  ∏ j, v (offset q+j.val) (s j)

def localWires (v : ℕ → Name → R) (d : Fin 9) : List Test → Pool → R
  | [], p => if p.Nonempty then 1 else 0
  | q::qs, p => ∑ s : Letters q, weight v q s * localWires v d qs (refinePool q s d p)

def owned (o : Owner k) (ts : List (Job k)) :=
  (ts.filter fun j => j.1=o).map Prod.snd

def chronological (v : ℕ → Name → R) (d : Fin 9) : List (Job k) → (Owner k → Pool) → R
  | [], pools => ∏ o, if (pools o).Nonempty then 1 else 0
  | (o,q)::ts, pools => ∑ s : Letters q, weight v q s * chronological v d ts
      (Function.update pools o (refinePool q s d (pools o)))

theorem factorize (v : ℕ → Name → R) (d : Fin 9) (ts : List (Job k)) (pools : Owner k → Pool) :
    chronological v d ts pools=∏ o, localWires v d (owned o ts) (pools o) := by
  induction ts generalizing pools with
  | nil => rfl
  | cons j ts ih =>
    obtain ⟨o,q⟩ := j
    let others := ∏ j ∈ Finset.univ.erase o, localWires v d (owned j ts) (pools j)
    have unchanged (j : Owner k) (hj : j ∈ Finset.univ.erase o) : o≠j :=
      Ne.symm (Finset.mem_erase.mp hj).1
    have takeOut (s : Letters q) :
        chronological v d ts (Function.update pools o (refinePool q s d (pools o))) =
        localWires v d (owned o ts) (refinePool q s d (pools o)) * others := by
      rw [ih,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ o)]
      simp only [Function.update_self]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Ne.symm (unchanged j hj))])
    rw [chronological,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ o)]
    have rest : (∏ j ∈ Finset.univ.erase o, localWires v d (owned j ((o,q)::ts)) (pools j))=others :=
      Finset.prod_congr rfl (fun j hj => by simp [owned,unchanged j hj])
    rw [rest,show owned o ((o,q)::ts)=q::owned o ts by simp [owned],localWires,Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [takeOut,mul_assoc]

def length : List (Job k) → ℕ
  | [] => 0
  | (_,q)::ts => width q + length ts

def packed : List (Job k) → ℕ → Prop
  | [], _ => True
  | (_,q)::ts,t => offset q=t ∧ packed ts (t+width q)

theorem scheduled (ss : List (Spoke k)) (t : ℕ) (prev : Owner k) :
    packed (tests ss t prev) t ∧ length (tests ss t prev)=3*ss.length := by
  induction ss generalizing t prev with
  | nil => simp [tests,packed,length]
  | cons s ss ih =>
    obtain ⟨side,i⟩ := s
    obtain ⟨pack,len⟩ := ih (t+3) (some i)
    exact ⟨⟨rfl,rfl,pack⟩,by simp [tests,length,width,len]; omega⟩

private theorem localMask (q : Test) (s : Letters q) (m : Mask)
    (same : ∀ j, m (offset q+j.val)=some (s j)) (d z : Fin 9) :
    allows (put q s) d z q ↔ allows m d z q := by
  cases q with
  | incoming t side =>
    have first : m t=some (s ⟨0,by simp [width]⟩) := same ⟨0,by simp [width]⟩
    have second : m (t+1)=some (s ⟨1,by simp [width]⟩) := same ⟨1,by simp [width]⟩
    simp [allows,put,offset,width,first,second]
  | outgoing t side =>
    have last : m t=some (s ⟨0,by simp [width]⟩) := same ⟨0,by simp [width]⟩
    simp [allows,put,offset,width,last]

private def follow (d : Fin 9) : (ts : List (Job k)) → (Fin (length ts) → Name) → (Owner k → Pool) → Bool
  | [], _, pools => decide (∀ o, (pools o).Nonempty)
  | (o,q)::ts, s, pools =>
    follow d ts (fun i => s (Fin.natAdd (width q) i)) (Function.update pools o
      (refinePool q (fun j => s (Fin.castAdd (length ts) j)) d (pools o)))

private theorem nativeFollow (d : Fin 9) (ts : List (Job k)) (t : ℕ) (pack : packed ts t)
    (s : Fin (length ts) → Name) (m : Mask) (same : ∀ i, m (t+i.val)=some (s i)) (pools : Owner k → Pool) :
    follow d ts s pools=decide (∀ o, (sweep m d ts pools o).Nonempty) := by
  induction ts generalizing t pools with
  | nil => rfl
  | cons j ts ih =>
    obtain ⟨o,q⟩ := j
    obtain ⟨off,kpack⟩ := pack
    rw [follow,sweep,ih (t+width q) kpack _ (fun i => by simpa [Nat.add_assoc] using same (Fin.natAdd (width q) i))]
    have eq : refinePool q (fun j => s (Fin.castAdd (length ts) j)) d (pools o)=
        (pools o).filter fun z => allows m d z q := by
      ext z
      simp only [refinePool,Finset.mem_filter]
      exact and_congr_right' (localMask q _ m (fun j => by rw [off]; exact same (Fin.castAdd (length ts) j)) d z)
    rw [eq]

private theorem expansion (v : ℕ → Name → R) (d : Fin 9) (ts : List (Job k)) (t : ℕ)
    (pack : packed ts t) (pools : Owner k → Pool) :
    chronological v d ts pools = ∑ s : Fin (length ts) → Name,
      if follow d ts s pools then ∏ i, v (t+i.val) (s i) else 0 := by
  classical
  induction ts generalizing t pools with
  | nil =>
    have base : (∏ o, if (pools o).Nonempty then (1:R) else 0) =
        if ∀ o, (pools o).Nonempty then 1 else 0 := Fintype.prod_boole
    change _ = ∑ s : Fin 0 → Name, if decide (∀ o, (pools o).Nonempty) then ∏ i : Fin 0, v (t+i.val) (s i) else 0
    simpa [chronological] using base
  | cons j ts ih =>
    obtain ⟨o,q⟩ := j
    obtain ⟨off,kpack⟩ := pack
    change _ = ∑ s : Fin (width q+length ts) → Name, _
    rw [←(Fin.appendEquiv (width q) (length ts)).sum_comp,Fintype.sum_prod_type]
    simp only [chronological,ih (t+width q) kpack,weight,off,Finset.mul_sum,mul_ite,mul_zero,
      Fin.appendEquiv_apply,follow,Fin.append_left,Fin.append_right]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    congr 1
    change _ = ∏ i : Fin (width q+length ts), v (t+i.val) (Fin.append a b i)
    rw [Fin.prod_univ_add]
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,Nat.add_assoc]

/-- The only common input to the local factors is the anchor difference selected by the third frame. -/
def output (ss : List (Spoke k)) (v : ℕ → Name → R) : R :=
  ∑ head : Fin 3 → Name, (∏ j, v j.val (head j)) *
    ∏ o : Owner k, localWires v (delta (head 2)) (owned o (tests ss 3 none)) (start (delta (head 2)) o)

private theorem sum_words (ss : List (Spoke k)) (v : ℕ → Name → R) (n : ℕ)
    (len : n=3+length (tests ss 3 none)) :
    output ss v = ∑ s : Fin n → Name, if accepts ss (BookColumnPackets.complete s) then
      ∏ i, v i.val (s i) else 0 := by
  subst n
  let ts := tests ss 3 none
  have pack : packed ts 3 := (scheduled ss 3 none).1
  change _ = ∑ s : Fin (3+length ts) → Name, _
  rw [←(Fin.appendEquiv 3 (length ts)).sum_comp,Fintype.sum_prod_type]
  unfold output
  apply Finset.sum_congr rfl
  intro head _
  rw [←factorize,expansion _ _ _ 3 pack,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tail _
  let w := Fin.append head tail
  let m := BookColumnPackets.complete w
  have headEq : m 2=some (head 2) := by
    have h : m (Fin.castAdd (length ts) (2 : Fin 3)).val=some (head 2) := by
      simp only [m,w,BookColumnPackets.complete,dite_eq_left (Fin.isLt _)]
      exact congrArg some (Fin.append_left ..)
    exact h
  have rest (i : Fin (length ts)) : m (3+i.val)=some (tail i) := by
    have h : m (Fin.natAdd 3 i).val=some (tail i) := by
      simp only [m,w,BookColumnPackets.complete,dite_eq_left (Fin.isLt _)]
      exact congrArg some (Fin.append_right ..)
    exact h
  have accepted : follow (delta (head 2)) ts tail (start (delta (head 2))) = accepts ss m := by
    rw [accepts,headEq,nativeFollow _ _ 3 pack _ m rest]
    rfl
  rw [mul_ite,mul_zero,accepted]
  change (if accepts ss m then _ else 0)=(if accepts ss m then _ else 0)
  congr 1
  rw [Fin.prod_univ_add]
  simp only [ts,Fin.val_castAdd,Fin.val_natAdd,Fin.appendEquiv_apply,Fin.append_left,Fin.append_right]

/-- Original rational polynomial with the original physical variable at every read. -/
theorem polynomial (ss : List (Spoke k)) :
    let n := 3*(edges ss).length
    output ss (fun j x => if h : j<n then MvPolynomial.X (⟨j,h⟩,x) else 0) =
      unrestricted n (FixedSlotColoring.compile FixedSlotColoring.threeSlot (edges ss)) := by
  dsimp only
  rw [SpokeLeafPackets.polynomial]
  have len : 3*(edges ss).length=3+length (tests ss 3 none) := by
    rw [(scheduled ss 3 none).2]
    simp [edges]; omega
  simpa only [dite_eq_left (Fin.isLt _)] using
    sum_words ss (R:=MvPolynomial (Fin (3*(edges ss).length) × Name) ℚ)
      (fun j x => if h : j<3*(edges ss).length then MvPolynomial.X (⟨j,h⟩,x) else 0) _ len

/-- The first two visible frames have arbitrary names independent of the anchor choice. -/
theorem head_split (ss : List (Spoke k)) (v : ℕ → Name → R) :
    output ss v = (∑ a, v 0 a) * (∑ b, v 1 b) * ∑ c, v 2 c *
      ∏ o : Owner k, localWires v (delta c) (owned o (tests ss 3 none)) (start (delta c) o) := by
  let tail := fun c => ∏ o : Owner k,
    localWires v (delta c) (owned o (tests ss 3 none)) (start (delta c) o)
  let term := fun a b c => v 0 a * v 1 b * v 2 c * tail c
  change (∑ head : Fin 3 → Name, (∏ j, v j.val (head j)) * tail (head 2))=_
  have headTerms (h : Fin 3 → Name) :
      (∏ j, v j.val (h j)) * tail (h 2)=term (h 0) (h 1) (h 2) := by
    simp [term,Fin.prod_univ_succ,mul_assoc]
  simp_rw [headTerms]
  have split {n : ℕ} (f : (Fin (n+1) → Name) → R) :
      ∑ h, f h=∑ a, ∑ s : Fin n → Name, f (Fin.cons a s) := by
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Name)).sum_comp,Fintype.sum_prod_type]
    rfl
  rw [split]
  apply Eq.trans (Finset.sum_congr rfl (fun _ _ => split _))
  apply Eq.trans (Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => split _)))
  have third (a b c : Name) (s : Fin 0 → Name) :
      Fin.cons (α:=fun _ : Fin 3 => Name) a (Fin.cons b (Fin.cons c s)) (2 : Fin 3)=c := rfl
  calc
    _ = ∑ a, ∑ b, ∑ c, v 0 a * (v 1 b * (v 2 c * tail c)) := by simp [term,third,mul_assoc]
    _ = _ := by
      change _ = (∑ a, v 0 a) * (∑ b, v 1 b) * ∑ c, v 2 c * tail c
      rw [mul_assoc,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum,Finset.mul_sum]

private def cost (q : Test) := Fintype.card Pool * (width q+1) * Fintype.card (Letters q)

private theorem charge (ts : List (Job k)) :
    (∑ o : Owner k, ((owned o ts).map cost).sum)=(ts.map fun j => cost j.2).sum := by
  induction ts with
  | nil => simp [owned]
  | cons j ts ih =>
    obtain ⟨o,q⟩ := j
    have take (i : Owner k) : ((owned i ((o,q)::ts)).map cost).sum =
        (if i=o then cost q else 0)+((owned i ts).map cost).sum := by
      by_cases eq : i=o
      · subst i; simp [owned]
      · simp [owned,eq,Ne.symm eq]
    simp only [take,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,ih,List.map_cons,List.sum_cons]

/-- Budget for binary gates with separate local wires for each of the 36 third-frame names.
Two constant terminals and 74 head gates cover the two initial sums and their final products. -/
def gateBudget (ss : List (Spoke k)) :=
  76 + 36*(k+2+∑ o : Owner k, ((owned o (tests ss 3 none)).map cost).sum)

theorem size (ss : List (Spoke k)) :
    gateBudget ss=76+36*(k+2+ss.length*(512*3*36^2+512*2*36)) := by
  have letters (q : Test) : Fintype.card (Letters q)=36^(width q) := by
    change Fintype.card (Fin (width q) → Name)=_
    rw [Fintype.card_fun,FreeSlotPolynomial.names,Fintype.card_fin]
  unfold gateBudget
  rw [charge]
  suffices total : ∀ (t : ℕ) (prev : Owner k),
      ((tests ss t prev).map fun j => cost j.2).sum=ss.length*(512*3*36^2+512*2*36) from by rw [total]
  induction ss with
  | nil => simp [tests]
  | cons s ss ih =>
    obtain ⟨side,i⟩ := s
    intro t prev
    simp only [tests,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,one_mul]
    simp only [cost,letters,width,state_count]
    omega

end D5.S3.Geometry.AngularReadouts.SpokeLeafCircuit
