/- GID: D5/S3/Geometry/AngularReadouts/CliqueVisibleProbe
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CliqueVisibleProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a star-first clique with k further vertices, five visible probe values per vertex give an identity minor of order five to the k and a rational ordered-program width lower bound. -/
import D5.S3.Geometry.AngularReadouts.CliqueConnectorWidth
import D5.S3.Geometry.AngularReadouts.OrderedSlotProgram

namespace D5.S3.Geometry.AngularReadouts.CliqueVisibleProbe
open FixedSlotColoring ThreeColorConnectorCut FreeSlotPrefixSum FreeSlotPolynomial PartialSlotFeasibility
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

def probe (a b : Fin 5) : Name :=
  ⟨(0,⟨max a.val b.val - min a.val b.val,by have := a.isLt; have := b.isLt; omega⟩),Fin.zero_le _⟩

private def residue (a : Fin 5) : Fin 9 := 1+Fin.ofNat 9 a.val

private theorem signed : ∀ a b : Fin 5, step (some (probe a b)) (residue b-residue a) := by
  unfold step
  decide

theorem distinguish : ∀ a b : Fin 5, ∀ d : Fin 9,
    step (some (probe 0 a)) d → step (some (probe 0 b)) d → a=b := by
  unfold step
  decide

theorem anchored : ∀ x y : Fin 9, step (some (probe 0 0)) (y-x) → y=x := by
  unfold step
  decide

/-- At unmarked prefix positions the witness returns to relative label zero. -/
def level (es : List (V × V)) (f : V → Fin 5) (j : ℕ) : Fin 5 := ((site es j).map f).getD 0

def word (es : List (V × V)) (f : V → Fin 5) (i : ℕ) :=
  probe (level es f i) (level es f (i+1))

private theorem tie {n : ℕ} (p : Path n) (i j : ℕ) :
    endpoint p ⟨min i j,max i j,0⟩ ↔ p (cut n i)=p (cut n j) := by
  have cancel : ∀ x y : Fin 9, 1+y-x=1 ↔ x=y := by decide
  rcases le_total i j with h|h
  · simp [endpoint,Nat.min_eq_left h,Nat.max_eq_right h,Nat.max_eq_left h,IntervalRayColoring.obs,cancel]
  · simp [endpoint,Nat.min_eq_right h,Nat.max_eq_left h,IntervalRayColoring.obs,cancel,eq_comm]

private theorem ties {n : ℕ} (es : List (V × V)) (p : Path n) :
    (∀ w ∈ compile threeSlot es, endpoint p w) ↔
      ∃ c : V → Fin 9, ∀ v i, (v,i) ∈ schedule 0 es → p (cut n i)=c v := by
  rw [three_windows]
  simp only [List.forall_mem_map,tie]
  constructor
  · intro h
    exact ⟨fun v => p (cut n (anchor v (schedule 0 es))),fun v i hm => h (v,i) hm⟩
  · rintro ⟨c,h⟩ ⟨v,i⟩ hm
    exact (h _ _ hm).trans (h _ _ (anchor_mem _ hm)).symm

theorem word_feasible (es : List (V × V)) (f : V → Fin 5) :
    feasible (n:=3*es.length) (fun i => some (word es f i.val)) (compile threeSlot es) := by
  apply (paths ..).mpr
  let p : Path (3*es.length) := fun i => residue (level es f i.val)
  refine ⟨p,?_,(ties es p).mpr ⟨fun v => residue (f v),?_⟩,fun i => signed ..⟩
  · simp [p,level,site_zero,residue]
  · intro v i hi
    have bound := ThreeColorConnectorCut.mark_limit es hi
    simp [p,cut,Nat.min_eq_left bound,level,site_mark es hi]

def edgeFrame (es : List (V × V)) (j : Fin es.length) : Fin (3*es.length) :=
  ⟨3*j.val+2,by have := j.isLt; omega⟩

omit [DecidableEq V] in
theorem word_edge (es : List (V × V)) (f : V → Fin 5) (j : Fin es.length) :
    word es f (edgeFrame es j).val = probe (f es[j.val].1) (f es[j.val].2) := by
  obtain ⟨u,v⟩ := edge_sites es j.isLt
  simp [word,edgeFrame,level,site_mark es u,site_mark es v]

/-- Every feasible word admits one common residue for all occurrences of each vertex. -/
theorem edge_observations (es : List (V × V)) (m : Fin (3*es.length) → Option Name)
    (ok : feasible m (compile threeSlot es)) :
    ∃ c : V → Fin 9, ∀ j : Fin es.length,
      step (m (edgeFrame es j)) (c es[j.val].2-c es[j.val].1) := by
  obtain ⟨p,_,hw,hs⟩ := (paths ..).mp ok
  obtain ⟨c,hc⟩ := (ties es p).mp hw
  refine ⟨c,fun j => ?_⟩
  obtain ⟨u,v⟩ := edge_sites es j.isLt
  have lo : 3*j.val+2≤3*es.length := by have := j.isLt; omega
  have hi : 3*j.val+3≤3*es.length := by have := j.isLt; omega
  rw [←hc _ _ u,←hc _ _ v]
  convert hs (edgeFrame es j) using 2 <;> apply congrArg p <;> apply Fin.ext <;>
    simp [cut,edgeFrame,Nat.min_eq_left lo,Nat.min_eq_left hi]

/-- A cut which reads the first star before the second one distinguishes all label vectors. -/
theorem splice {I : Type} (es : List (V × V)) (t : ℕ) (a b : V) (leaf : I → V)
    (label : (I → Fin 5) → V → Fin 5)
    (base : ∀ x, label x a=0 ∧ label x b=0)
    (coord : ∀ x i, label x (leaf i)=x i)
    (link : ∃ j : Fin es.length, es[j.val]=(a,b) ∧ (edgeFrame es j).val<t)
    (left : ∀ i, ∃ j : Fin es.length, es[j.val]=(a,leaf i) ∧ (edgeFrame es j).val<t)
    (right : ∀ i, ∃ j : Fin es.length, es[j.val]=(b,leaf i) ∧ t≤(edgeFrame es j).val)
    (x y : I → Fin 5) :
    feasible (n:=3*es.length) (fun k => some (if k.val<t then word es (label x) k.val
      else word es (label y) k.val)) (compile threeSlot es) ↔ x=y := by
  constructor
  · intro ok
    obtain ⟨c,hc⟩ := edge_observations es _ ok
    have lhs {u v : V} (hit : ∃ j : Fin es.length, es[j.val]=(u,v) ∧ (edgeFrame es j).val<t) :
        step (some (probe (label x u) (label x v))) (c v-c u) := by
      obtain ⟨j,he,ht⟩ := hit
      simpa only [ite_eq_left ht,word_edge,he] using hc j
    have rhs {u v : V} (hit : ∃ j : Fin es.length, es[j.val]=(u,v) ∧ t≤(edgeFrame es j).val) :
        step (some (probe (label y u) (label y v))) (c v-c u) := by
      obtain ⟨j,he,ht⟩ := hit
      simpa only [ite_eq_right (Nat.not_lt.mpr ht),word_edge,he] using hc j
    have eq : c b=c a := anchored _ _ (by simpa only [(base x).1,(base x).2] using lhs link)
    funext i
    apply distinguish _ _ (c (leaf i)-c a)
    · simpa only [(base x).1,coord] using lhs (left i)
    · simpa only [(base y).2,coord,eq] using rhs (right i)
  · rintro rfl
    simpa only [ite_self] using word_feasible es (label x)

/-- Sampling one row and column per code turns the splice test into the identity matrix. -/
theorem rank_of_splice {k t r d : ℕ} (es : List (V × V))
    (len : t+r=3*es.length) (labels : (Fin k → Fin 5) → V → Fin 5)
    (detect : ∀ x y : Fin k → Fin 5,
      feasible (n:=3*es.length) (fun j => some (if j.val<t then word es (labels x) j.val
        else word es (labels y) j.val)) (compile threeSlot es) ↔ x=y)
    (fac : SlotCutFactors.Separated t r d (compile threeSlot es)) : 5^k ≤ d := by
  classical
  let left := fun (x : Fin k → Fin 5) (i : Fin t) => word es (labels x) i.val
  let right := fun (y : Fin k → Fin 5) (i : Fin r) => word es (labels y) (t+i.val)
  have glue (x y : Fin k → Fin 5) : Fin.append (left x) (right y) =
      fun j : Fin (t+r) => if j.val<t then word es (labels x) j.val else word es (labels y) j.val := by
    funext j
    induction j using Fin.addCases with
    | left i => simp [left,i.isLt]
    | right i => simp [right]
  have bound := SlotCutFactors.sample (compile threeSlot es) left right
    (1 : Matrix (Fin k → Fin 5) (Fin k → Fin 5) ℚ) (fun x y => by
      rw [glue,Matrix.one_apply]
      have ok : feasible (n:=t+r) (fun j => some (if j.val<t then word es (labels x) j.val
          else word es (labels y) j.val)) (compile threeSlot es) ↔ x=y := by
        rw [len]
        exact detect x y
      simp only [ok]) fac
  simpa only [Matrix.rank_one,Fintype.card_fun,Fintype.card_fin] using bound

def assign {k : ℕ} (x : Fin k → Fin 5) : Fin (k+2) → Fin 5 :=
  Fin.cases 0 (Fin.cases 0 x)

/-- Two ordered stars suffice, even when other edges of the clique are omitted. -/
theorem split_stars {k : ℕ} (l r : List (Fin (k+2) × Fin (k+2)))
    (link : (0,(0 : Fin (k+1)).succ) ∈ l)
    (left : ∀ i : Fin k, (0,i.succ.succ) ∈ l)
    (right : ∀ i : Fin k, ((0 : Fin (k+1)).succ,i.succ.succ) ∈ r)
    (x y : Fin k → Fin 5) :
    feasible (n:=3*(l++r).length) (fun j => some (if j.val<3*l.length+1
      then word (l++r) (assign x) j.val else word (l++r) (assign y) j.val))
      (compile threeSlot (l++r)) ↔ x=y := by
  have before {e : Fin (k+2) × Fin (k+2)} (mem : e ∈ l) :
      ∃ j : Fin (l++r).length, (l++r)[j.val]=e ∧ (edgeFrame (l++r) j).val<3*l.length+1 := by
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp mem
    refine ⟨⟨i,by simp; omega⟩,?_,?_⟩
    · simpa only [List.getElem_append_left hi] using hit
    · simp only [edgeFrame]; omega
  have after {e : Fin (k+2) × Fin (k+2)} (mem : e ∈ r) :
      ∃ j : Fin (l++r).length, (l++r)[j.val]=e ∧ 3*l.length+1≤(edgeFrame (l++r) j).val := by
    obtain ⟨i,hi,hit⟩ := List.mem_iff_getElem.mp mem
    refine ⟨⟨l.length+i,by simp; omega⟩,?_,?_⟩
    · simpa only [List.getElem_append_right (by omega : l.length≤l.length+i),Nat.add_sub_cancel_left] using hit
    · simp only [edgeFrame]; omega
  exact splice _ _ 0 (0 : Fin (k+1)).succ (fun i : Fin k => i.succ.succ) assign
    (fun _ => ⟨rfl,rfl⟩) (fun _ _ => rfl) (before link) (fun i => before (left i))
    (fun i => after (right i)) x y

/-- In the star-first order of K_(k+2), mixing two canonical words succeeds exactly on the diagonal. -/
theorem clique_splice (k : ℕ) (x y : Fin k → Fin 5) :
    let es := CliqueConnectorWidth.edges (k+1)
    feasible (n:=3*es.length) (fun j => some (if j.val<3*(k+1)+1 then word es (assign x) j.val
      else word es (assign y) j.val)) (compile threeSlot es) ↔ x=y := by
  obtain ⟨l,r,he,hl,star,rest⟩ := CliqueConnectorWidth.probe_order k
  dsimp only
  rw [he]
  simpa only [hl] using split_stars l r (star 0) (fun i => star i.succ) rest x y

/-- Any rational separated factorization at the connector after the first star has at least 5^k terms. -/
theorem clique_lower {k r d : ℕ} (len : 3*(k+1)+1+r=3*(CliqueConnectorWidth.edges (k+1)).length)
    (fac : SlotCutFactors.Separated (3*(k+1)+1) r d
      (compile threeSlot (CliqueConnectorWidth.edges (k+1)))) : 5^k ≤ d :=
  rank_of_splice _ len assign (clique_splice k) fac

/-- The displayed cut is a physical cut for every clique with at least three vertices. -/
theorem cut_fits (k : ℕ) (hk : 0<k) : 3*(k+1)+1 ≤ 3*(CliqueConnectorWidth.edges (k+1)).length := by
  obtain ⟨l,r,h,hl,_,rest⟩ := CliqueConnectorWidth.probe_order k
  have nonempty := List.length_pos_of_mem (rest ⟨0,hk⟩)
  rw [h,List.length_append]
  omega

theorem ordered_width {k r d : ℕ} (len : 3*(k+1)+1+r=3*(CliqueConnectorWidth.edges (k+1)).length)
    (p : OrderedSlotProgram.Program (Fin (3*(k+1)+1+r)) d) (src dst : Fin d)
    (ordered : OrderedSlotProgram.order p=List.ofFn id)
    (computes : OrderedSlotProgram.run p src dst =
      unrestricted (3*(k+1)+1+r) (compile threeSlot (CliqueConnectorWidth.edges (k+1)))) : 5^k ≤ d := by
  obtain ⟨l,h,eq⟩ := OrderedSlotProgram.cut (c:=3*(k+1)+1) (n:=r) p src dst ordered
  exact clique_lower len ⟨l,h,computes.symm.trans eq⟩

end D5.S3.Geometry.AngularReadouts.CliqueVisibleProbe
