/- GID: D5/S3/Geometry/AngularReadouts/BookGraphOrders
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BookGraphOrders
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two orders of the triangles sharing one edge give exponential ordered width with two stars, and bounded connector width when each triangle is read consecutively. -/
import D5.S3.Geometry.AngularReadouts.CliqueVisibleProbe

namespace D5.S3.Geometry.AngularReadouts.BookGraphOrders
open FixedSlotColoring FreeSlotPolynomial PartialSlotFeasibility CliqueVisibleProbe ThreeColorConnectorCut
set_option autoImplicit false
variable {k : ℕ}

private abbrev Vertex (k : ℕ) := Fin (k+2)
private abbrev Edge (k : ℕ) := Vertex k × Vertex k
private def b (k : ℕ) : Vertex k := (0 : Fin (k+1)).succ
private def leaf (i : Fin k) := i.succ.succ
private def fan (a : Vertex k) (xs : List (Fin k)) : List (Edge k) :=
  xs.map fun i => (a,leaf i)
private def pairs (xs : List (Fin k)) : List (Edge k) :=
  xs.flatMap fun i => [(0,leaf i),(b k,leaf i)]

def grouped (k : ℕ) : List (Edge k) :=
  ([(0,b k)] ++ fan 0 (List.finRange k)) ++ fan (b k) (List.finRange k)

def paired (k : ℕ) : List (Edge k) := (0,b k)::pairs (List.finRange k)

theorem sizes (k : ℕ) : (grouped k).length=2*k+1 ∧ (paired k).length=2*k+1 := by
  have len (xs : List (Fin k)) : (pairs xs).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [pairs] at ih ⊢; omega
  simp [grouped,paired,fan,len]; omega

theorem same_edges (k : ℕ) : (grouped k).Perm (paired k) := by
  have shuffle (xs : List (Fin k)) : (fan 0 xs ++ fan (b k) xs).Perm (pairs xs) := by
    induction xs with
    | nil => exact .nil
    | cons i xs ih =>
      apply List.Perm.cons
      exact (List.perm_middle ..).trans (ih.cons _)
  exact (shuffle (List.finRange k)).cons _

theorem grouped_splice (k : ℕ) (x y : Fin k → Fin 5) :
    feasible (n:=3*(grouped k).length) (fun j => some (if j.val<3*k+4 then word (grouped k) (assign x) j.val
      else word (grouped k) (assign y) j.val)) (compile threeSlot (grouped k)) ↔ x=y := by
  let xs := List.finRange k
  let l : List (Edge k) := [(0,b k)] ++ fan 0 xs
  let r := fan (b k) xs
  have mem (a : Vertex k) (i : Fin k) : (a,leaf i) ∈ fan a xs :=
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have cut : 3*l.length+1=3*k+4 := by simp [l,fan,xs]; omega
  rw [show grouped k=l++r from rfl]
  simpa only [cut] using split_stars l r (List.mem_cons_self ..) (fun i => List.mem_append_right _ (mem 0 i))
    (fun i => mem _ i) x y

theorem grouped_width {k d : ℕ} (positive : 0<k)
    (p : OrderedSlotProgram.Program (Fin ((3*k+4)+(3*k-1))) d) (src dst : Fin d)
    (order : OrderedSlotProgram.order p=List.ofFn id)
    (computes : OrderedSlotProgram.run p src dst =
      unrestricted ((3*k+4)+(3*k-1)) (compile threeSlot (grouped k))) : 5^k≤d := by
  have len : (3*k+4)+(3*k-1)=3*(grouped k).length := by rw [(sizes k).1]; omega
  obtain ⟨l,r,eq⟩ := OrderedSlotProgram.cut (c:=3*k+4) (n:=3*k-1) p src dst order
  exact rank_of_splice _ len assign (grouped_splice k) ⟨l,r,computes.symm.trans eq⟩

private theorem pair_vertices (xs : List (Fin k)) {v : Vertex k} (hv : v ∈ vertices (pairs xs)) :
    v=0 ∨ v=b k ∨ ∃ i ∈ xs, v=leaf i := by
  induction xs with
  | nil => simp [pairs,vertices] at hv
  | cons i xs ih =>
    change v ∈ vertices ((0,leaf i)::(b k,leaf i)::pairs xs) at hv
    have h : v=0 ∨ v=b k ∨ v=leaf i ∨ v ∈ vertices (pairs xs) := by
      simpa [vertices] using hv
    rcases h with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i,by simp,h⟩)
    · exact (ih h).imp_right (fun q => q.imp_right (fun ⟨j,hj,eq⟩ => ⟨j,List.mem_cons_of_mem _ hj,eq⟩))

private theorem leaf_ne (i : Fin k) : leaf i ≠ 0 ∧ leaf i ≠ b k := ⟨Fin.succ_ne_zero _,fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)⟩
private theorem leaf_inj {i j : Fin k} (h : leaf i=leaf j) : i=j :=
  Fin.succ_inj.mp (Fin.succ_inj.mp h)

private theorem room (a v : Vertex k) : ({0,a,v} : Finset (Vertex k)).card ≤ 3 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))

private theorem sweep (xs : List (Fin k)) (unique : xs.Nodup) (pre : List (Edge k))
    (fresh : ∀ i ∈ xs, leaf i ∉ vertices pre) (j : ℕ) :
    let es := pre++pairs xs
    (vertices (es.take (pre.length+j)) ∩ vertices (es.drop (pre.length+j))).card≤3 := by
  induction xs generalizing pre j with
  | nil => simp [pairs,vertices,List.drop_eq_nil_of_le (Nat.le_add_right pre.length j)]
  | cons i xs ih =>
    have head := List.nodup_cons.mp unique
    let a : Edge k := (0,leaf i)
    let z : Edge k := (b k,leaf i)
    have ext (x y : List (Edge k)) : vertices (x++y)=vertices x ∪ vertices y := by simp [vertices]
    have field : ∀ v ∈ vertices pre, v ∈ vertices (pairs (i::xs)) → v=0 ∨ v=b k := by
      intro v hv hw
      rcases pair_vertices _ hw with h|h|⟨u,mem,rfl⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (fresh u mem hv).elim
    cases j with
    | zero =>
      dsimp only
      simp only [Nat.add_zero,List.take_left,List.drop_left]
      exact (Finset.card_le_card (t:=({0,b k,leaf i} : Finset _)) (fun v hv => by
        rcases Finset.mem_inter.mp hv with ⟨l,r⟩
        simpa only [Finset.mem_insert,Finset.mem_singleton] using
          (field v l r).imp_right (fun h => Or.inl h))).trans (room ..)
    | succ j =>
      cases j with
      | zero =>
        have form : pre++pairs (i::xs)=(pre++[a])++z::pairs xs := by simp [pairs,a,z]
        dsimp only
        rw [form,show pre.length+1=(pre++[a]).length by simp,List.take_left,List.drop_left]
        apply (Finset.card_le_card (t:=({0,b k,leaf i} : Finset _)) _).trans (room ..)
        intro v hv
        obtain ⟨l,r⟩ := Finset.mem_inter.mp hv
        rw [ext,Finset.mem_union] at l
        rcases l with l|l
        · have right : v ∈ vertices (pairs (i::xs)) := by
            change v ∈ vertices (a::z::pairs xs)
            simp only [vertices,List.flatMap_cons,List.cons_append,List.nil_append,
              List.toFinset_cons,Finset.mem_insert] at r ⊢
            exact Or.inr (Or.inr r)
          rcases field v l right with h|h <;> simp [h]
        · have h : v=0 ∨ v=leaf i := by simpa [vertices,a] using l
          simpa only [Finset.mem_insert,Finset.mem_singleton] using h.imp_right (fun e => Or.inr e)
      | succ j =>
        let more := pre++[a,z]
        have form : pre++pairs (i::xs)=more++pairs xs := by simp [more,a,z,pairs]
        have disjoint (u : Fin k) (hu : u ∈ xs) : leaf u ∉ vertices more := by
          have old := fresh u (List.mem_cons_of_mem _ hu)
          have diff : leaf u≠leaf i := fun e => head.1 ((leaf_inj e) ▸ hu)
          simp [more,vertices,a,z,(leaf_ne u).1,(leaf_ne u).2,diff] at old ⊢
          exact old
        dsimp only
        rw [form,show pre.length+(j+1+1)=more.length+j by simp [more]; omega]
        exact ih head.2 more disjoint j

theorem paired_boundary (k j : ℕ) :
    (vertices ((paired k).take j) ∩ vertices ((paired k).drop j)).card≤3 := by
  cases j with
  | zero => simp [vertices]
  | succ j =>
    have h := sweep (List.finRange k) (List.nodup_finRange k) [(0,b k)] (fun i _ => by
      simp [vertices,(leaf_ne i).1,(leaf_ne i).2]) j
    simpa [paired,Nat.add_comm] using h

/-- With at least two pages, the cut immediately after the first spoke has all three boundary vertices. -/
theorem paired_sharp (n : ℕ) :
    (vertices ((paired (n+2)).take 2) ∩ vertices ((paired (n+2)).drop 2)).card=3 := by
  apply Nat.le_antisymm (paired_boundary ..)
  let first : Fin (n+2) := 0
  let next : Fin (n+2) := (0 : Fin (n+1)).succ
  obtain ⟨tail,ht⟩ : ∃ tail, List.finRange (n+2)=first::next::tail := by
    rw [List.finRange_succ,List.finRange_succ,List.map_cons]; exact ⟨_,rfl⟩
  let base : Finset (Vertex (n+2)) := {0,b _,leaf first}
  have count : base.card=3 := by
    have ab : (0 : Vertex (n+2)) ≠ b _ := Ne.symm (Fin.succ_ne_zero _)
    have ha : (0 : Vertex (n+2)) ∉ ({b _,leaf first} : Finset _) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro ab (Ne.symm (leaf_ne first).1)
    have hb : b _ ∉ ({leaf first} : Finset _) := by
      simpa only [Finset.mem_singleton] using Ne.symm (leaf_ne first).2
    simp only [base,Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,Finset.card_singleton]
  rw [←count]
  apply Finset.card_le_card
  intro v hv
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;>
    simp [paired,ht,pairs,vertices]

/-- The original fixed (0,3) mask is feasible in both orders: the shared edge gets colors 0 and 1,
and every remaining vertex gets color 2. -/
theorem fixed_feasible (k : ℕ) :
    (feasible (n:=frameCount threeSlot (grouped k)) (fun _ => some threeSlot) (compile threeSlot (grouped k))) ∧
    (feasible (n:=frameCount threeSlot (paired k)) (fun _ => some threeSlot) (compile threeSlot (paired k))) := by
  let c : Vertex k → Fin 3 := Fin.cases 0 (Fin.cases 1 (fun _ => 2))
  have valid (e : Edge k) (mem : e ∈ grouped k) : c e.1 ≠ c e.2 := by
    simp only [grouped,fan,List.mem_append,List.mem_singleton,List.mem_map] at mem
    rcases mem with (rfl|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact (by decide : (0 : Fin 3) ≠ 1)
    · exact (by decide : (0 : Fin 3) ≠ 2)
    · exact (by decide : (1 : Fin 3) ≠ 2)
  have criterion (es : List (Edge k)) (ok : ∀ e ∈ es, c e.1 ≠ c e.2) :
      feasible (n:=frameCount threeSlot es) (fun _ => some threeSlot) (compile threeSlot es) := by
    apply (correct threeSlot (by decide) es).mpr
    exact ⟨c,ok⟩
  exact ⟨criterion _ valid,criterion _ (fun e h => valid e ((same_edges k).mem_iff.mpr h))⟩

theorem paired_circuit (k : ℕ) :
    ComponentWindowCircuit.gateCount (3*(paired k).length) (compile threeSlot (paired k)) ≤
      72*(6*k+3)*2^(9^3) := by
  have eq : 3*(paired k).length=6*k+3 := by rw [(sizes k).2]; omega
  simpa only [eq] using circuit_bound (paired k) 3 (fun j _ => paired_boundary k j)

end D5.S3.Geometry.AngularReadouts.BookGraphOrders
