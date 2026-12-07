/- GID: D5/S3/Geometry/AngularReadouts/SeparatedSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SeparatedSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At any cut crossed by no window, partial-mask feasibility factors and the visible polynomial is a product in disjoint frame variables. -/
import D5.S3.Geometry.AngularReadouts.UnmarkedSlotWindows

namespace D5.S3.Geometry.AngularReadouts.SeparatedSlotWindows
open IntervalTape SlotCompletion IntervalSlotReader FreeSlotPolynomial PartialSlotFeasibility MvPolynomial
set_option autoImplicit false

/-- An endpoint at the cut is allowed on either side. -/
def clear (c : ℕ) (ws : List Window) : Bool :=
  ws.all (fun w => decide (w.last ≤ c ∨ c ≤ w.first))

private def localize (c : ℕ) (w : Window) : Window := ⟨w.first-c,w.last-c,w.color⟩

/-- A zero-length window at the cut is assigned to the left exactly once. -/
def left (c : ℕ) (ws : List Window) := ws.filter (fun w => decide (w.last ≤ c))
def right (c : ℕ) (ws : List Window) :=
  (ws.filter (fun w => decide (c < w.last))).map (localize c)

theorem fits_left {c n : ℕ} {ws : List Window} (fit : ∀ w ∈ ws, Fits n w) :
    ∀ w ∈ left c ws, Fits c w := by
  intro w hw
  obtain ⟨mem,short⟩ := List.mem_filter.mp hw
  exact ⟨(fit w mem).1,of_decide_eq_true short⟩

theorem fits_right {c n : ℕ} {ws : List Window} (fit : ∀ w ∈ ws, Fits (c+n) w) :
    ∀ w ∈ right c ws, Fits n w := by
  intro w hw
  obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ord,bound⟩ := fit u (List.mem_filter.mp hm).1
  change u.first-c ≤ u.last-c ∧ u.last-c ≤ n
  omega

private theorem slices {α : Type*} (xs ys : List α) (w : Window)
    (fit : w.first ≤ w.last) (sep : w.last ≤ xs.length ∨ xs.length ≤ w.first) :
    slice (xs++ys) w =
      if w.last ≤ xs.length then slice xs w else slice ys (localize xs.length w) := by
  by_cases h : w.last ≤ xs.length
  · rw [ite_eq_left h,slice,slice,List.drop_append_of_le_length (fit.trans h)]
    exact List.take_append_of_le_length (by simp only [List.length_drop]; omega)
  · have start := sep.resolve_left h
    simp only [ite_eq_right h,slice,localize,List.drop_append,List.drop_of_length_le start,List.nil_append]
    rw [show w.last-xs.length-(w.first-xs.length)=w.last-w.first by omega]

theorem tests_cut (xs ys : List Gate) (ws : List Window) (cut : clear xs.length ws=true)
    (ord : ∀ w ∈ ws, w.first ≤ w.last) :
    tests (xs++ys) ws ↔ tests xs (left xs.length ws) ∧ tests ys (right xs.length ws) := by
  have sep := List.all_eq_true.mp cut
  have loc (w : Window) (h : w ∈ ws) := slices xs ys w (ord w h) (of_decide_eq_true (sep w h))
  simp only [tests,left,right,List.forall_mem_filter,List.forall_mem_map,decide_eq_true_eq]
  constructor
  · intro all
    constructor
    · intro w h le
      simpa only [loc w h,ite_eq_left le] using all w h
    · intro w h lt
      simpa only [loc w h,ite_eq_right (Nat.not_le_of_lt lt),localize] using all w h
  · rintro ⟨l,r⟩ w h
    rw [loc w h]
    split
    · next le => exact l w h le
    · next gt => exact r w h (Nat.lt_of_not_ge gt)

theorem feasible_cut {c n : ℕ} (mask : Fin (c+n) → Option Name) (ws : List Window)
    (cut : clear c ws=true) (fit : ∀ w ∈ ws, Fits (c+n) w) :
    feasible mask ws ↔ feasible (fun i => mask (Fin.castAdd n i)) (left c ws) ∧
      feasible (fun i => mask (Fin.natAdd c i)) (right c ws) := by
  have block (a : Fin c → Gate) (b : Fin n → Gate) :
      tests (List.ofFn (Fin.append a b)) ws ↔
      tests (List.ofFn a) (left c ws) ∧ tests (List.ofFn b) (right c ws) := by
    simpa only [List.ofFn_add (f:=Fin.append a b),Fin.append_left',Fin.append_right,List.length_ofFn] using
      tests_cut (List.ofFn a) (List.ofFn b) ws (by simpa using cut) (fun w hw => (fit w hw).1)
  constructor
  · rintro ⟨a,ha,hw⟩
    let l := fun i => a (Fin.castAdd n i)
    let r := fun i => a (Fin.natAdd c i)
    have eq : Fin.append l r=a := Fin.append_castAdd_natAdd
    have ok := (block l r).mp (eq.symm ▸ hw)
    exact ⟨⟨l,fun i => ha _,ok.1⟩,⟨r,fun i => ha _,ok.2⟩⟩
  · rintro ⟨⟨l,hl,wl⟩,⟨r,hr,wr⟩⟩
    refine ⟨Fin.append l r,?_,(block l r).mpr ⟨wl,wr⟩⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa using hl i
    | right i => simpa using hr i

private noncomputable def acceptedWeight {R : Type*} [CommSemiring R] {n : ℕ}
    (ws : List Window) (v : Fin n → Name → R) (s : Fin n → Name) : R := by
  classical
  exact if feasible (fun i => some (s i)) ws then ∏ i, v i (s i) else 0

private theorem expansion {n : ℕ} (ws : List Window) :
    unrestricted n ws = ∑ s : Fin n → Name, acceptedWeight ws (fun i t => X (i,t)) s := by
  classical
  simpa [acceptedWeight] using LaminarSlotPolynomial.visible_of_test n ws
    (fun s => decide (feasible (fun i => some (s i)) ws)) (fun _ => by simp)

private theorem map_weight {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {n : ℕ} (ws : List Window) (v : Fin n → Name → R) (s : Fin n → Name) :
    f (acceptedWeight ws v s)=acceptedWeight ws (fun i t => f (v i t)) s := by
  classical
  simp [acceptedWeight,apply_ite f]

private theorem weight_append {R : Type*} [CommSemiring R] {c n : ℕ}
    (v : Fin (c+n) → Name → R) (ws : List Window)
    (cut : clear c ws=true) (fit : ∀ w ∈ ws, Fits (c+n) w) (l : Fin c → Name) (r : Fin n → Name) :
    acceptedWeight ws v (Fin.append l r) =
      acceptedWeight (left c ws) (fun i => v (Fin.castAdd n i)) l *
      acceptedWeight (right c ws) (fun i => v (Fin.natAdd c i)) r := by
  classical
  simp only [acceptedWeight,feasible_cut _ _ cut fit,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  split_ifs <;> simp_all

/-- The frame embeddings keep distinct the variables for equal slot names on opposite sides. -/
theorem polynomial_cut {c n : ℕ} (ws : List Window) (cut : clear c ws=true)
    (fit : ∀ w ∈ ws, Fits (c+n) w) :
    unrestricted (c+n) ws =
      rename (fun p : Fin c × Name => (Fin.castAdd n p.1,p.2)) (unrestricted c (left c ws)) *
      rename (fun p : Fin n × Name => (Fin.natAdd c p.1,p.2)) (unrestricted n (right c ws)) := by
  classical
  rw [expansion ws,expansion (left c ws),expansion (right c ws),map_sum,map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (Fin c → Name) × (Fin n → Name) =>
    rename (fun t : Fin c × Name => (Fin.castAdd n t.1,t.2))
        (acceptedWeight (left c ws) (fun i t => X (i,t)) p.1) *
    rename (fun t : Fin n × Name => (Fin.natAdd c t.1,t.2))
        (acceptedWeight (right c ws) (fun i t => X (i,t)) p.2) : _ → MvPolynomial _ ℚ)]
  apply Fintype.sum_equiv (Fin.appendEquiv c n).symm
  intro s
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv c n (α:=Name)).surjective s
  simp only [Equiv.symm_apply_apply]
  change acceptedWeight ws _ (Fin.append l r) = _ * _
  rw [weight_append _ ws cut fit]
  congr 1 <;> symm <;> exact (map_weight _ _ _ _).trans (by simp)

end D5.S3.Geometry.AngularReadouts.SeparatedSlotWindows
