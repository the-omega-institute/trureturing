/- GID: D5/S3/Geometry/AngularReadouts/LaminarSlotCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/LaminarSlotCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The window splitter generates a shared sum-product circuit whose root computes the distinct visible polynomial for every legal noncrossing instance. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.LaminarSlotCircuit
open IntervalTape FreeSlotPolynomial LaminarSlotWindows LaminarSlotPolynomial MvPolynomial
set_option autoImplicit false

/-- At a fork each pair of child wires feeds one multiply gate and one accumulator. -/
inductive Routed (G : Type) : ℕ → Type
  | empty : Routed G 0
  | leaf (route : Name → Finset G) : Routed G 1
  | fork {k l : ℕ} (left : Routed G k) (right : Routed G l) (route : Finset G → Finset G → Finset G) : Routed G (k+l)

abbrev Layer := Routed (Fin 9)

def segment (ws : List Window) (a len : ℕ) : Layer len :=
  match len with
  | 0 => .empty
  | 1 => .leaf (fun s => (digits (some s)).filter (fun r => whole ws a (a+1) r=true))
  | k+2 =>
    let b := a+(k+2)
    let m := divider ws a b
    have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
    have size : m-a+(b-m)=k+2 := by dsimp [b] at hm ⊢; omega
    size ▸ Routed.fork (segment ws a (m-a)) (segment ws m (b-m))
      (fun x y => (Finset.image₂ (·+·) x y).filter (fun r => whole ws a b r=true))
termination_by len
decreasing_by all_goals dsimp [m,b] at hm; omega

variable {G : Type} [Zero G] [DecidableEq G] [Fintype G]

def key {n : ℕ} (t : Routed G n) (s : Fin n → Name) : Finset G :=
  match t with
  | .empty => {0}
  | .leaf f => f (s 0)
  | @Routed.fork _ k m l r f =>
    f (key l (fun i => s (i.castAdd m))) (key r (fun j => s (j.natAdd k)))

variable {R : Type*} [CommSemiring R]

/-- Evaluation of the wires by layer. Child outputs are referenced by their residue-set index. -/
def wires {n : ℕ} (t : Routed G n) (v : Fin n → Name → R) : Finset G → R :=
  match t with
  | .empty => fun t => if t={0} then 1 else 0
  | .leaf route => weight route (v 0)
  | @Routed.fork _ k m l r route =>
    let x := wires l (fun i => v (i.castAdd m))
    let y := wires r (fun j => v (j.natAdd k))
    fun t => ∑ i : Finset G, ∑ j : Finset G, if route i j=t then x i*y j else 0

omit [Zero G] [Fintype G] in
private theorem relabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (ka : A → Finset G) (kb : B → Finset G) (wa : A → R) (wb : B → R)
    (hk : ∀ a, ka a=kb (e a)) (hw : ∀ a, wa a=wb (e a)) (t : Finset G) :
    weight ka wa t=weight kb wb t :=
  Fintype.sum_equiv e _ _ (fun a => by rw [hk a,hw a])

theorem distribution {n : ℕ} (t : Routed G n) (v : Fin n → Name → R) (z : Finset G) :
    wires t v z = weight (key t) (fun s => ∏ i, v i (s i)) z := by
  induction t generalizing z with
  | empty => simp [wires,weight,key,eq_comm]
  | leaf route =>
    unfold wires
    apply relabel (Equiv.funUnique (Fin 1) Name).symm
    · intro x; rfl
    · intro x; simp
  | @fork k m l r route ih jh =>
    simp only [wires]
    simp_rw [ih,jh]
    rw [← combine]
    refine relabel (Fin.appendEquiv k m) _ _ _ _ ?_ ?_ z
    · rintro ⟨a,b⟩; simp [key,Fin.appendEquiv]
    · rintro ⟨a,b⟩; simp [Fin.prod_univ_add,Fin.appendEquiv]

omit [DecidableEq G] [Fintype G] in
theorem key_cast {k n : ℕ} (eq : k=n) (t : Routed G k) (s : Fin n → Name) :
    key (eq ▸ t : Routed G n) s = key t (fun i => s (i.cast eq)) := by
  subst n; rfl

/-- The circuit routes a visible assignment to exactly the state of the native decision algorithm. -/
theorem key_segment (ws : List Window) (mask : ℕ → Option Name) (a n : ℕ)
    (s : Fin n → Name) (h : ∀ i : Fin n, mask (a+i.val)=some (s i)) :
    key (segment ws a n) s = values mask ws a n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => rw [segment,values,key]
    | succ n =>
      cases n with
      | zero =>
        simpa [segment,values,key] using congrArg
          (fun o => (digits o).filter (fun r => whole ws a (a+1) r=true)) (h 0).symm
      | succ k =>
        let b := a+(k+2)
        let m := divider ws a b
        have hm : a < m ∧ m < b := bounds ws (by dsimp [b]; omega)
        rw [segment,key_cast,key,values]
        congr 2
        · apply ih (m-a) (by dsimp [b] at hm; omega)
          intro i
          let j : Fin (k+2) := ⟨i.val,by have := i.isLt; dsimp [b] at hm; omega⟩
          exact h j
        · apply ih (b-m) (by dsimp [b] at hm; omega)
          intro j
          have eq : m+j.val = a+((m-a)+j.val) := by omega
          let i : Fin (k+2) := ⟨(m-a)+j.val,by have := j.isLt; dsimp [b] at hm; omega⟩
          change mask (m+j.val) = some (s i)
          rw [eq]; exact h i

theorem pinned_read {n : ℕ} (s : Fin n → Name) (i : Fin n) :
    (pinned s).getD (0+i.val) none = some (s i) := by
  simp [pinned,Array.getD,Array.getElem_ofFn]

def output (n : ℕ) (ws : List Window) (v : Fin n → Name → R) : R :=
  if inputs n ws then ∑ z : State, if z.Nonempty then wires (segment ws 0 n) v z else 0 else 0

theorem polynomial (n : ℕ) (ws : List Window) (lam : Laminar ws) (fit : ∀ w ∈ ws, Fits n w) :
    output n ws (fun i s => X (i,s)) = unrestricted n ws := by
  classical
  rw [visible n ws lam fit]
  let k := key (segment ws 0 n)
  let v (s : Fin n → Name) : MvPolynomial (Fin n × Name) ℚ := ∏ i, X (i,s i)
  have accepted (s : Fin n → Name) : accepts (pinned s) ws = (inputs n ws && decide (k s).Nonempty) := by
    have route := key_segment ws (fun i => (pinned s).getD i none) 0 n s (pinned_read s)
    simp only [accepts,pinned,Array.size_ofFn,decide_eq_true lam,Bool.and_true]
    rw [show k s = _ from route]
    rfl
  simp_rw [accepted]
  unfold output
  split
  · rename_i h
    simp only [h,Bool.true_and,decide_eq_true_eq,distribution]
    have sum := collect k v (fun z => if z.Nonempty then 1 else 0)
    simpa [mul_ite,k,v] using sum
  · rename_i h
    simp [Bool.eq_false_iff.mpr h]

end D5.S3.Geometry.AngularReadouts.LaminarSlotCircuit
