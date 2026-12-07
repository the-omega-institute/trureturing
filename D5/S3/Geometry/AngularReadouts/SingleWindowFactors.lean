/- GID: D5/S3/Geometry/AngularReadouts/SingleWindowFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleWindowFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational visible polynomial of a single crossing window is a sum of 25 or 14 products of polynomials on disjoint frame variables. -/
import D5.S3.Geometry.AngularReadouts.SingleWindowRank

namespace D5.S3.Geometry.AngularReadouts.SingleWindowFactors
open SingleWindowStates SingleWindowRank CrossingSlotProfiles FreeSlotPolynomial PartialSlotFeasibility IntervalTape
open MvPolynomial
set_option autoImplicit false

def accepts {c n : ℕ} (w : Window) (l : Fin c → Name) (r : Fin n → Name) :=
  hit (LaminarSlotWindows.target w) (classify 0 w (List.ofFn l)) (classify c w (List.ofFn r))

theorem feasible_split {c n : ℕ} (w : Window) (lc : w.first<c) (rc : c<w.last)
    (l : Fin c → Name) (r : Fin n → Name) :
    accepts w l r=true ↔ feasible (Fin.append (fun i => some (l i)) (fun i => some (r i))) [w] := by
  rw [←join]
  have bs : bridges c [w]=[w] := by simp [bridges,lc,rc]
  have ls : SeparatedSlotWindows.left c [w]=[] := by simp [SeparatedSlotWindows.left,Nat.not_le_of_lt rc]
  have rs : far c [w]=[] := by simp [far,Nat.not_le_of_lt lc]
  unfold test
  rw [bs,ls,rs]
  simp only [compatibleProfiles,decide_eq_true_eq,accepts,hit]
  have get : ([w] : List Window).get=(fun _ => w) := funext (fun i => by fin_cases i; rfl)
  simp only [get]
  constructor
  · rintro ⟨x,hx,hy⟩; exact ⟨fun _ => x,(exact_profile 0 w l _).mpr hx,(exact_profile c w r _).mpr hy⟩
  · rintro ⟨x,hx,hy⟩; exact ⟨x 0,(exact_profile 0 w l _).mp hx,(exact_profile c w r _).mp hy⟩

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- Each summand has a left-only and a right-only factor. -/
def value (c n : ℕ) (w : Window) (v : Fin (c+n) → Name → R) : R :=
  ∑ k : Fin (width w.color),
    (∑ l : Fin c → Name, algebraMap ℚ R (leftFactor w.color (classify 0 w (List.ofFn l)) k) *
      ∏ i, v (Fin.castAdd n i) (l i)) *
    (∑ r : Fin n → Name, algebraMap ℚ R (rightFactor w.color k (classify c w (List.ofFn r))) *
      ∏ i, v (Fin.natAdd c i) (r i))

omit [Algebra ℚ R] in
private theorem regroup {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
    (la : A → K → R) (rb : K → B → R) (v : A → R) (z : B → R) :
    (∑ a, ∑ b, (∑ k, la a k*rb k b)*(v a*z b)) =
      ∑ k, (∑ a, la a k*v a)*(∑ b, rb k b*z b) := by
  simp only [Finset.sum_mul]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem polynomial (c n : ℕ) (w : Window) (lc : w.first<c) (rc : c<w.last) :
    unrestricted (c+n) [w] = value c n w (fun i s => X (i,s)) := by
  let test (s : Fin (c+n) → Name) := accepts w (fun i => s (Fin.castAdd n i)) (fun i => s (Fin.natAdd c i))
  have spec (s : Fin (c+n) → Name) : test s=true ↔ feasible (fun i => some (s i)) [w] :=
    (feasible_split w lc rc ..).trans (by rw [Fin.append_castAdd_natAdd (f:=fun i => some (s i))])
  rw [LaminarSlotPolynomial.visible_of_test _ _ test spec,value,←regroup]
  let productTerm (l : Fin c → Name) (r : Fin n → Name) : MvPolynomial (Fin (c+n) × Name) ℚ :=
    (∏ i, X (Fin.castAdd n i,l i))*(∏ j, X (Fin.natAdd c j,r j))
  let L (l : Fin c → Name) k := leftFactor w.color (classify 0 w (List.ofFn l)) k
  let H k (r : Fin n → Name) := rightFactor w.color k (classify c w (List.ofFn r))
  change _ = ∑ l, ∑ r, (∑ k, algebraMap ℚ _ (L l k)*algebraMap ℚ _ (H k r))*productTerm l r
  rw [← Fintype.sum_prod_type (fun p : (Fin c → Name) × (Fin n → Name) =>
    (∑ k, algebraMap ℚ _ (L p.1 k)*algebraMap ℚ _ (H k p.2))*productTerm p.1 p.2)]
  apply Fintype.sum_equiv (Fin.appendEquiv c n).symm
  intro s
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv c n (α:=Name)).surjective s
  simp only [Equiv.symm_apply_apply]
  change (if test (Fin.append l r) then _ else 0) = _
  have eq := congrArg (algebraMap ℚ (MvPolynomial (Fin (c+n) × Name) ℚ))
    (separated w.color (classify 0 w (List.ofFn l)) (classify c w (List.ofFn r)))
  simp only [map_sum,map_mul] at eq
  change _ = (∑ k, algebraMap ℚ _ (L l k)*algebraMap ℚ _ (H k r))*productTerm l r
  rw [←eq]
  cases ok : hit (IntervalRayColoring.obs w.color-1) (classify 0 w (List.ofFn l)) (classify c w (List.ofFn r)) <;>
    simp [test,accepts,table,ok,LaminarSlotWindows.target,productTerm,Fin.prod_univ_add,Fin.appendEquiv]

/-- A single eight-frame input realizes the whole state compatibility matrix at its middle cut. -/
theorem eight_frames (color : Fin 3) (i j : State) :
    feasible (Fin.append (fun a => some (representative i a)) (fun b => some (representative j b)))
      [⟨0,8,color⟩] ↔ hit (IntervalRayColoring.obs color-1) i j=true := by
  have l : ∀ c : Fin 3, ∀ s : State, classify 0 ⟨0,8,c⟩ (List.ofFn (representative s))=s := by decide
  have r : ∀ c : Fin 3, ∀ s : State, classify 4 ⟨0,8,c⟩ (List.ofFn (representative s))=s := by decide
  rw [← feasible_split (c:=4) (n:=4) _ (by decide : 0<4) (by decide : 4<8)]
  simp only [accepts,l,r,LaminarSlotWindows.target]

theorem minimal (color : Fin 3) {d : ℕ}
    (la : State → Fin d → ℚ) (rb : Fin d → State → ℚ)
    (fac : ∀ i j, table (IntervalRayColoring.obs color-1) i j=∑ k, la i k*rb k j) :
    width color ≤ d := by
  have eq : table (IntervalRayColoring.obs color-1)=Matrix.of la * Matrix.of rb := Matrix.ext fac
  have le := (Matrix.rank_mul_le_left (Matrix.of la) (Matrix.of rb)).trans (Matrix.of la).rank_le_card_width
  rw [←eq,Fintype.card_fin] at le
  fin_cases color
  · change 25≤d; change (table 0).rank≤d at le; simpa only [ranks.1] using le
  · change 14≤d; change (table 3).rank≤d at le; simpa only [ranks.2.1] using le
  · change 14≤d; change (table 6).rank≤d at le; simpa only [ranks.2.2] using le

private def select {n : ℕ} (s : Fin n → Name) (v : Fin n × Name) : ℚ := if v.2=s v.1 then 1 else 0

open scoped Classical in
private theorem select_record {n : ℕ} (ws : List Window) (s : Fin n → Name) :
    eval (select s) (unrestricted n ws) =
      (if feasible (fun i => some (s i)) ws then 1 else 0 : ℚ) := by
  classical
  let test (x : Fin n → Name) := decide (feasible (fun i => some (x i)) ws)
  rw [LaminarSlotPolynomial.visible_of_test n ws test (fun _ => by simp [test]),map_sum]
  rw [Finset.sum_eq_single s]
  · simp [select,apply_ite,test]
  · intro x _ ne
    have atFrame : ∃ i, x i ≠ s i := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨i,hi⟩ := atFrame
    have vanishes : ∏ j, select s (j,x j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [select,hi])
    simp [apply_ite,vanishes]
  · simp

/-- Even arbitrary rational polynomials in the separate halves need the stated
    number of products for the eight-frame window. -/
theorem polynomial_lower_bound (color : Fin 3) {d : ℕ}
    (l r : Fin d → MvPolynomial (Fin 4 × Name) ℚ)
    (fac : unrestricted (4+4) [⟨0,8,color⟩] =
      ∑ k, rename (fun p : Fin 4 × Name => (Fin.castAdd 4 p.1,p.2)) (l k) *
        rename (fun p : Fin 4 × Name => (Fin.natAdd 4 p.1,p.2)) (r k)) :
    width color ≤ d := by
  apply minimal color (fun s k => eval (select (representative s)) (l k))
    (fun k u => eval (select (representative u)) (r k))
  intro i j
  let word := Fin.append (representative i) (representative j)
  have mask : (fun a => some (word a)) =
      Fin.append (fun a => some (representative i a)) (fun a => some (representative j a)) := by
    funext a
    induction a using Fin.addCases <;> simp only [word,Fin.append_left,Fin.append_right]
  have row : select word ∘ (fun p : Fin 4 × Name => (Fin.castAdd 4 p.1,p.2))=select (representative i) := by
    funext p; simp only [select,word,Function.comp_apply,Fin.append_left]
  have col : select word ∘ (fun p : Fin 4 × Name => (Fin.natAdd 4 p.1,p.2))=select (representative j) := by
    funext p; simp only [select,word,Function.comp_apply,Fin.append_right]
  have eq := congrArg (eval (select word)) fac
  cases h : hit (IntervalRayColoring.obs color-1) i j <;>
    simpa only [select_record,mask,eight_frames,table,h,map_sum,map_mul,eval_rename,row,col,
      Bool.false_eq_true,ite_false,ite_true] using eq

end D5.S3.Geometry.AngularReadouts.SingleWindowFactors
