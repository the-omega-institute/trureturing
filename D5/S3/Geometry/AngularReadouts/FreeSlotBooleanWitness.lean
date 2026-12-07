/- GID: D5/S3/Geometry/AngularReadouts/FreeSlotBooleanWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FreeSlotBooleanWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean sum of bounded division-free rational formulas gives the guarded unrestricted visible-slot polynomial. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum
import D5.S3.Geometry.AngularReadouts.FreeSlotPermanent
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness
open IntervalSlotReader IntervalTape FreeSlotPolynomial FreeSlotPrefixSum BooleanLookupFormula
open BooleanLookupFormula.Formula
open MvPolynomial (C X)
set_option autoImplicit false
variable {n : ℕ}

abbrev Nibble := Fin 4 → Bool
abbrev Bits (n : ℕ) := Fin (n+1) × Fin 4
abbrev Expr (n : ℕ) := Formula ((Fin n × Name) ⊕ Bits n)

private def code (q : Fin 9) : Nibble := fun i => q.val.testBit i.val
private def residue (a : Nibble) : Fin 9 :=
  ⟨((a 0).toNat+2*(a 1).toNat+4*(a 2).toNat+8*(a 3).toNat)%9,Nat.mod_lt _ (by decide)⟩
private theorem residue_code : ∀ q : Fin 9, residue (code q)=q := by decide

private def encode (p : Path n) (u : Bits n) := code (p u.1) u.2
private def decode (b : Bits n → Bool) : Path n := fun j => residue (fun k => b (j,k))
private theorem inverse (p : Path n) : decode (encode p)=p := funext (fun j => residue_code (p j))

private def readBits (j : Fin (n+1)) (f : Nibble → Expr n) : Expr n :=
  lookup 4 (fun k => .var (.inr (j,k))) f

private def readPair (i j : Fin (n+1)) (f : Nibble → Nibble → Expr n) : Expr n :=
  readBits i (fun a => readBits j (f a))

private def addLeaves {σ : Type*} : List (Formula σ) → Formula σ
  | [] => .scalar 0
  | a :: as => .add a (addLeaves as)

private def leaf (i : Fin n) (u v : Fin 9) (g : Gate) : Expr n :=
  if accumulate u g=v then .var (.inl (i,name (slot g))) else .scalar 0

private def frame (i : Fin n) : Expr n :=
  readPair i.castSucc i.succ (fun a b => addLeaves (List.ofFn (leaf i (residue a) (residue b))))

private def window (w : Window) : Expr n :=
  readPair (cut n w.first) (cut n (max w.last w.first)) fun a b =>
    .scalar (if 1+residue b-residue a=IntervalRayColoring.obs w.color then 1 else 0)

private def good (j : Fin (n+1)) (a : Nibble) : Prop :=
  code (residue a)=a ∧ (j=0 → residue a=1)

private instance (j : Fin (n+1)) (a : Nibble) : Decidable (good j a) := by
  unfold good
  infer_instance

private def boundary (j : Fin (n+1)) : Expr n :=
  readBits j (fun a => .scalar (if good j a then 1 else 0))

/-- The three products check prefix codes, check window endpoints, and supply slot weights. -/
def verifier (n : ℕ) (ws : List Window) : Expr n :=
  .mul (.mul (product (List.ofFn boundary)) (product (ws.map window))) (product (List.ofFn frame))

theorem witness_bits (n : ℕ) : Fintype.card (Bits n)=4*(n+1) := by simp [Bits,Nat.mul_comm]

private theorem read_bounds (j : Fin (n+1)) (f : Nibble → Expr n) (g d : ℕ)
    (hf : ∀ a, (f a).gates ≤ g ∧ (f a).degree ≤ d) :
    (readBits j f).gates+4 ≤ 16*(g+4) ∧ (readBits j f).degree ≤ 4+d :=
  lookup_bounds 4 _ _ g d (fun _ => ⟨rfl,le_rfl⟩) hf

private theorem pair_bounds (i j : Fin (n+1)) (f : Nibble → Nibble → Expr n) (g d : ℕ)
    (hf : ∀ a b, (f a b).gates ≤ g ∧ (f a b).degree ≤ d) :
    (readPair i j f).gates+4 ≤ 256*(g+4) ∧ (readPair i j f).degree ≤ 8+d := by
  have inner a := read_bounds j (f a) g d (hf a)
  have outer := read_bounds i (fun a => readBits j (f a)) (16*g+60) (4+d)
    (fun a => by have h := inner a; omega)
  unfold readPair
  omega

private theorem add_bounds {σ : Type*} (xs : List (Formula σ))
    (h : ∀ x ∈ xs, x.gates=0 ∧ x.degree ≤ 1) :
    (addLeaves xs).gates ≤ xs.length ∧ (addLeaves xs).degree ≤ 1 := by
  induction xs with
  | nil => simp [addLeaves,gates,degree]
  | cons a xs ih =>
    obtain ⟨ha,da⟩ := h a (by simp)
    obtain ⟨hs,ds⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [addLeaves,gates,degree,ha,hs,da,ds]

theorem cost (n : ℕ) (ws : List Window) :
    (verifier n ws).gates ≤ 17466*n+1021*ws.length+63 ∧
    (verifier n ws).degree ≤ 13*n+8*ws.length+4 := by
  have hb := product_bounds (List.ofFn (boundary (n:=n))) 60 4 (fun v hv => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    unfold boundary
    have h := read_bounds j (fun a => .scalar (if good j a then 1 else 0)) 0 0 (fun _ => ⟨le_rfl,le_rfl⟩)
    omega)
  have hw := product_bounds (ws.map (window (n:=n))) 1020 8 (fun v hv => by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    unfold window
    apply And.intro <;>
      have h := pair_bounds (cut n w.first) (cut n (max w.last w.first))
        (fun a b => .scalar (if 1+residue b-residue a=IntervalRayColoring.obs w.color then 1 else 0))
        0 0 (fun _ _ => ⟨le_rfl,le_rfl⟩) <;> omega)
  have hf := product_bounds (List.ofFn (frame (n:=n))) 17404 9 (fun v hv => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    unfold frame
    have h := pair_bounds i.castSucc i.succ
      (fun a b => addLeaves (List.ofFn (leaf i (residue a) (residue b)))) 64 1 (fun a b => by
        apply (by simpa only [List.length_ofFn] using add_bounds (List.ofFn (leaf i (residue a) (residue b))))
        intro x hx
        obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hx
        unfold leaf
        split <;> simp [gates,degree])
    omega)
  simp only [List.length_ofFn,List.length_map] at hb hw hf
  simp only [verifier,gates,degree]
  omega

noncomputable def inputs (b : Bits n → Bool) : (Fin n × Name) ⊕ Bits n → MvPolynomial (Fin n × Name) ℚ :=
  Sum.elim X (fun u => if b u then 1 else 0)

private theorem eval_read (b : Bits n → Bool) (j : Fin (n+1)) (f : Nibble → Expr n) :
    (readBits j f).eval C (inputs b)=(f (fun k => b (j,k))).eval C (inputs b) :=
  eval_lookup _ _ _ _ _ _ (fun _ => rfl)

private theorem eval_pair (b : Bits n → Bool) (i j : Fin (n+1)) (f : Nibble → Nibble → Expr n) :
    (readPair i j f).eval C (inputs b)=(f (fun k => b (i,k)) (fun k => b (j,k))).eval C (inputs b) := by
  rw [readPair,eval_read,eval_read]

private theorem eval_add (b : Bits n → Bool) (xs : List (Expr n)) :
    (addLeaves xs).eval C (inputs b)=(xs.map (eval C (inputs b))).sum := by
  induction xs with
  | nil => simp [addLeaves,eval]
  | cons a xs ih => simp [addLeaves,eval,ih]

private theorem eval_frame (b : Bits n → Bool) (i : Fin n) :
    (frame i).eval C (inputs b)=stepWeight (fun t g => X (t,name (slot g))) (decode b) i := by
  rw [frame,eval_pair,eval_add,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Function.comp_apply,leaf,decode]
  split <;> simp_all [eval,inputs]

private theorem eval_window (b : Bits n → Bool) (w : Window) :
    (window w).eval C (inputs b)=if endpoint (decode b) w then 1 else 0 := by
  rw [window,eval_pair]
  unfold endpoint decode
  split <;> simp_all [eval]

private theorem eval_boundary (b : Bits n → Bool) (j : Fin (n+1)) :
    (boundary j).eval C (inputs b)=if good j (fun k => b (j,k)) then 1 else 0 := by
  rw [boundary,eval_read]
  split <;> simp_all [eval]

private theorem all_good (b : Bits n → Bool) :
    (∀ j, good j (fun k => b (j,k))) ↔ encode (decode b)=b ∧ decode b 0=1 := by
  constructor
  · intro h
    exact ⟨funext (fun ⟨j,k⟩ => congrFun (h j).1 k),(h 0).2 rfl⟩
  · rintro ⟨eq,h⟩ j
    exact ⟨funext (fun k => congrFun eq (j,k)),fun hj => hj ▸ h⟩

private theorem value (b : Bits n → Bool) (ws : List Window) :
    (verifier n ws).eval C (inputs b)=if encode (decode b)=b then
      score (fun i g => X (i,name (slot g))) ws (decode b) else 0 := by
  classical
  let V := eval C (inputs b)
  have boundsProd : ((List.ofFn boundary).map V).prod =
      if encode (decode b)=b ∧ decode b 0=1 then 1 else 0 := by
    rw [List.map_ofFn,List.prod_ofFn]
    simp only [← all_good]
    simp only [Function.comp_apply,V,eval_boundary]
    split_ifs with h
    · simp [h]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  have windowsProd (ws : List Window) : ((ws.map window).map V).prod =
      if ∀ w ∈ ws, endpoint (decode b) w then 1 else 0 := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.prod_cons,V,eval_window] at ih ⊢
      rw [ih]
      by_cases a : endpoint (decode b) w <;> by_cases c : ∀ v ∈ ws, endpoint (decode b) v <;> simp [a,c]
  have framesProd : ((List.ofFn frame).map V).prod =
      ∏ i, stepWeight (fun t g => X (t,name (slot g))) (decode b) i := by
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,V,eval_frame]
  simp only [verifier,eval,eval_product]
  rw [boundsProd,windowsProd,framesProd]
  unfold score
  split_ifs <;> simp_all

theorem boolean_sum (m : ℕ) (ws : List Window) :
    unrestricted (3*m) (SlotVisibleFrame.compile m ws) =
    ∑ b : Bits (3*m) → Bool, (verifier (3*m) (SlotVisibleFrame.compile m ws)).eval C (inputs b) := by
  classical
  rw [FreeSlotPrefixSum.polynomial]
  let f : Path (3*m) → MvPolynomial (Fin (3*m) × Name) ℚ := fun p => score (fun i g => X (i,name (slot g))) (SlotVisibleFrame.compile m ws) p
  simp only [value]
  change ∑ p, f p = ∑ b, if encode (decode b)=b then f (decode b) else 0
  rw [← Finset.sum_filter]
  have valid : Finset.univ.filter (fun b : Bits (3*m) → Bool => encode (decode b)=b) =
      Finset.univ.image encode := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun h => ⟨decode b,h⟩,fun ⟨p,h⟩ => h ▸ by rw [inverse]⟩
  rw [valid,Finset.sum_image (fun p _ q _ h => by simpa only [inverse] using congrArg decode h)]
  simp only [inverse]

/-- The same family admitting the ordinary permanent projection has this Boolean witness. -/
theorem family_witness (k : ℕ) :
    let es := FreeSlotPermanent.boardBans k
    let m := IntervalDifferenceCompiler.length es+1
    let ws := SlotVisibleFrame.compile m (IntervalDifferenceCompiler.compile es)
    let N := FreeSlotPermanent.frames k
    FreeSlotPermanent.family k = ∑ b : Bits N → Bool, (verifier N ws).eval C (inputs b) ∧
      (verifier N ws).gates ≤ 17466*N+1021*ws.length+63 ∧
      (verifier N ws).degree ≤ 13*N+8*ws.length+4 := by
  exact ⟨boolean_sum _ _,cost _ _⟩

end D5.S3.Geometry.AngularReadouts.FreeSlotBooleanWitness
