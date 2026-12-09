/- GID: D5/S3/Geometry/AngularReadouts/TernaryCarryWindowFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TernaryCarryWindowFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A row of three binary numerators is verified by a division-free formula with at most 2045 gates and formal degree nine per bit position, plus the terminal check. -/
import D5.S3.Geometry.AngularReadouts.TernaryCarryWindow
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.TernaryCarryWindowFormula
set_option autoImplicit false

open TernarySupportTransfer TernaryCarryWindow BooleanLookupFormula
variable {b : ℕ} {σ R : Type*} [CommRing R]

structure Input (σ : Type*) where
  bits : Fin 3 → Formula σ
  target : Digit

def blank : Input σ := ⟨fun _ => .scalar 0,0⟩
def leaf (k : Bool) : Digit := if k then 1 else 0
def lookup (u : Input σ) (f : Col → Formula σ) :=
  Formula.lookup 3 u.bits fun s => f ⟨fun j => leaf (s j),u.target⟩

def reads (u : Input σ) (z : Col) (c : ℚ →+* R) (v : σ → R) :=
  u.target=z.target ∧ ∀ j, (u.bits j).eval c v=if z.bits j=0 then 0 else 1

theorem lookup_eval (u : Input σ) (z : Col) (c : ℚ →+* R) (v : σ → R)
    (h : reads u z c v) (f : Col → Formula σ) : (lookup u f).eval c v=(f z).eval c v := by
  let mask := fun j => decide (z.bits j≠0)
  have eq : (⟨fun j => leaf (mask j),u.target⟩ : Col)=z := by
    obtain ⟨bits,target⟩ := z
    simp only [Col.mk.injEq]
    refine ⟨funext fun j => ?_,h.1⟩
    have t := (bits j).isLt
    change leaf (decide (bits j≠0))=bits j
    rcases (show bits j=0 ∨ bits j=1 by by_cases e : (bits j).val=0; exact Or.inl (Fin.ext e); exact Or.inr (Fin.ext (by change (bits j).val=1; omega))) with e|e <;> simp [e,leaf]
  rw [lookup,Formula.eval_lookup _ _ _ _ _ mask,eq]
  intro j
  by_cases e : z.bits j=0 <;> simp [mask,h.2 j,e]

def small (u : Input σ) := ∀ j, (u.bits j).gates=0 ∧ (u.bits j).degree≤1

theorem lookup_bounds (u : Input σ) (hs : small u) (f : Col → Formula σ) (g d : ℕ)
    (hf : ∀ z, (f z).gates≤g ∧ (f z).degree≤d) :
    (lookup u f).gates+4≤8*(g+4) ∧ (lookup u f).degree≤3+d :=
  Formula.lookup_bounds 3 _ _ g d hs (fun _ => hf _)

open scoped Classical in
noncomputable def check3 (u v w : Input σ) (P : Col → Col → Col → Prop) :=
  lookup u fun i => lookup v fun j => lookup w fun k => .scalar (if P i j k then 1 else 0)

open scoped Classical in
theorem check_eval {u v w : Input σ} {a t s : Col} {c : ℚ →+* R} {z : σ → R}
    (hu : reads u a c z) (hv : reads v t c z) (hw : reads w s c z) (P : Col → Col → Col → Prop) :
    (check3 u v w P).eval c z=if P a t s then 1 else 0 := by
  rw [check3,lookup_eval _ _ _ _ hu,lookup_eval _ _ _ _ hv,lookup_eval _ _ _ _ hw]
  split <;> simp [Formula.eval]

theorem check_bounds {u v w : Input σ} (hu : small u) (hv : small v) (hw : small w)
    (P : Col → Col → Col → Prop) : (check3 u v w P).gates≤2044 ∧ (check3 u v w P).degree≤9 := by
  classical
  let f := fun i j k => (Formula.scalar (σ:=σ) (if P i j k then 1 else 0))
  have last (i j) := lookup_bounds w hw (f i j) 0 0 (fun _ => ⟨by rfl,by rfl⟩)
  have middle (i) := lookup_bounds v hv (fun j => lookup w (f i j)) 28 3
    (fun j => ⟨by have := (last i j).1; omega,(last i j).2⟩)
  have top := lookup_bounds u hu (fun i => lookup v (fun j => lookup w (f i j))) 252 6
    (fun i => ⟨by have := (middle i).1; omega,(middle i).2⟩)
  exact ⟨by have := top.1; change (lookup u (fun i => lookup v (fun j => lookup w (f i j)))).gates≤2044; omega,top.2⟩

noncomputable def verify : {b : ℕ} → (Fin b → Input σ) → Input σ → Input σ → Formula σ
  | 0,_,u,v => check3 u v blank fun a t _ => high t+outgoing a t=0
  | _+1,z,u,v => .mul (check3 u v (z 0) fun a t s => outgoing a t=required t s)
      (verify (fun i => z i.succ) v (z 0))

theorem blank_reads (c : ℚ →+* R) (v : σ → R) : reads blank empty c v := by
  refine ⟨rfl,fun j => ?_⟩
  simp [blank,empty,Formula.eval]

open scoped Classical in
theorem verify_eval (x : Fin b → Input σ) (z : Fin b → Col) (u v : Input σ) (a t : Col)
    (c : ℚ →+* R) (p : σ → R) (hx : ∀ i, reads (x i) (z i) c p)
    (hu : reads u a c p) (hv : reads v t c p) :
    (verify x u v).eval c p=if windows z a t then 1 else 0 := by
  classical
  induction b generalizing u v a t with
  | zero => exact check_eval hu hv (blank_reads c p) _
  | succ b ih =>
    simp only [verify,Formula.eval,check_eval hu hv (hx 0),ih _ _ _ _ _ _ (fun i => hx i.succ) hv (hx 0),windows]
    split <;> simp_all

theorem verify_bounds (x : Fin b → Input σ) (u v : Input σ) (hx : ∀ i, small (x i))
    (hu : small u) (hv : small v) :
    (verify x u v).gates≤2045*(b+1) ∧ (verify x u v).degree≤9*(b+1) := by
  induction b generalizing u v with
  | zero =>
    have both := check_bounds hu hv (show small (blank : Input σ) from fun _ => ⟨rfl,Nat.zero_le _⟩)
      (fun a t _ => high t+outgoing a t=0)
    exact ⟨both.1.trans (by decide),both.2⟩
  | succ b ih =>
    obtain ⟨g,d⟩ := check_bounds hu hv (hx 0) (fun a t s => outgoing a t=required t s)
    obtain ⟨ag,ad⟩ := ih (fun i => x i.succ) v (x 0) (fun i => hx i.succ) hv (hx 0)
    simp only [verify,Formula.gates,Formula.degree]
    omega


end D5.S3.Geometry.AngularReadouts.TernaryCarryWindowFormula
