/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralEndpoints
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralEndpoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The free clause vertices are exactly the list of rows or columns left by the local port mask. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralEndpoints
open ThreeLiteralClausePermanent ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralResidualMatching
set_option autoImplicit false
variable {n m : ℕ}

inductive Side where | row | col

def point (s : Side) (L : Layout n m) : Wire L → Vertex n m :=
  match s with | .row => src L | .col => dst L

def port : Side → Fin 3 → Fin 7
  | .row => outputRow
  | .col => inputCol

def rootIndex (s : Side) (k : ℕ) : Fin (k+1) :=
  match s with | .row => 0 | .col => Fin.last k

def place (s : Side) (L : Layout n m) : Lit n ⊕ Occ m → Wire L
  | .inl p => ⟨p,rootIndex s (L.len p)⟩
  | .inr o => ⟨(L.slot o).1,match s with
      | .row => (L.slot o).2.succ | .col => (L.slot o).2.castSucc⟩

private theorem place_onto (s : Side) (L : Layout n m) : Function.Surjective (place s L) := by
  rintro ⟨p,i⟩
  have occ (j : Fin (L.len p)) : place s L (.inr (L.slot.symm ⟨p,j⟩)) =
      ⟨p,match s with | .row => j.succ | .col => j.castSucc⟩ :=
    congrArg (fun z : (q : Lit n) × Fin (L.len q) =>
      (⟨z.1,match s with | .row => z.2.succ | .col => z.2.castSucc⟩ : Wire L))
      (L.slot.apply_symm_apply ⟨p,j⟩)
  cases s with
  | row => exact Fin.cases ⟨.inl p,rfl⟩ (fun j => ⟨_,occ j⟩) i
  | col => exact Fin.lastCases ⟨.inl p,rfl⟩ (fun j => ⟨_,occ j⟩) i

theorem point_root (s : Side) (L : Layout n m) (p : Lit n) :
    point s L (place s L (.inl p)) = .inl p.1 := by
  cases s <;> simp [place,point,src,dst,rootIndex]

theorem point_occ (s : Side) (L : Layout n m) (o : Occ m) :
    point s L (place s L (.inr o)) = .inr (o.1,port s o.2) := by
  cases s <;> simp [place,point,src,dst,port]

def usedPoint (s : Side) (L : Layout n m) (x : Edges L) (e : Used L x) := point s L e.val

def bit (s : Side) (L : Layout n m) (x : Edges L) (o : Occ m) : Bool :=
  match s with | .row => outgoing L x o | .col => incoming L x o

private theorem occ_bit (s : Side) (L : Layout n m) (x : Edges L) (o : Occ m) :
    x (place s L (.inr o)).1 (place s L (.inr o)).2 = bit s L x o := by cases s <;> rfl

theorem root_occupied (s : Side) (L : Layout n m) (x : Edges L) (v : Fin n) :
    Sum.inl v ∈ Set.range (usedPoint s L x) ↔
      ∃ b : Bool, x (v,b) (rootIndex s _) = true := by
  constructor
  · rintro ⟨⟨e,he⟩,eq⟩
    change point s L e = .inl v at eq
    obtain ⟨name,rfl⟩ := place_onto s L e
    cases name with
    | inl p =>
      have h := Sum.inl.inj ((point_root s L p).symm.trans eq)
      obtain ⟨w,b⟩ := p
      subst v
      exact ⟨b,he⟩
    | inr o => simp [point_occ] at eq
  · rintro ⟨b,h⟩
    exact ⟨⟨place s L (.inl (v,b)),h⟩,point_root s L _⟩

private theorem clause_occupied (s : Side) (L : Layout n m) (x : Edges L) (c : Fin m) (i : Fin 7) :
    Sum.inr (c,i) ∈ Set.range (usedPoint s L x) ↔ ∃ j, bit s L x (c,j) = true ∧ port s j = i := by
  constructor
  · rintro ⟨⟨e,he⟩,eq⟩
    change point s L e = .inr (c,i) at eq
    obtain ⟨name,rfl⟩ := place_onto s L e
    cases name with
    | inl p => simp [point_root] at eq
    | inr o =>
      obtain ⟨d,j⟩ := o
      rcases Prod.mk.inj (Sum.inr.inj ((point_occ s L (d,j)).symm.trans eq)) with ⟨rfl,rfl⟩
      exact ⟨j,(occ_bit s L x _).symm.trans he,rfl⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨place s L (.inr (c,j)),(occ_bit s L x _).trans h⟩,point_occ s L _⟩

def nodes (s : Side) (L : Layout n m) (x : Edges L) (c : Fin m) :=
  remaining (port s) (mask (fun i => bit s L x (c,i)))

private theorem mask_bit : ∀ (f : Fin 3 → Bool) (j : Fin 3), (mask f).val.testBit j.val = f j := by
  decide +kernel

theorem free_clause (s : Side) (L : Layout n m) (x : Edges L) (c : Fin m) (i : Fin 7) :
    Sum.inr (c,i) ∉ Set.range (usedPoint s L x) ↔ i ∈ nodes s L x c := by
  rw [clause_occupied]
  simp [nodes,remaining,mask_bit,List.mem_finRange]

def rootBit (s : Side) (L : Layout n m) (x : Edges L) (v : Fin n) (b : Bool) :=
  x (v,b) (rootIndex s _)

def balanced (s : Side) (L : Layout n m) (x : Edges L) :=
  ∀ v, rootBit s L x v false ≠ rootBit s L x v true

theorem balanced_iff (s : Side) (L : Layout n m) (x : Edges L) :
    balanced s L x ↔ Function.Injective (usedPoint s L x) ∧
      ∀ v : Fin n, Sum.inl v ∈ Set.range (usedPoint s L x) := by
  constructor
  · intro h
    constructor
    · rintro ⟨e,he⟩ ⟨f,hf⟩ eq
      change point s L e = point s L f at eq
      obtain ⟨u,rfl⟩ := place_onto s L e
      obtain ⟨z,rfl⟩ := place_onto s L f
      apply Subtype.ext
      cases u with
      | inl p =>
        cases z with
        | inl q =>
          obtain ⟨v,b⟩ := p
          obtain ⟨w,d⟩ := q
          have same := Sum.inl.inj ((point_root s L (v,b)).symm.trans (eq.trans (point_root s L (w,d))))
          change v = w at same
          subst w
          have opp := h v
          change rootBit s L x v b = true at he
          change rootBit s L x v d = true at hf
          cases b <;> cases d <;> first | rfl | exact False.elim (opp (he.trans hf.symm)) | exact False.elim (opp (hf.trans he.symm))
        | inr o => simp [point_root,point_occ] at eq
      | inr o =>
        cases z with
        | inl p => simp [point_root,point_occ] at eq
        | inr u =>
          have same := Sum.inr.inj ((point_occ s L o).symm.trans (eq.trans (point_occ s L u)))
          have inj : Function.Injective (port s) := by cases s <;> decide +kernel
          exact congrArg (fun a => place s L (.inr a)) (Prod.ext
            (congrArg (fun z : Fin m × Fin 7 => z.1) same) (inj (congrArg (fun z : Fin m × Fin 7 => z.2) same)))
    · intro v
      rw [root_occupied]
      have hb := h v
      change ∃ b, rootBit s L x v b = true
      cases h₀ : rootBit s L x v false <;> cases h₁ : rootBit s L x v true <;>
        first | exact ⟨false,h₀⟩ | exact ⟨true,h₁⟩ | exact False.elim (hb (h₀.trans h₁.symm))
  · rintro ⟨inj,covers⟩ v same
    obtain ⟨b,hb⟩ := (root_occupied s L x v).mp (covers v)
    change rootBit s L x v b = true at hb
    have both : ∀ d, rootBit s L x v d = true := by cases b <;> intro d <;> cases d <;> simp_all
    let edge (d : Bool) : Used L x := ⟨place s L (.inl (v,d)),both d⟩
    have h := inj (a₁ := edge false) (a₂ := edge true)
      ((point_root s L (v,false)).trans (point_root s L (v,true)).symm)
    exact Bool.false_ne_true (congrArg (fun e : Used L x => e.val.1.2) h)

end D5.S3.Geometry.AngularReadouts.ThreeLiteralEndpoints
