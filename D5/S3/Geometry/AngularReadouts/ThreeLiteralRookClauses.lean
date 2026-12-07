/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralRookClauses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralRookClauses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit cubic lists of three-literal exclusion clauses recognize nonattacking rooks and independently selectable markers on empty rows. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralRookClauses
open ThreeLiteralWireContraction
set_option autoImplicit false
variable {n q : ℕ}

abbrev Area (n : ℕ) := n*n
abbrev Half (n : ℕ) := n*(n*n)
abbrev Clauses (n : ℕ) := Half n + Half n

def cell (i j : Fin n) : Fin (Area n) := finProdFinEquiv (i,j)

private def triple (n : ℕ) : (Fin n × Fin n × Fin n) ≃ Fin (Half n) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def pair (n : ℕ) (c : Fin (Clauses n)) : Fin (Area n) × Fin (Area n) :=
  match finSumFinEquiv.symm c with
  | .inl a => let (i,j,k) := (triple n).symm a; (cell i j,cell i k)
  | .inr a => let (j,i,k) := (triple n).symm a; (cell i j,cell k j)

/-- Distinct cells get a pair of negative literals, with the second repeated.
    A coincident pair receives a tautology. -/
private def exclude (x y : Fin q) (p : Fin 3) : Lit q :=
  if p=0 then (x,false) else (y,x==y)

private theorem exclude_iff (a : Assignment q) (x y : Fin q) :
    (∃ p : Fin 3, reads a (exclude x y p) = true) ↔ (a x = true → a y = true → x=y) := by
  by_cases e : x=y
  · subst y
    cases hx : a x <;> simp [Fin.exists_fin_succ,reads,exclude,hx]
  · cases hx : a x <;> cases hy : a y <;> simp [Fin.exists_fin_succ,reads,exclude,e,hx,hy]

def board (n : ℕ) : Formula (Area n) (Clauses n) :=
  fun o => exclude (pair n o.1).1 (pair n o.1).2 o.2

def Rooks (a : Assignment (Area n)) :=
  (∀ i j k : Fin n, a (cell i j) = true → a (cell i k) = true → j=k) ∧
  (∀ j i k : Fin n, a (cell i j) = true → a (cell k j) = true → i=k)

theorem board_iff (a : Assignment (Area n)) : (toCNF (board n)).eval a = true ↔ Rooks a := by
  rw [eval_iff]
  change (∀ c, ∃ p, reads a (exclude (pair n c).1 (pair n c).2 p) = true) ↔ _
  simp_rw [exclude_iff]
  constructor
  · intro h
    constructor
    · intro i j k
      simpa only [pair,Equiv.symm_apply_apply,cell,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,true_and,and_true] using h (finSumFinEquiv (.inl (triple n (i,j,k))))
    · intro j i k
      simpa only [pair,Equiv.symm_apply_apply,cell,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,true_and,and_true] using h (finSumFinEquiv (.inr (triple n (j,i,k))))
  · intro ⟨hr,hc⟩ c
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective c
    cases a with
    | inl a =>
      obtain ⟨⟨i,j,k⟩,rfl⟩ := (triple n).surjective a
      simpa only [pair,Equiv.symm_apply_apply,cell,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,true_and,and_true] using hr i j k
    | inr a =>
      obtain ⟨⟨j,i,k⟩,rfl⟩ := (triple n).surjective a
      simpa only [pair,Equiv.symm_apply_apply,cell,EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,true_and,and_true] using hc j i k

def old (x : Fin (Area n)) : Fin (Area n+n) := finSumFinEquiv (.inl x)
def marker (i : Fin n) : Fin (Area n+n) := finSumFinEquiv (.inr i)

def markedBoard (n : ℕ) : Formula (Area n+n) (Clauses n+Area n) :=
  fun o => match finSumFinEquiv.symm o.1 with
    | .inl c => (old ((board n (c,o.2)).1),(board n (c,o.2)).2)
    | .inr e => exclude (old e) (marker (finProdFinEquiv.symm e).1) o.2

theorem marked_iff (a : Assignment (Area n+n)) :
    (toCNF (markedBoard n)).eval a = true ↔ Rooks (a ∘ old) ∧
      ∀ i j : Fin n, a (old (cell i j)) = true → a (marker i) = false := by
  rw [← board_iff,eval_iff,eval_iff]
  constructor
  · intro h
    constructor
    · intro c
      simpa [markedBoard,reads] using h (finSumFinEquiv (.inl c))
    · intro i j ht
      have hx := h (finSumFinEquiv (.inr (cell i j)))
      simp only [markedBoard,Equiv.symm_apply_apply,cell,exclude_iff] at hx
      cases hm : a (marker i)
      · rfl
      · have he := hx ht hm
        exact nomatch finSumFinEquiv.injective he
  · rintro ⟨hb,hm⟩ c
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective c
    cases v with
    | inl v => simpa [markedBoard,reads] using hb v
    | inr v =>
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
      simp only [markedBoard,Equiv.symm_apply_apply,exclude_iff]
      intro he hmark
      exact Bool.noConfusion ((hm i j he).symm.trans hmark)

end D5.S3.Geometry.AngularReadouts.ThreeLiteralRookClauses
