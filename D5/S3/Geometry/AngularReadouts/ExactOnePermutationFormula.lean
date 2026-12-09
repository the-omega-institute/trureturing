/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePermutationFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePermutationFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit quadratic-size positive exact-one formula has exactly one satisfying assignment for each permutation. Shared cell variables indicate the entries of the permutation matrix. -/
import D5.S3.Geometry.AngularReadouts.ExactOnePrefixPath

namespace D5.S3.Geometry.AngularReadouts.ExactOnePermutationFormula
open ExactOneRookBlocks (Formula Satisfies)
open ExactOnePrefixPath (Path edge prefixBit)
set_option autoImplicit false

abbrev Line (n : ℕ) := Fin n ⊕ Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Var (n : ℕ) := Fin 2 ⊕ (Cell n ⊕ ((Line n × Fin (n+1)) × Fin 2))
abbrev Clause (n : ℕ) := Fin 1 ⊕ (Line n × (Fin (n+1) ⊕ (Fin n ⊕ Fin 2)))

def varCount (n : ℕ) := 2 + (n*n + ((n+n)*(n+1))*2)
def clauses (n : ℕ) := 1 + (n+n)*((n+1)+(n+2))
def lineIndex (n : ℕ) : Line n ≃ Fin (n+n) := finSumFinEquiv
private def sumIndex {A B : Type} {a b : ℕ} (e : A ≃ Fin a) (f : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv
private def prodIndex {A B : Type} {a b : ℕ} (e : A ≃ Fin a) (f : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv

def varIndex (n : ℕ) : Var n ≃ Fin (varCount n) :=
  sumIndex (.refl _) (sumIndex finProdFinEquiv (prodIndex (prodIndex (lineIndex n) (.refl _)) (.refl _)))
def clauseIndex (n : ℕ) : Clause n ≃ Fin (clauses n) :=
  sumIndex (.refl _) (prodIndex (lineIndex n) (sumIndex (.refl _) finSumFinEquiv))

def cell {n : ℕ} (p : Cell n) : Var n := .inr (.inl p)
def state {n : ℕ} (l : Line n) (j : Fin (n+1)) (b : Fin 2) : Var n := .inr (.inr ((l,j),b))
def atCell {n : ℕ} : Line n → Fin n → Cell n
  | .inl i,j => (i,j)
  | .inr j,i => (i,j)

/-- The anchor fixes slots 0 and 1 to false and true. Boundary clauses pin the first and last prefix. -/
def gates {n : ℕ} : Clause n → Fin 3 → Var n
  | .inl _ => ![.inl 1,.inl 0,.inl 0]
  | .inr (l,.inl j) => ![state l j 0,state l j 1,.inl 0]
  | .inr (l,.inr (.inl i)) => ![state l i.castSucc 0,cell (atCell l i),state l i.succ 1]
  | .inr (l,.inr (.inr b)) =>
    if b=0 then ![state l 0 0,.inl 1,.inl 0] else ![state l (Fin.last n) 0,.inl 0,.inl 0]

def formula (n : ℕ) : Formula (varCount n) (clauses n) :=
  fun c t => varIndex n (gates ((clauseIndex n).symm c) t)

def Valid {n : ℕ} (a : Var n → Bool) :=
  a (.inl 0)=false ∧ a (.inl 1)=true ∧ (∀ l j, a (state l j 1)= !(a (state l j 0))) ∧
  ∀ l, Path (fun i => a (cell (atCell l i))) (fun j => a (state l j 0))

private theorem triple {α : Type} (a : α → Bool) (x y z : α) :
    (∃! t, a (![x,y,z] t)=true) ↔ (a x).toNat+(a y).toNat+(a z).toNat=1 := by
  simp only [ExistsUnique,Fin.exists_fin_succ,Fin.forall_fin_succ]
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> simp_all

private theorem raw_iff {n : ℕ} (a : Var n → Bool) :
    (∀ c : Clause n, ∃! t, a (gates c t)=true) ↔ Valid a := by
  have anchor := triple a (.inl 1) (.inl 0) (.inl 0)
  have force : ∀ z o : Bool, o.toNat+z.toNat+z.toNat=1 ↔ z=false ∧ o=true := by decide
  have comp : ∀ x y : Bool, x.toNat+y.toNat+false.toNat=1 ↔ y= !x := by decide
  have start : ∀ x : Bool, x.toNat+true.toNat+false.toNat=1 ↔ x=false := by decide
  have finish : ∀ x : Bool, x.toNat+false.toNat+false.toNat=1 ↔ x=true := by decide
  have step : ∀ x y z : Bool, x.toNat+y.toNat+(!z).toNat=1 ↔ x.toNat+y.toNat=z.toNat := by decide
  constructor
  · intro h
    obtain ⟨zero,one⟩ := (force ..).mp (anchor.mp (h (.inl 0)))
    have neg (l : Line n) (j : Fin (n+1)) := (comp ..).mp (by
      simpa only [←zero] using (triple a ..).mp (h (.inr (l,.inl j))))
    refine ⟨zero,one,neg,fun l => ⟨(start _).mp ?_,(finish _).mp ?_,fun i => (step ..).mp ?_⟩⟩
    · simpa only [←zero,←one] using (triple a ..).mp (h (.inr (l,.inr (.inr 0))))
    · simpa only [←zero] using (triple a ..).mp (h (.inr (l,.inr (.inr 1))))
    · simpa only [neg] using (triple a ..).mp (h (.inr (l,.inr (.inl i))))
  · rintro ⟨zero,one,neg,paths⟩ (anc|⟨l,j|i|b⟩)
    · exact anchor.mpr ((force ..).mpr ⟨zero,one⟩)
    · apply (triple a ..).mpr
      rw [zero,comp,neg]
    · apply (triple a ..).mpr
      rw [neg,step]
      exact (paths l).2.2 i
    · fin_cases b
      · apply (triple a ..).mpr
        rw [one,zero,start]; exact (paths l).1
      · apply (triple a ..).mpr
        rw [zero,finish]; exact (paths l).2.1

theorem compiled {n : ℕ} (a : Fin (varCount n) → Bool) :
    Satisfies (formula n) a ↔ Valid (a ∘ varIndex n) := by
  rw [←raw_iff]
  exact ⟨fun h c => by simpa [formula,Function.comp_def] using h (clauseIndex n c),
    fun h c => h ((clauseIndex n).symm c)⟩

def hit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Line n → Fin n
  | .inl i => σ.symm i
  | .inr j => σ j

def assign {n : ℕ} (σ : Equiv.Perm (Fin n)) : Var n → Bool
  | .inl b => decide (b=1)
  | .inr (.inl (i,j)) => decide (i=σ j)
  | .inr (.inr ((l,j),b)) => if b=0 then prefixBit (hit σ l) j else !(prefixBit (hit σ l) j)

private theorem on_line {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Line n) (i : Fin n) :
    assign σ (cell (atCell l i))=edge (hit σ l) i := by
  cases l with
  | inl r => simp [cell,atCell,assign,edge,hit,Equiv.eq_symm_apply,eq_comm]
  | inr c => rfl

theorem valid_assign {n : ℕ} (σ : Equiv.Perm (Fin n)) : Valid (assign σ) := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun l => ?_⟩
  simp only [on_line]
  exact ExactOnePrefixPath.path_at _

theorem recover {n : ℕ} {a : Var n → Bool} (h : Valid a) : ∃ σ, assign σ=a := by
  obtain ⟨zero,one,neg,paths⟩ := h
  choose hits picked states using fun l => ExactOnePrefixPath.classify (paths l)
  have agree (i j : Fin n) : j=hits (.inl i) ↔ i=hits (.inr j) := by
    have h₁ := congrFun (picked (.inl i)) j
    have h₂ := congrFun (picked (.inr j)) i
    exact decide_eq_decide.mp (h₁.symm.trans h₂)
  let σ : Equiv.Perm (Fin n) := ⟨fun j => hits (.inr j),fun i => hits (.inl i),
    fun j => ((agree _ j).mpr rfl).symm,fun i => ((agree i _).mp rfl).symm⟩
  have hs (l : Line n) : hit σ l=hits l := by cases l <;> rfl
  refine ⟨σ,funext ?_⟩
  rintro (b|⟨i,j⟩|⟨⟨l,j⟩,b⟩)
  · fin_cases b
    · exact zero.symm
    · exact one.symm
  · exact (congrFun (picked (.inr j)) i).symm
  · fin_cases b
    · exact (hs l ▸ congrFun (states l) j).symm
    · change (!(prefixBit (hit σ l) j))=a (state l j 1)
      rw [neg,hs,←states]

noncomputable def assignments (n : ℕ) : Equiv.Perm (Fin n) ≃ {a // Satisfies (formula n) a} :=
  Equiv.ofBijective (fun σ => ⟨assign σ ∘ (varIndex n).symm,(compiled _).mpr (by
    simpa [Function.comp_def] using valid_assign σ)⟩) (by
    constructor
    · intro σ τ eq
      apply Equiv.ext
      intro j
      have same := congrArg (fun a : {a // Satisfies (formula n) a} => a.val (varIndex n (cell (σ j,j)))) eq
      simpa [Function.comp_def,cell,assign] using same.symm
    · rintro ⟨a,h⟩
      obtain ⟨σ,eq⟩ := recover ((compiled _).mp h)
      refine ⟨σ,Subtype.ext (funext fun i => ?_)⟩
      simpa [Function.comp_def] using congrFun eq ((varIndex n).symm i))

end D5.S3.Geometry.AngularReadouts.ExactOnePermutationFormula
