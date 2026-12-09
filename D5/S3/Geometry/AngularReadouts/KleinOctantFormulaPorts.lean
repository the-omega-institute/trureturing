/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFormulaPorts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFormulaPorts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number the literal occurrences of each variable in input order. A permutation of live endpoints implements the two-polarity clause and copy rings with every unused clause port pinned to zero. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCopyChart
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFormulaPorts
open ExactOneRookBlocks KleinOctantExactOne
set_option autoImplicit false
variable {v m : ℕ}

abbrev Occ (m : ℕ) := Fin m × Fin 3

def variableAt (F : Formula v m) (k : Fin (m*3)) := F (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
def occurrences (F : Formula v m) (x : Fin v) :=
  Finset.univ.filter (fun k => variableAt F k=x)
abbrev degree (F : Formula v m) (x : Fin v) := (occurrences F x).card

def fiber (F : Formula v m) (x : Fin v) : Fin (degree F x) ≃ {k // variableAt F k=x} :=
  ((occurrences F x).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivProp (by funext k; simp [occurrences]))

def occurrence (F : Formula v m) : (Σ x, Fin (degree F x)) ≃ Occ m :=
  (Equiv.sigmaCongrRight (fiber F)).trans ((Equiv.sigmaFiberEquiv (variableAt F)).trans finProdFinEquiv.symm)

theorem owner (F : Formula v m) (o : Occ m) : ((occurrence F).symm o).1=F o.1 o.2 := by
  change variableAt F (finProdFinEquiv o)=_
  simp [variableAt]

/-- At a copy station the tap is its first port. The three through ports
    either join the same station or (last port) the cyclic successor. -/
inductive Live (F : Formula v m) where
  | clause (o : Occ m)
  | tap (s : Σ x, Fin (degree F x))
  | root (x : Fin v)
  | through (x : Fin v) (k : Fin (degree F x+1)) (r : Fin 3)

def shift (F : Formula v m) (x : Fin v) (r : Fin 3) : Equiv.Perm (Fin (degree F x+1)) :=
  if r=2 then finRotate _ else Equiv.refl _

def partner (F : Formula v m) : Equiv.Perm (Live F) where
  toFun
    | .clause o => .tap ((occurrence F).symm o)
    | .tap s => .clause (occurrence F s)
    | .root x => .root x
    | .through x k r => .through x (shift F x r k) r
  invFun
    | .clause o => .tap ((occurrence F).symm o)
    | .tap s => .clause (occurrence F s)
    | .root x => .root x
    | .through x k r => .through x ((shift F x r).symm k) r
  left_inv p := by cases p <;> simp
  right_inv p := by cases p <;> simp

def slots : Fin 3 → Site := ![(false,false),(false,true),(true,false)]
def spare : Site := (true,true)
def tracks : Fin 3 → Site := ![(false,true),(true,false),(true,true)]
abbrev Node (F : Formula v m) := Fin m ⊕ (Σ x, Fin (degree F x+1))

theorem count_nodes (F : Formula v m) : Fintype.card (Node F)=4*m+v := by
  have h := Fintype.card_congr (occurrence F)
  simp only [Occ,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] at h
  simp only [Node,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  omega

def address (F : Formula v m) : Live F → Node F × Site
  | .clause o => (.inl o.1,slots o.2)
  | .tap s => (.inr ⟨s.1,s.2.succ⟩,(false,false))
  | .root x => (.inr ⟨x,0⟩,(false,false))
  | .through x k r => (.inr ⟨x,k⟩,tracks r)

def lookup (F : Formula v m) : Node F → Site → Option (Live F)
  | .inl c,(false,false) => some (.clause (c,0))
  | .inl c,(false,true) => some (.clause (c,1))
  | .inl c,(true,false) => some (.clause (c,2))
  | .inl _,(true,true) => none
  | .inr ⟨x,k⟩,(false,false) => Fin.cases (some (.root x)) (fun t => some (.tap ⟨x,t⟩)) k
  | .inr ⟨x,k⟩,(false,true) => some (.through x k 0)
  | .inr ⟨x,k⟩,(true,false) => some (.through x k 1)
  | .inr ⟨x,k⟩,(true,true) => some (.through x k 2)

theorem lookup_address (F : Formula v m) (p : Live F) : (lookup F).uncurry (address F p)=some p := by
  cases p with
  | clause o => rcases o with ⟨c,t⟩; fin_cases t <;> rfl
  | root x => rfl
  | tap s => rcases s with ⟨x,k⟩; simp [address,lookup,Function.uncurry]
  | through x k r => fin_cases r <;> rfl

theorem injective_address (F : Formula v m) : Function.Injective (address F) := by
  intro p q h
  exact Option.some.inj (((lookup_address F p).symm.trans (congrArg (lookup F).uncurry h)).trans (lookup_address F q))

theorem coverage (F : Formula v m) (p : Node F × Site) :
    (∃ c, p=(.inl c,spare)) ∨ ∃ h, address F h=p := by
  rcases p with ⟨c|⟨x,k⟩,a,b⟩
  · cases a <;> cases b
    · exact Or.inr ⟨.clause (c,0),rfl⟩
    · exact Or.inr ⟨.clause (c,1),rfl⟩
    · exact Or.inr ⟨.clause (c,2),rfl⟩
    · exact Or.inl ⟨c,rfl⟩
  · right
    cases a <;> cases b
    · refine Fin.cases ⟨.root x,rfl⟩ (fun j => ⟨.tap ⟨x,j⟩,rfl⟩) k
    · exact ⟨.through x k 0,rfl⟩
    · exact ⟨.through x k 1,rfl⟩
    · exact ⟨.through x k 2,rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantFormulaPorts
