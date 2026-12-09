/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRookRoots
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRookRoots
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single positive exact-one clause per conflict edge encodes independent sets with unique slack values. The marked rook graph gives a signed coordinate projection of uniform chart root weights to the permanent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUniformFormula
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRookRoots
open ExactOneRookBlocks DiagonalSlotRooks ThreeLiteralRookClauses
set_option autoImplicit false
variable {n : ℕ}

def ordered (es : Edges n) := Finset.univ.filter (fun k : Fin (n*n) => finProdFinEquiv.symm k ∈ es)
abbrev len (es : Edges n) := (ordered es).card

def endpoints (es : Edges n) (j : Fin (len es)) : Fin n × Fin n :=
  finProdFinEquiv.symm ((ordered es).orderIsoOfFin rfl j).val

theorem member (es : Edges n) (j : Fin (len es)) : endpoints es j∈es :=
  (Finset.mem_filter.mp (((ordered es).orderIsoOfFin rfl j).property)).2

theorem covers (es : Edges n) (e : Fin n × Fin n) (he : e∈es) : ∃ j, endpoints es j=e := by
  let k : ordered es := ⟨finProdFinEquiv e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using he⟩⟩
  exact ⟨((ordered es).orderIsoOfFin rfl).symm k,by simp [endpoints,k]⟩

theorem length_eq (es : Edges n) : len es=es.card := by
  have eq : ordered es=es.image finProdFinEquiv := by
    ext k
    simp only [ordered,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun h => ⟨_,h,finProdFinEquiv.apply_symm_apply k⟩,fun ⟨e,he,h⟩ => h ▸ by simpa using he⟩
  rw [len,eq,Finset.card_image_of_injective _ finProdFinEquiv.injective]

def orig (es : Edges n) (x : Fin n) : Fin (n+len es) := finSumFinEquiv (.inl x)
def slack (es : Edges n) (j : Fin (len es)) : Fin (n+len es) := finSumFinEquiv (.inr j)

def formula (es : Edges n) : Formula (n+len es) (len es) := fun j =>
  ![orig es (endpoints es j).1,orig es (endpoints es j).2,slack es j]

private theorem truth (a b c : Bool) :
    (∃! t : Fin 3, (![a,b,c] : Fin 3 → Bool) t=true) ↔ ¬(a=true ∧ b=true) ∧ c= !(a || b) := by
  unfold ExistsUnique
  revert a b c
  decide +kernel

def extend (es : Edges n) (a : Fin n → Bool) : Fin (n+len es) → Bool :=
  Sum.elim a (fun j => !(a (endpoints es j).1 || a (endpoints es j).2)) ∘ finSumFinEquiv.symm

private theorem clause (es : Edges n) (a : Fin (n+len es) → Bool) (j : Fin (len es)) :
    (∃! t, a (formula es j t)=true) ↔ ¬(a (orig es (endpoints es j).1)=true ∧ a (orig es (endpoints es j).2)=true) ∧
      a (slack es j)= !(a (orig es (endpoints es j).1) || a (orig es (endpoints es j).2)) := by
  have tab : (fun t => a (formula es j t))=![a (orig es (endpoints es j).1),a (orig es (endpoints es j).2),a (slack es j)] := by
    funext t; fin_cases t <;> rfl
  convert truth (a (orig es (endpoints es j).1)) (a (orig es (endpoints es j).2)) (a (slack es j)) using 2
  exact congrArg (fun f t => f t=true) tab

def solutions (es : Edges n) : {a : Fin n → Bool // independent es a} ≃ {a // Satisfies (formula es) a} where
  toFun a := ⟨extend es a.val,fun j => (clause ..).mpr (by
    simp only [extend,orig,slack,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    exact ⟨a.property _ (member es j),True.intro⟩)⟩
  invFun a := ⟨a.val ∘ orig es,fun e he => by
    obtain ⟨j,rfl⟩ := covers es e he
    exact ((clause ..).mp (a.property j)).1⟩
  left_inv a := Subtype.ext (funext (fun x => by simp [extend,orig]))
  right_inv a := by
    apply Subtype.ext
    funext x
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective x
    rcases i with i|j
    · simp [extend,orig]
    · simpa [extend,slack] using ((clause ..).mp (a.property j)).2.symm

def weights {R : Type*} [One R] (es : Edges n) (w : Fin n → R) (i : Fin (n+len es)) (b : Bool) :=
  Sum.elim (fun j => if b then w j else 1) (fun _ => 1) (finSumFinEquiv.symm i)

noncomputable local instance assnType (es : Edges n) : Fintype {a // Satisfies (formula es) a} := Fintype.ofFinite _

theorem partition {R : Type*} [CommSemiring R] (es : Edges n) (w : Fin n → R) :
    KleinOctantUniformFormula.value (formula es) (weights es w)=
      ∑ a : {a : Fin n → Bool // independent es a}, ∏ i, if a.val i then w i else 1 := by
  rw [KleinOctantUniformFormula.weighted,←(solutions es).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i, weights es w i (extend es a.val i))=_
  rw [←finSumFinEquiv.prod_comp (fun i => weights es w i (extend es a.val i)),Fintype.prod_sum_type]
  simp [weights,extend]

theorem projection {R : Type*} [CommRing R] [Algebra ℚ R] {q : ℕ} (A : Matrix (Fin q) (Fin q) R) :
    KleinOctantUniformFormula.value (formula (boardEdges q))
      (weights (boardEdges q) (ThreeLiteralReverseProjection.substitution A))=A.permanent := by
  rw [partition,independent_permanent]

end D5.S3.Geometry.AngularReadouts.KleinOctantRookRoots
