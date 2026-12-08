/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotDirectedGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotDirectedGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each directed input edge owns one pair of source variables in an exact three-slot projection of the labeled graph coloring polynomial. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotNormalization

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotDirectedGraph
open VisibleGraphWalk SharedColorConnector RawGateColorCount RawThreeColorPalette VisibleWalkThreeColor
open MvPolynomial FreeSlotPolynomial ThreeSlotNormalization
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def sequence (es : Edges n) (j : Fin (period es+1)) := visit (pos es) (walk es) j.val

def anchor (es : Edges n) (v : Sites n) : Fin (period es+1) :=
  (firstVisit (walk es) (covers es) (show 0<1 by decide) v).cast (by simp)

theorem represents (es : Edges n) (v : Sites n) : sequence es (anchor es v)=v :=
  first_rep (pos es) (walk es) (covers es) (show 0<1 by decide) v

def owner (es : Edges n) (j : Fin (period es)) : Option (Fin es.length) :=
  if h : j.val%12=2 ∧ 1+n≤j.val/12 ∧ j.val/12<1+n+es.length then
    some ⟨j.val/12-(1+n),by omega⟩ else none

theorem owned (es : Edges n) (j : Fin (period es)) (i : Fin es.length) :
    owner es j=some i ↔ j=edgeRead es i := by
  unfold owner
  split
  · simp only [Option.some.injEq,Fin.ext_iff,edgeRead]
    omega
  · rename_i h
    constructor
    · intro eq; cases eq
    · rintro rfl
      exfalso; apply h; simp [edgeRead,Nat.mul_add_div]

def routed (es : Edges n) (x : Fin es.length → R) (j : Fin (period es)) : R :=
  (owner es j).elim 1 x


def weight (es : Edges n) (x y : Fin es.length → R) (c : Fin n → Fin 3) :=
  ∏ i : Fin es.length, ThreeSlotDirectionCopy.ternary (x i) (y i) (c (es.get i).1) (c (es.get i).2)

def partition (es : Edges n) (x y : Fin es.length → R) :=
  ∑ c : Three es, weight es x y c.val

private def stepWeight (es : Edges n) (x y : Fin es.length → R) (c : Sites n → Fin 3) (j : Fin (period es)) :=
  ThreeSlotDirectionCopy.ternary (routed es x j) (routed es y j) (c (sequence es j.castSucc)) (c (sequence es j.succ))

omit [Algebra ℚ R] in
private theorem proper_weight (es : Edges n) (x y : Fin es.length → R) (c : Ternary (pos es) (walk es)) :
    (∏ j : Fin (period es), stepWeight es x y c.val j)=weight es x y ((SharedColorConnector.ternary es c).2.val) := by
  classical
  have inj : Function.Injective (edgeRead es) := by
    intro i j eq
    have h := congrArg Fin.val eq
    simp only [edgeRead] at h
    exact Fin.ext (by omega)
  let ids := Finset.univ.image (edgeRead es)
  have off (j : Fin (period es)) (out : j∉ids) : stepWeight es x y c.val j=1 := by
    have unmarked : owner es j=none := by
      cases eq : owner es j with
      | none => rfl
      | some i => exact False.elim (out (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,((owned es j i).mp eq).symm⟩))
    have diff : ∀ a b : Fin 3, a≠b → b-a=1 ∨ b-a=2 := by decide
    have h := diff _ _ (c.property.2 j)
    rcases h with h|h <;> simp [stepWeight,sequence,routed,unmarked,ThreeSlotDirectionCopy.ternary,h]
  rw [← Finset.prod_subset ids.subset_univ (fun j _ => off j)]
  unfold ids
  rw [Finset.prod_image inj.injOn]
  apply Finset.prod_congr rfl
  intro i _
  have endpoints := read_endpoints es i
  have src : sequence es (edgeRead es i).castSucc=merge (VisibleColorConnector.original (es.get i).1) :=
    congrArg merge endpoints.1
  have dst : sequence es (edgeRead es i).succ=merge (VisibleColorConnector.original (es.get i).2) :=
    congrArg merge endpoints.2
  simp only [stepWeight,routed,(owned _ _ _).2 rfl,Option.elim_some,src,dst]
  rfl

omit [Algebra ℚ R] in
theorem sum_walk (es : Edges n) (x y : Fin es.length → R) :
    (∑ c : Sites n → Fin 3, if c (sequence es 0)=1 then ∏ j, stepWeight es x y c j else 0) =
      2 * partition es x y := by
  classical
  let valid := fun c : Sites n → Fin 3 => c (visit (pos es) (walk es) 0)=1 ∧
    ∀ j : Fin (period es), c (visit (pos es) (walk es) j.val)≠c (visit (pos es) (walk es) (j.val+1))
  let W := fun c : Sites n → Fin 3 => ∏ j, stepWeight es x y c j
  have filter : (∑ c, if c (sequence es 0)=1 then W c else 0)=∑ c, if valid c then W c else 0 := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases root : c (sequence es 0)=1
    · by_cases good : valid c
      · simp [good,root]
      · obtain ⟨j,eq⟩ : ∃ j : Fin (period es), c (sequence es j.castSucc)=c (sequence es j.succ) := by
          by_contra! h
          exact good ⟨root,h⟩
        simp only [root,good,ite_false,ite_true]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [stepWeight,eq,ThreeSlotDirectionCopy.ternary])
    · have bad : ¬valid c := fun h => root h.1
      simp [root,bad]
  change (∑ c, if c (sequence es 0)=1 then W c else 0)=_
  rw [filter,← Finset.sum_filter,Finset.sum_subtype (p:=valid) _ (fun _ => by simp)]
  change (∑ c : Ternary (pos es) (walk es), ∏ j, stepWeight es x y c.val j)=_
  simp only [proper_weight]
  simpa [partition,two_nsmul,two_mul] using (weighted es (fun c => weight es x y c.val))

def normal (es : Edges n) : ℚ := (2*factor (period es) (2+3*n))⁻¹

def substitution (es : Edges n) (x y : Fin es.length → R) :=
  labels (normal es) (routed es x) (routed es y)

def checks (es : Edges n) := ThreeSlotDirectionTape.checks (sequence es) (anchor es)

theorem resources (es : Edges n) :
    3*(8*period es)=288*(1+n+es.length) ∧ (checks es).length=288*(1+n+es.length)+1 := by
  have h := ThreeSlotDirectionTape.resources (sequence es) (anchor es)
  have sz : 24*period es=288*(1+n+es.length) := by rw [period,size]; ring
  exact ⟨h.1.trans sz,h.2.trans (congrArg (·+1) sz)⟩

theorem projection (es : Edges n) (x y : Fin es.length → R) :
    aeval (substitution es x y) (unrestricted (3*(8*period es)) (checks es))=partition es x y := by
  rw [substitution,checks,scaled _ _ (represents es)]
  have posn := pos es
  have card : Fintype.card (Sites n)=2+3*n := by simp [Sites,Nat.mul_comm]
  simp only [card,ite_eq_right (Nat.ne_of_gt posn)]
  change _ * (∑ c : Sites n → Fin 3, if c (sequence es 0)=1 then ∏ j, stepWeight es x y c j else 0)=_
  rw [sum_walk,← mul_assoc]
  have k : normal es * factor (period es) (2+3*n) * 2=1 := by
    unfold normal
    have h : factor (period es) (2+3*n)≠0 := by unfold ThreeSlotNormalization.factor; positivity
    field_simp
  have unit : algebraMap ℚ R (normal es * factor (period es) (2+3*n)) * 2=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℚ R) k
  rw [unit,one_mul]

theorem images (es : Edges n) (x y : Fin es.length → R) (p : Fin (3*(8*period es)) × Name) :
    substitution es x y p=0 ∨ substitution es x y p=1 ∨ substitution es x y p=algebraMap ℚ R (normal es) ∨
      ∃ i, substitution es x y p=x i ∨ substitution es x y p=y i := by
  obtain zero|one|constant|⟨j,h⟩ := ordinary (normal es) (routed es x) (routed es y) p
  · exact Or.inl zero
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr (Or.inl constant))
  · cases eq : owner es j with
    | none => exact Or.inr (Or.inl (by simpa [routed,eq,substitution] using h))
    | some i => exact Or.inr (Or.inr (Or.inr ⟨i,by simpa [routed,eq,substitution] using h⟩))

open scoped Classical in
theorem unweighted (es : Edges n) :
    aeval (substitution es (fun _ => (1:ℚ)) (fun _ => 1)) (unrestricted (3*(8*period es)) (checks es)) =
      Nat.card (Three es) := by
  rw [projection]
  have unit (c : Three es) (i : Fin es.length) : ThreeSlotDirectionCopy.ternary (1:ℚ) 1
      (c.val (es.get i).1) (c.val (es.get i).2)=1 := by
    have h := c.property (es.get i) (List.get_mem ..)
    exact (show ∀ a b : Fin 3, a≠b → ThreeSlotDirectionCopy.ternary (1:ℚ) 1 a b=1 by decide) _ _ h
  simp only [partition,weight,unit,Finset.prod_const_one,Nat.card_eq_fintype_card]
  simp

end D5.S3.Geometry.AngularReadouts.ThreeSlotDirectedGraph
