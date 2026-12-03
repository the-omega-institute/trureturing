/- GID: D5/S3/Observer/Conditioning/BooleanCubePhaseMajority
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/BooleanCubePhaseMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact agreement on a Boolean cube is optimized by an affine sign character among unrestricted complex multiplicative fits. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.BooleanCubePhaseMajority

abbrev Address (n : ℕ) := Finset (Fin n)

/-- The Boolean role encoding by real signs. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- A freely fitted multiplicative phase on each bit, with a separate common origin. -/
structure Fit (n : ℕ) where
  target : Address n → Bool
  offset : ℂ
  slopes : Fin n → ℂ

/-- Multiplicative phase predicted at one address. -/
def output {n : ℕ} (f : Fit n) (x : Address n) : ℂ := f.offset*∏ i ∈ x,f.slopes i

private def hits {n : ℕ} (f : Fit n) : Finset (Address n) := by
  classical
  exact Finset.univ.filter fun x => output f x=sign (f.target x)

/-- Count of addresses at which the full complex reading equals the role sign. -/
def agreement {n : ℕ} (f : Fit n) : ℕ := (hits f).card

/-- An affine sign character uses signs for the common factor and every coordinate. -/
def isSign (z : ℂ) : Prop := z=1 ∨ z= -1

/-- Refit the same role table using the given offset and bit factors. -/
def refit {n : ℕ} (f : Fit n) (c : ℂ) (g : Fin n → ℂ) : Fit n := ⟨f.target,c,g⟩

private def flip {n : ℕ} (i : Fin n) (x : Address n) : Address n :=
  if i∈x then x.erase i else insert i x

private theorem twice {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  by_cases h : i∈x
  · simp [flip,h,Finset.insert_erase h]
  · simp [flip,h]

private theorem edge {n : ℕ} (S : Finset (Address n)) (i : Fin n)
    (majority : Fintype.card (Address n)<2*S.card) : ∃ x∈S, flip i x∈S := by
  classical
  by_contra! none
  have dis : Disjoint S (S.image (flip i)) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact none x hx hy
  have h := Finset.card_le_univ (S∪S.image (flip i))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (twice i).injective] at h
  omega

private theorem sign_of_bool (b : Bool) : isSign (sign b) := by cases b <;> simp [isSign,sign]
private theorem sign_mul {x y : ℂ} (hx : isSign x) (hy : isSign y) : isSign (x*y) := by
  rcases hx with rfl|rfl <;> simpa [isSign,neg_eq_iff_eq_neg,or_comm] using hy
private theorem sign_factor {x y : ℂ} (hx : isSign x) (h : isSign (x*y)) : isSign y := by
  rcases hx with rfl|rfl <;> simpa [isSign,neg_eq_iff_eq_neg,or_comm] using h

private theorem signs {n : ℕ} (f : Fit n) (majority : Fintype.card (Address n)<2*agreement f) :
    isSign f.offset ∧ ∀ i, isSign (f.slopes i) := by
  classical
  have valid {x : Address n} (h : x∈hits f) : isSign (output f x) := by
    rw [(Finset.mem_filter.mp h).2]
    exact sign_of_bool _
  have coord (i : Fin n) : isSign (f.slopes i) := by
    obtain ⟨x,hx,hy⟩ := edge (hits f) i majority
    by_cases h : i∈x
    · have eq : output f x=output f (x.erase i)*f.slopes i := by
        change f.offset*(∏ j ∈ x, f.slopes j)=_
        rw [←Finset.insert_erase h, Finset.prod_insert (Finset.notMem_erase i x)]
        simp [output]; ring
      have hy' : x.erase i∈hits f := by simpa [flip,h] using hy
      exact sign_factor (valid hy') (eq ▸ valid hx)
    · have eq : output f (insert i x)=output f x*f.slopes i := by
        simp [output,Finset.prod_insert h];ring
      have hy' : insert i x∈hits f := by simpa [flip,h] using hy
      exact sign_factor (valid hx) (eq ▸ valid hy')
  refine ⟨?_,coord⟩
  have nonempty : (hits f).Nonempty := Finset.card_pos.mp (by change _<2*(hits f).card at majority;omega)
  obtain ⟨x,hx⟩ := nonempty
  have prodSign (A : Address n) : isSign (∏ i ∈ A,f.slopes i) := by
    induction A using Finset.induction_on with
    | empty => simp [isSign]
    | insert i s hi ih => rw [Finset.prod_insert hi];exact sign_mul (coord i) ih
  exact sign_factor (prodSign x) (by simpa only [output,mul_comm] using valid hx)

private theorem baseline {n : ℕ} (f : Fit n) :
    agreement (refit f 1 (fun _ => 1)) + agreement (refit f (-1) (fun _ => 1)) =
      Fintype.card (Address n) := by
  classical
  have members (b : Bool) :
      hits (refit f (sign b) (fun _=>1))=Finset.univ.filter fun x => f.target x=b := by
    ext x
    cases h : f.target x <;> cases b <;> norm_num [hits,output,refit,sign,h]
  have pos := members false
  have neg := members true
  change hits (refit f 1 (fun _=>1))=_ at pos
  change hits (refit f (-1) (fun _=>1))=_ at neg
  rw [agreement,agreement,pos,neg]
  have partition := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => f.target x=false)
  simpa using partition

/-- Every fit with a strict majority of exact matches has sign offset and sign bit factors.
Every complex fit is weakly dominated on its own role table by such an affine sign fit. -/
theorem signed_fit_dominates {n : ℕ} (f : Fit n) :
    (Fintype.card (Address n)<2*agreement f → isSign f.offset ∧ ∀ i, isSign (f.slopes i)) ∧
    ∃ (c : ℂ) (g : Fin n → ℂ), isSign c ∧ (∀ i,isSign (g i)) ∧
      agreement f ≤ agreement (refit f c g) := by
  refine ⟨signs f,?_⟩
  by_cases h : Fintype.card (Address n)<2*agreement f
  · obtain ⟨c,g⟩ := signs f h
    exact ⟨f.offset,f.slopes,c,g,le_rfl⟩
  · have sum := baseline f
    by_cases p : agreement f≤agreement (refit f 1 (fun _=>1))
    · exact ⟨1,fun _=>1,Or.inl rfl,fun _=>Or.inl rfl,p⟩
    · exact ⟨-1,fun _=>1,Or.inr rfl,fun _=>Or.inl rfl,by omega⟩

end D5.S3.Observer.Conditioning.BooleanCubePhaseMajority
