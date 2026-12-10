/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClauseClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClauseClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Build the Boolean-sum circuit for both literal weights of an independent-set two-CNF. On marked rook boards the witness puts this family in rational VNP and the imported permanent lower bound transfers at unchanged gate budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClausePermanent
import D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClauseClasses
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATFirstTrueTwoClauseGraph (formula vertex literal_sum)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATFirstTrueTwoClausePermanent (board transfer)
open DiagonalSlotRooks (Edges independent boardEdges)
set_option autoImplicit false
variable {n : ℕ}
abbrev Vars (es : Edges n) := Label (formula es) ⊕ Fin n

private noncomputable def bit (es : Edges n) (i : Fin n) : MvPolynomial (Vars es) ℚ := X (.inr i)
private noncomputable def entry (es : Edges n) (i : Fin n) (b : Bool) : MvPolynomial (Vars es) ℚ :=
  X (.inl (vertex es i,b))
private noncomputable def chooseWeight (es : Edges n) (i : Fin n) :=
  bit es i * entry es i true + (1-bit es i)*entry es i false
private noncomputable def edgeFactor (es : Edges n) (e : Fin n × Fin n) :=
  1-bit es e.1*bit es e.2

noncomputable def witness (es : Edges n) := (∏ i,chooseWeight es i)*(∏ e∈es,edgeFactor es e)

private theorem complement {X : Type} {p : MvPolynomial X ℚ} {s d : ℕ} (hp : Nc.CSize p s d) :
    Nc.CSize (1-p) (s+4) d := by
  have neg := (Nc.CSize.const (-1:ℚ)).mul hp
  have one := (Nc.CSize.const (X:=X) (1:ℚ)).mono (s':=1) (d':=d) le_rfl (Nat.zero_le _)
  simp only [Nat.zero_add] at neg
  have h := one.add neg
  simpa only [map_one,map_neg,neg_one_mul,sub_eq_add_neg,show 1+(1+s+1)+1=s+4 by omega] using h

theorem witness_size (es : Edges n) : Nc.CSize (witness es) (12*n+8*es.card+3) (2*n+2*es.card) := by
  have each (i : Fin n) : Nc.CSize (chooseWeight es i) 11 2 :=
    ((Nc.CSize.var _).mul (Nc.CSize.var _)).add ((complement (Nc.CSize.var _)).mul (Nc.CSize.var _))
  have edge (e : Fin n × Fin n) : Nc.CSize (edgeFactor es e) 7 2 :=
    complement ((Nc.CSize.var _).mul (Nc.CSize.var _))
  have h := (Nc.CSize.prod univ fun i _ => each i).mul (Nc.CSize.prod es fun e _ => edge e)
  simp only [card_univ,Fintype.card_fin] at h
  exact h.mono (by omega) (by omega)

private noncomputable def pick (es : Edges n) (b : Fin n → Bool) := ∏ i, (X (vertex es i,b i) : MvPolynomial _ ℚ)

private theorem term (es : Edges n) (b : Fin n → Bool) :
    aeval (Sum.elim X (fun i => if b i then 1 else 0)) (witness es)=
      if independent es b then pick es b else 0 := by
  let ev := aeval (R:=ℚ) (Sum.elim (X : Label (formula es) → MvPolynomial _ ℚ)
    (fun i => if b i then 1 else 0))
  have chosen (i : Fin n) : ev (chooseWeight es i)=X (vertex es i,b i) := by
    cases h : b i <;> simp [ev,chooseWeight,bit,entry,h]
  have edge (e : Fin n × Fin n) : ev (edgeFactor es e)=if b e.1=true ∧ b e.2=true then 0 else 1 := by
    cases h : b e.1 <;> cases j : b e.2 <;> simp [ev,edgeFactor,bit,h,j]
  change ev (witness es)=_
  rw [witness,map_mul,map_prod,map_prod]
  simp_rw [chosen,edge]
  by_cases h : independent es b
  · rw [ite_eq_left h,prod_eq_one (f:=fun e => if b e.1=true ∧ b e.2=true then (0 : MvPolynomial _ ℚ) else 1)
      (fun e he => ite_eq_right (h e he)),mul_one]
    rfl
  · obtain ⟨e,inSet,he⟩ : ∃ e∈es,b e.1=true ∧ b e.2=true := by
      simpa only [independent,not_forall,exists_prop,not_not] using h
    rw [ite_eq_right h,prod_eq_zero (f:=fun e => if b e.1=true ∧ b e.2=true then (0 : MvPolynomial (Label (formula es)) ℚ) else 1) inSet (ite_eq_left he),mul_zero]

theorem boolean_sum (es : Edges n) : modelSum (formula es)=∑ b : Fin n → Bool,
    aeval (Sum.elim X (fun i => if b i then 1 else 0)) (witness es) := by
  classical
  simp_rw [term]
  rw [literal_sum,←sum_filter]
  exact (sum_subtype _ (fun _ => by simp) (pick es)).symm

noncomputable def family : Statement.Family ℚ where
  vars k := Label (board k)
  fin k := inferInstanceAs (Fintype (Label (board k)))
  poly k := modelSum (board k)

theorem member : family ∈ Statement.VNP ℚ := by
  unfold family
  refine ⟨fun k => ThreeLiteralRookClauses.Area k+k,fun k => witness (boardEdges k),⟨10^10,?_⟩,?_⟩
  swap
  · intro k
    dsimp only
    exact boolean_sum (boardEdges k)
  intro k
  let es := boardEdges k
  have card : Fintype.card (Vars es)=3*(k*k+k) := by
    have v := Fintype.card_congr (vertex es)
    simp only [Fintype.card_fin] at v
    simp only [Vars,Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,←v,ThreeLiteralRookClauses.Area]
    ring
  have edge : es.card≤2*k^3+k^2 := DiagonalSlotRooks.board_edge_bound k
  have bound := GuardedPaletteWitness.cubic_bound k
  have small : 12*(k*k+k)+8*es.card+3 ≤ 10^9*(k+1)^3 := by
    nlinarith only [edge,Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
  have cap := small.trans bound
  have h := witness_size es
  change Nc.CSize _ (12*(k*k+k)+8*es.card+3) (2*(k*k+k)+2*es.card) at h
  exact ⟨card.trans_le (by omega),h.2.trans (by omega),h.1.mono cap⟩

theorem quantitative : ∃ k₀, ∀ k≥k₀, ∀ s, Statement.Computes (family.poly k) s →
    Statement.Beyond (1/1600^2) k s := by
  unfold family
  dsimp only
  obtain ⟨k₀,lower⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨k₀,fun k hk s hs => lower k hk s (transfer (k:=k) hs)⟩

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  refine ⟨member,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨k₀,lower⟩ := quantitative
  obtain ⟨k,hk,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) k₀ d
  exact small (lower k hk _ (hd k).2.2)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClauseClasses
