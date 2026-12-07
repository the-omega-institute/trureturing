/- GID: D5/S3/Geometry/AngularReadouts/GridSharedContraction
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridSharedContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summing the active selectors and their control endpoints in the exported grid recovers the product of its genuine readout tables. -/
import D5.S3.Geometry.AngularReadouts.GridSharedSites

namespace D5.S3.Geometry.AngularReadouts.GridSharedContraction
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridIncidence GridPortPartition GridSharedSites ReadoutTable
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
variable {n : ℕ}

/-- Fubini for the two independently named parts of a finite address assignment. -/
theorem sum_split {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A ⊕ B → Address) → ℚ) :
    ∑ h, f h = ∑ a : A → Address, ∑ b : B → Address, f (Sum.elim a b) := by
  let F := fun q : (A → Address) × (B → Address) => f (Sum.elim q.1 q.2)
  exact (Fintype.sum_equiv (Equiv.sumPiEquivProdPi fun _ => Address) _ F
    (fun h => congrArg f (funext (fun s => by cases s <;> rfl)))).trans (Fintype.sum_prod_type F)

private noncomputable def flatWeight (X : Cell n → ℚ) (h : Index n → Address) :=
  (∏ p : PortId n, readPort p (h (indices p).1) (h (indices p).2)) *
    ∏ c : Cell n, CenterLeafFilter.leaf (h (reader c)) (X c)

private theorem reindex (X : Cell n → ℚ) : partition X = ∑ h, flatWeight X h := by
  rw [partition_contract]
  let E := (GridSharedSites.equiv n).symm.arrowCongr (Equiv.refl Address)
  apply Fintype.sum_equiv E
  intro a
  change _ = (∏ p : PortId n, readPort p (a (GridSharedSites.equiv n (indices p).1))
    (a (GridSharedSites.equiv n (indices p).2))) * ∏ c, CenterLeafFilter.leaf (a (GridSharedSites.equiv n (reader c))) (X c)
  simp only [equiv_first,equiv_second,equiv_reader,readPort_eq,RawBilinearPort.port_eq]

private noncomputable def gateWeight (s : Selector n) (i j u : Address) : ℚ :=
  (∏ r : ↥(values.erase s.2.1.val), readPort ⟨s,.inl r⟩ i u) *
    ∏ r : ↥(values.erase s.2.2.val), readPort ⟨s,.inr (.inl r)⟩ j u

private noncomputable def line (s : Selector n) (q : Control) (u v : Address) : ℚ :=
  readPort ⟨s,.inr (.inr q)⟩ u v

private noncomputable def localWeight (s : Selector n) (i j : Address) (a : Local → Address) : ℚ :=
  gateWeight s i j (a none) * ∏ c : Control, line s c (a none) (a (some c))

private theorem local_sum (s : Selector n) (i j : Address) :
    ∑ a : Local → Address, localWeight s i j a = readCell s i j := by
  let F (q : Address × (Control → Address)) := gateWeight s i j q.1 *
    ∏ c : Control, line s c q.1 (q.2 c)
  calc
    _ = ∑ q, F q := Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Local => Address)) (localWeight s i j) F (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ b : Control → Address, gateWeight s i j u * ∏ c, line s c u (b c)) = _
      rw [← Finset.mul_sum,← Fintype.prod_sum,Fintype.prod_option]
      exact congrArg (gateWeight s i j u * ·) (mul_comm _ _)

private def dataSite (c : Cell n) : Macro n := .inr (.inr (.inr (.inr c)))

noncomputable def macroWeight (X : Cell n → ℚ) (a : Macro n → Address) :=
  (∏ t : TableId n, readTable t (a (macroEnds t).1) (a (macroEnds t).2)) *
    ∏ c : Cell n, CenterLeafFilter.leaf (a (dataSite c)) (X c)

private theorem fixed_macro (X : Cell n → ℚ) (a : Macro n → Address) :
    (∑ b : Selector n × Local → Address, flatWeight X (Sum.elim a b)) = macroWeight X a := by
  let sites (s : Selector n) := (a (macroEnds s.1).1,a (macroEnds s.1).2)
  let L (s : Selector n) (v : Local → Address) := localWeight s (sites s).1 (sites s).2 v
  let D := ∏ c : Cell n, CenterLeafFilter.leaf (a (dataSite c)) (X c)
  let F (v : Selector n → Local → Address) := (∏ s, L s (v s)) * D
  have point (b : Selector n × Local → Address) :
      flatWeight X (Sum.elim a b) = F (Function.curry b) := by
    unfold flatWeight F
    congr 1
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro s _
    change (∏ k : Factor s, _) = _
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    change _ = (_ * _) * _
    rw [mul_assoc]
    rfl
  calc
    _ = ∑ v, F v := Fintype.sum_equiv (Equiv.curry _ _ _) _ _ point
    _ = (∏ s, ∑ v, L s v) * D := by rw [Fintype.prod_sum,Finset.sum_mul]
    _ = _ := by
      dsimp only [L,sites]
      simp only [local_sum]
      unfold macroWeight
      congr 1
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro t _
      exact Fintype.prod_prod_type _

theorem partition_macro (X : Cell n → ℚ) : partition X = ∑ a, macroWeight X a := by
  let : Fintype (Macro n → Address) := inferInstance
  let : Fintype (Selector n × Local → Address) := inferInstance
  rw [reindex]
  let F (q : (Macro n → Address) × (Selector n × Local → Address)) := flatWeight X (Sum.elim q.1 q.2)
  let split := Equiv.sumPiEquivProdPi (fun _ : Index n => Address)
  calc
    _ = ∑ q, F q := Fintype.sum_equiv split (flatWeight X) F (fun h => congrArg (flatWeight X)
      (funext fun s => by cases s <;> rfl))
    _ = _ := (Fintype.sum_prod_type F).trans (Finset.sum_congr rfl (fun a _ => fixed_macro X a))

end D5.S3.Geometry.AngularReadouts.GridSharedContraction
