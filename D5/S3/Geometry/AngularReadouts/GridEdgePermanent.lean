/- GID: D5/S3/Geometry/AngularReadouts/GridEdgePermanent
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridEdgePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary edge partition function on the explicit angular grid equals the rational permanent, including the empty grid and the Boolean Hall criterion. -/
import D5.S3.Geometry.AngularReadouts.GridSharedContraction

namespace D5.S3.Geometry.AngularReadouts.GridEdgePermanent
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open AngularTileGrid GridIncidence GridSharedSites GridSharedContraction
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
variable {n : ℕ}

private def independent {A B : Type*} (f : (A → Address) → ℚ) (g : (B → Address) → ℚ)
    (h : A ⊕ B → Address) := f (fun a => h (.inl a)) * g (fun b => h (.inr b))

private theorem independent_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A → Address) → ℚ) (g : (B → Address) → ℚ) :
    (∑ h, independent f g h) = (∑ a, f a) * ∑ b, g b := by
  exact (sum_split (independent f g)).trans (Finset.sum_mul_sum _ _ _ _).symm

private theorem four_sums {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : (A → Address) → ℚ) (g : (B → Address) → ℚ) (h : (C → Address) → ℚ) (d : (D → Address) → ℚ) :
    (∑ a, independent f (independent g (independent h d)) a) =
      (∑ a, f a) * ((∑ a, g a) * ((∑ a, h a) * ∑ a, d a)) := by
  rw [independent_sum f,independent_sum g,independent_sum h]

private noncomputable def wire (a : Wire n → Address) (w : Wire n) (v : Address) :=
  readTable (.inl w) (a w) v

private noncomputable def boundary (a : Wire n → Address) (q : Boundary n) (v : Address) :=
  readTable (.inr (.inl q)) (a (endpoint q)) v

private noncomputable def tile (a : Wire n → Address) (c : Cell n) (t u : Address) :=
  readTable (.inr (.inr (.inl c))) t u *
    ∏ k : Fin 5, readTable (.inr (.inr (.inr (.inl (c,k))))) t (a (incident id c.1 c.2 k))

private noncomputable def data (a : Wire n → Address) (X : Cell n → ℚ) (c : Cell n) (v : Address) :=
  readTable (.inr (.inr (.inr (.inr c)))) (a (.inl c)) v * CenterLeafFilter.leaf v (X c)

private noncomputable def grouped (X : Cell n → ℚ) (a : Wire n → Address) :=
  independent (fun u => ∏ w, wire a w (u w))
    (independent (fun u => ∏ q, boundary a q (u q))
      (independent (fun u => ∏ c, tile a c (u (c,false)) (u (c,true)))
        (fun u => ∏ c, data a X c (u c))))

private theorem regroup (X : Cell n → ℚ) (m : Macro n → Address) :
    macroWeight X m = grouped X (fun w => m (.inl w)) (fun r => m (.inr r)) := by
  unfold macroWeight grouped independent wire boundary tile data
  simp only [Fintype.prod_sum_type,Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type (fun q : Cell n × Fin 5 =>
    readTable (.inr (.inr (.inr (.inl q)))) (m (macroEnds (.inr (.inr (.inr (.inl q))))).1)
      (m (macroEnds (.inr (.inr (.inr (.inl q))))).2))]
  dsimp [macroEnds]
  ac_rfl

private theorem tile_sum (a : Wire n → Address) :
    (∑ h : Cell n × Bool → Address, ∏ c, tile a c (h (c,false)) (h (c,true))) =
    ∏ c : Cell n, ∑ t : Address, ∑ u : Address, tile a c t u := by
  let f (c : Cell n) (v : Bool → Address) := tile a c (v false) (v true)
  calc
    _ = ∑ h : Cell n → Bool → Address, ∏ c, f c (h c) :=
      Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun _ => rfl)
    _ = ∏ c, ∑ v, f c v := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro c _
      let F (q : Address × Address) := tile a c q.1 q.2
      exact (Fintype.sum_equiv (Equiv.boolArrowEquivProd Address) (f c) F (fun _ => rfl)).trans
        (Fintype.sum_prod_type F)

private theorem grouped_sum (a : Wire n → Address) (X : Cell n → ℚ) :
    (∑ h, grouped X a h) =
      (∏ w, ∑ v, wire a w v) * ((∏ q, ∑ v, boundary a q v) *
      ((∏ c, ∑ t, ∑ u, tile a c t u) * ∏ c, ∑ v, data a X c v)) := by
  let W (u : Wire n → Address) := ∏ w, wire a w (u w)
  let B (u : Boundary n → Address) := ∏ q, boundary a q (u q)
  let T (u : Cell n × Bool → Address) := ∏ c, tile a c (u (c,false)) (u (c,true))
  let D (u : Cell n → Address) := ∏ c, data a X c (u c)
  change (∑ h, independent W (independent B (independent T D)) h) = _
  let K := Wire n ⊕ Boundary n ⊕ (Cell n × Bool) ⊕ Cell n
  have bridge {s t : Fintype (K → Address)} (f : (K → Address) → ℚ) :
      (@Finset.univ _ s).sum f = (@Finset.univ _ t).sum f := by
    rw [Subsingleton.elim s t]
  refine (bridge _).trans ((four_sums W B T D).trans ?_)
  exact congrArg₂ (· * ·) (Fintype.prod_sum (wire a)).symm
    (congrArg₂ (· * ·) (Fintype.prod_sum (boundary a)).symm
      (congrArg₂ (· * ·) (tile_sum a) (Fintype.prod_sum (data a X)).symm))

private theorem incident_apply (a : Wire n → Address) (i j : Fin n) (k : Fin 5) :
    a (incident id i j k) = incident a i j k := by fin_cases k <;> rfl

theorem partition_eq_readGrid (X : Matrix (Fin n) (Fin n) ℚ) :
    GridPortPartition.partition (fun c => X c.1 c.2) = readGrid X := by
  let Y := fun c : Cell n => X c.1 c.2
  rw [partition_macro]
  have split := sum_split (A := Wire n) (B := Wire n ⊕ Boundary n ⊕ (Cell n × Bool) ⊕ Cell n)
    (macroWeight Y)
  change (∑ m, macroWeight Y m) = _
  refine split.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [regroup]
  change (∑ h, grouped Y a h) = _
  rw [grouped_sum]
  simp only [Fintype.prod_prod_type_right (fun c : Cell n => ∑ t, ∑ u, tile a c t u),
    Fintype.prod_prod_type_right (fun c : Cell n => ∑ v, data a Y c v)]
  unfold tile
  simp_rw [incident_apply,← Finset.sum_mul]
  rfl

theorem partition_eq_permanent (X : Matrix (Fin n) (Fin n) ℚ) :
    GridPortPartition.partition (fun c => X c.1 c.2) = X.permanent :=
  (partition_eq_readGrid X).trans (readGrid_eq_permanent X)

theorem boolean_zero_iff (E : Fin n → Fin n → Bool) :
    GridPortPartition.partition (fun c => ((E c.1 c.2).toNat : ℚ)) = 0 ↔
      ∃ s : Finset (Fin n), (s.biUnion (fun j => Finset.univ.filter (fun i => E i j))).card < s.card := by
  exact (partition_eq_readGrid (Matrix.of fun i j => ((E i j).toNat : ℚ))).symm ▸ readGrid_boolean_zero_iff E

end D5.S3.Geometry.AngularReadouts.GridEdgePermanent
