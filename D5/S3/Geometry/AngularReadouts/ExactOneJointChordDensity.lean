/- GID: D5/S3/Geometry/AngularReadouts/ExactOneJointChordDensity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneJointChordDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a finite family of vertices, residual cycle rank bounds matches with fixed incident choices. A rank test decides whether all local bits vary independently and certifies multiplication of local density bounds. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordRestriction
import D5.S3.Geometry.AngularReadouts.ExactOneChordDensity

namespace D5.S3.Geometry.AngularReadouts.ExactOneJointChordDensity
open ExactOneChordRestriction ExactOneChordTrace ExactOneChordDensity ExactOneChordParity
open ExactOneMatchingSupport SignedMatchingIsolation ExactOneMatchingChordCode ExactOneChordEquality Finset
set_option autoImplicit false
variable {n : ℕ} {J : Type*} [Fintype J]

abbrev Label (E : Edges n) (p : Perm n) (v : J → Vertex n) := (j : J) × ↥(rest E p (v j))
def cell (E : Edges n) (p : Perm n) (v : J → Vertex n) (i : Label E p v) : Cell n := i.2.val
def residual (E : Edges n) (p : Perm n) (v : J → Vertex n) := remainder E (removed (cell E p v))
def bits (E : Edges n) (v : J → Vertex n) := ∑ j, ((star E (v j)).card-1)

def independentCheck (E : Edges n) (p : Perm n) (v : J → Vertex n) : Bool :=
  decide (rank E=bits E v+rank (residual E p v))

theorem label_card (E : Edges n) (p : Perm n) (hp : Supported E p) (v : J → Vertex n) :
    Fintype.card (Label E p v)=bits E v := by
  simp only [Label,bits,Fintype.card_sigma]
  apply sum_congr rfl
  intro j _
  change Fintype.card ↥((star E (v j)).erase (cellAt p (v j)))=_
  rw [Fintype.card_coe,card_erase_of_mem (in_star E hp _)]

omit [Fintype J] in
private theorem cell_mem (E : Edges n) (p : Perm n) (v : J → Vertex n) (i : Label E p v) :
    cell E p v i∈cells E :=
  List.mem_toFinset.mp (mem_filter.mp (mem_of_mem_erase i.2.property)).1

theorem check_iff (E : Edges n) (p : Perm n) (hp : Supported E p) (v : J → Vertex n) :
    independentCheck E p v=true ↔ Function.Surjective (trace E p hp (cell E p v)) := by
  rw [surjective_iff E p hp _ (cell_mem E p v),label_card E p hp v]
  exact decide_eq_true_iff

/-- Even a dependent family gives an unconditional bound using the actual residual rank. -/
theorem residual_bound (E : Edges n) (p : Perm n) (hp : Supported E p) (v : J → Vertex n) :
    Nat.card {q : Perm n // Supported E q}≤(∏ j, (star E (v j)).card)*2^rank (residual E p v) := by
  classical
  let K := residual E p v
  let M := {q : Perm n // Supported E q}
  let C := (j : J) → ↥(star E (v j))
  let R := record E p hp (cell E p v)
  let enc (m : M) := encode E m.val
  let head (m : M) : C := fun j => ⟨cellAt m.val (v j),in_star E m.property (v j)⟩
  let pack (m : M) : C × Code K := (head m,(R (enc m)).2)
  have here (m : M) (i : Label E p v) :
      (R (enc m)).1.val i=(if cell E p v i=(head m i.1).val then 1 else 0) := by
    have eq := unique E (lift_spec E p hp (enc m)).1 (weighted_boundary E m.val m.property)
      ((lift_spec E p hp (enc m)).2.trans (read_matching E m.val).symm)
    exact (eq _ (cell_mem E p v i)).trans (on_star m.val (v i.1) _ (mem_filter.mp (mem_of_mem_erase i.2.property)).2)
  have inj : Function.Injective pack := by
    intro x y h
    have hh : head x=head y := congrArg (fun z : C × Code K => z.1) h
    apply injective E
    apply (record_bijective E p hp _ (cell_mem E p v)).1
    change R (enc x)=R (enc y)
    apply Prod.ext
    · apply Subtype.ext
      funext i
      rw [here,here,hh]
    · exact congrArg (fun z : C × Code K => z.2) h
  let := Fintype.ofFinite M
  have bound := Fintype.card_le_of_injective pack inj
  change Nat.card M≤_
  simpa only [Nat.card_eq_fintype_card,C,K,Code,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe,
    Fintype.card_bool,prod_const,card_univ,Fintype.card_fin] using bound

theorem product_bound (E : Edges n) (p : Perm n) (hp : Supported E p) (v : J → Vertex n)
    (indep : independentCheck E p v=true) :
    Nat.card {q : Perm n // Supported E q}*2^bits E v ≤ (∏ j, (star E (v j)).card)*2^rank E := by
  have eq : rank E=bits E v+rank (residual E p v) := of_decide_eq_true indep
  rw [eq,pow_add]
  exact (Nat.mul_le_mul_right _ (residual_bound E p hp v)).trans_eq (by ring)

end D5.S3.Geometry.AngularReadouts.ExactOneJointChordDensity
