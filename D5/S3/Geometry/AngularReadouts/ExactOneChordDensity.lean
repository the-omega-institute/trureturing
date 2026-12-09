/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordDensity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A used vertex of degree d allows at most d of its equally frequent 2^(d-1) local odd patterns in a perfect matching. Any branch excludes at least one quarter of the chord cube. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordTrace
import D5.S3.Geometry.AngularReadouts.ExactOneChordEquality

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordDensity
open ExactOneChordTrace ExactOneChordParity ExactOneChordEquality ExactOneMatchingChordCode
open ExactOneMatchingSupport ExactOneMatchingEdges SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ}

theorem in_star (E : Edges n) {q : Perm n} (ok : Supported E q) (v : Vertex n) :
    cellAt q v∈star E v := by
  cases v with
  | inl i => simpa [ExactOneChordParity.star,mem_cells,cellAt,incident,src,dst] using ok (q.symm i)
  | inr j => simpa [ExactOneChordParity.star,mem_cells,cellAt,incident,src,dst] using ok j

/-- Forget the distinguished matching edge; parity fixes it from the remaining bits. -/
def rest (E : Edges n) (p : Perm n) (v : Vertex n) := (star E v).erase (cellAt p v)

theorem local_shifts (E : Edges n) (p : Perm n) (hp : Supported E p) (v : Vertex n)
    (live : ∀ e∈star E v, ∃ q : Perm n, Supported E q ∧ cellAt q v=e)
    (a : rest E p v → FieldBit) :
    ∃ w : Flow n, Null E w ∧ ∀ i : rest E p v, w i.val=a i := by
  classical
  choose q ok edge using fun i : rest E p v => live i.val (mem_of_mem_erase i.property)
  let gen (i : rest E p v) : Flow n := fun e => weight (q i) e+(-1)*weight p e
  apply shifts E (fun i : rest E p v => i.val) gen _ _ a
  · intro i f
    unfold gen
    rw [ForestChordExtension.linear src dst _ (nodup E),weighted_boundary E (q i) (ok i),weighted_boundary E p hp]
    ring
  · intro i j
    have inc := (mem_filter.mp (mem_of_mem_erase j.property)).2
    have ne := (mem_erase.mp j.property).1
    simp only [gen,on_star (q i) v j.val inc,on_star p v j.val inc,edge,ne,ite_false,mul_zero,add_zero]
    change (if j.val=i.val then (1 : FieldBit) else 0)=(if j=i then 1 else 0)
    by_cases same : j=i
    · subst j; simp only [ite_true]
    · simp only [ite_eq_right same,ite_eq_right (fun eq => same (Subtype.ext eq))]

/-- Equal cardinality of the local pattern fibers and the bound on matches per fiber. -/
theorem local_bound (E : Edges n) (p : Perm n) (hp : Supported E p) (v : Vertex n)
    (live : ∀ e∈star E v, ∃ q : Perm n, Supported E q ∧ cellAt q v=e) :
    ∃ h : ℕ, 2^rank E=2^((star E v).card-1)*h ∧
      Nat.card {q : Perm n // Supported E q}≤(star E v).card*h := by
  classical
  let S := star E v
  let I := ↥(rest E p v)
  let cell (i : I) := i.val
  have mem (i : I) : cell i∈cells E := List.mem_toFinset.mp (mem_filter.mp (mem_of_mem_erase i.property)).1
  let T := trace E p hp cell
  let Z := {b : Code E // T b=0}
  let split := splitTrace E p hp cell mem (local_shifts E p hp v live)
  have visible (b) : (split b).1=T b := rfl
  let := Fintype.ofFinite {q : Perm n // Supported E q}
  refine ⟨Fintype.card Z,?_,?_⟩
  · have hi : Fintype.card I=S.card-1 := by
      change Fintype.card ↥(S.erase (cellAt p v))=_
      rw [Fintype.card_coe,card_erase_of_mem (in_star E hp v)]
    have eq := Fintype.card_congr split
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,FieldBit,ZMod.card,hi,Code] using eq
  · let enc (m : {q : Perm n // Supported E q}) := encode E m.val
    let record (m : {q : Perm n // Supported E q}) : S × Z :=
      (⟨cellAt m.val v,in_star E m.property v⟩,(split (enc m)).2)
    have localVal (m : {q : Perm n // Supported E q}) (i : I) :
        T (enc m) i=(if cell i=cellAt m.val v then 1 else 0) := by
      have eq := unique E (lift_spec E p hp (enc m)).1 (weighted_boundary E m.val m.property)
        ((lift_spec E p hp (enc m)).2.trans (read_matching E m.val).symm)
      exact (eq _ (mem i)).trans (on_star m.val v _ (mem_filter.mp (mem_of_mem_erase i.property)).2)
    have inj : Function.Injective record := by
      intro x y same
      have head : cellAt x.val v=cellAt y.val v := congrArg (fun z : S × Z => z.1.val) same
      apply injective E
      apply split.injective
      change split (enc x)=split (enc y)
      apply Prod.ext
      swap
      · exact congrArg (fun z : S × Z => z.2) same
      rw [visible,visible]
      funext i
      rw [localVal,localVal,head]
    have bound := Fintype.card_le_of_injective record inj
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe] using bound

theorem pruned_live (E : Edges n) (p : Perm n) (hp : Supported E p) (v : Vertex n)
    (e : Cell n) (he : e∈star (prune E p) v) :
    ∃ q : Perm n, Supported (prune E p) q ∧ cellAt q v=e := by
  let H := prune E p
  have good (q) : Supported H q ↔ Supported E q := supported_prune E p hp q
  have ⟨mem,inc⟩ := mem_filter.mp he
  obtain ⟨q,hq,eq⟩ := (prune_iff E p hp e.1 e.2).mp ((mem_cells H e).mp (List.mem_toFinset.mp mem))
  have here := on_star q v e inc
  by_cases atEdge : cellAt q v=e
  · exact ⟨q,(good q).mpr hq,atEdge⟩
  · simp [weight,eq,Ne.symm atEdge] at here

theorem pruned_bound (E : Edges n) (p : Perm n) (hp : Supported E p) (v : Vertex n) :
    let H := prune E p
    let d := (star H v).card
    Nat.card {q : Perm n // Supported E q}*2^(d-1)≤d*2^rank H := by
  let H := prune E p
  have good (q) : Supported H q ↔ Supported E q := supported_prune E p hp q
  obtain ⟨h,eq,bound⟩ := local_bound H p ((good p).mpr hp) v (pruned_live E p hp v)
  change _*2^((star H v).card-1)≤(star H v).card*2^rank H
  rw [←Nat.card_congr (Equiv.subtypeEquivRight good),eq]
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by ring)

private theorem ratio (d : ℕ) (hd : 3≤d) : 4*d≤3*2^(d-1) := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : k+1-1=(k-1)+1 := by omega
    rw [step,pow_succ]
    omega

theorem quarter (E : Edges n) (p : Perm n) (hp : Supported E p) (branch : ¬Thin (prune E p)) :
    4*Nat.card {q : Perm n // Supported E q}≤3*2^rank (prune E p) := by
  obtain ⟨v,hv⟩ := Classical.not_forall.mp branch
  let d := (star (prune E p) v).card
  let M := Nat.card {q : Perm n // Supported E q}
  let N := 2^rank (prune E p)
  have bound : M*2^(d-1)≤d*N := pruned_bound E p hp v
  have gap := ratio d (by change 3≤(star (prune E p) v).card; omega)
  have pos : 0<2^(d-1) := by positivity
  change 4*M≤3*N
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    4*M*2^(d-1) = 4*(M*2^(d-1)) := by ring
    _ ≤ 4*(d*N) := Nat.mul_le_mul_left 4 bound
    _ = (4*d)*N := by ring
    _ ≤ (3*2^(d-1))*N := Nat.mul_le_mul_right N gap
    _ = _ := by ring

end D5.S3.Geometry.AngularReadouts.ExactOneChordDensity
