/- GID: D5/S3/Geometry/AngularReadouts/ExactOneSingleVertexChoice
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneSingleVertexChoice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the support of perfect matchings the exact one-vertex enumeration cost decreases with degree. Scanning the rows and columns selects an optimal vertex for weighted evaluation. -/
import D5.S3.Geometry.AngularReadouts.ExactOneJointChordSum
import Mathlib.Data.List.MinMax

namespace D5.S3.Geometry.AngularReadouts.ExactOneSingleVertexChoice
open ExactOneMatchingSupport ExactOneMatchingEdges SignedMatchingIsolation ExactOneMatchingChordCode
open ExactOneChordDensity ExactOneChordParity ExactOneJointChordDensity ExactOneChordTrace
open ExactOneJointChordSum ExactOneMatchingWeights Finset
set_option autoImplicit false
variable {n : ℕ}

def degree (H : Edges n) : Vertex n → ℕ
  | .inl i => (univ.filter (fun j => H i j=true)).card
  | .inr j => (univ.filter (fun i => H i j=true)).card

theorem star_card (H : Edges n) (v : Vertex n) : (ExactOneChordParity.star H v).card=degree H v := by
  cases v with
  | inl i =>
    have row : ExactOneChordParity.star H (.inl i)=(univ.filter (fun j => H i j=true)).image (fun j => (i,j)) := by
      ext ⟨a,b⟩
      simp [ExactOneChordParity.star,incident,src,dst,mem_cells]
      grind
    rw [row,card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
    rfl
  | inr j =>
    have col : ExactOneChordParity.star H (.inr j)=(univ.filter (fun i => H i j=true)).image (fun i => (i,j)) := by
      ext ⟨a,b⟩
      simp [ExactOneChordParity.star,incident,src,dst,mem_cells]
      grind
    rw [col,card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]
    rfl

def vertices (n : ℕ) : List (Vertex n) := (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr

def select (H : Edges n) := (vertices n).argmax (degree H)

theorem select_none (H : Edges n) : select H=none ↔ n=0 := by
  simp [select,vertices]

theorem maximal (H : Edges n) {u : Vertex n} (chosen : select H=some u) (v : Vertex n) :
    degree H v≤degree H u := by
  apply List.le_of_mem_argmax (f:=degree H) (l:=vertices n) _ chosen
  cases v <;> simp [vertices]

abbrev one (v : Vertex n) := fun _ : Unit => v

/-- Removing all but the reference edge at one live vertex costs exactly d−1 cycles. -/
theorem rank_drop (E : Edges n) (p : Perm n) (hp : Supported E p) (v : Vertex n) :
    let H := prune E p
    rank H=(degree H v-1)+rank (residual H p (one v)) := by
  let H := prune E p
  have ok := (supported_prune E p hp p).mpr hp
  let I := ↥(rest H p v)
  let ix (i : I) := i.val
  have mem (i : I) : ix i∈cells H := List.mem_toFinset.mp (mem_filter.mp (mem_of_mem_erase i.property)).1
  let split := splitTrace H p ok ix mem (local_shifts H p ok v (pruned_live E p hp v))
  have onto : Function.Surjective (trace H p ok (cell H p (one v))) := by
    intro a
    let t : I → FieldBit := fun i => a ⟨(),i⟩
    let z := (split (fun _ => false)).2
    refine ⟨split.symm (t,z),?_⟩
    funext ⟨j,i⟩
    cases j
    exact congrFun (congrArg Prod.fst (split.apply_symm_apply (t,z))) i
  have yes := (check_iff H p ok (one v)).mpr onto
  have eq := of_decide_eq_true yes
  change rank H=bits H (one v)+rank (residual H p (one v)) at eq
  simpa [bits,one,star_card] using eq

def candidates (H : Edges n) (p : Perm n) (v : Vertex n) :=
  degree H v*2^rank (residual H p (one v))

theorem cardinality (H : Edges n) (p : Perm n) (v : Vertex n) :
    Fintype.card (Choices H p (one v))=candidates H p v := by
  rw [choices_card]
  simp [one,candidates,star_card]

private theorem growth (a k : ℕ) (pos : 1≤a) : a+k≤a*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←Nat.mul_assoc]
    omega

theorem cost_antitone (E : Edges n) (p : Perm n) (hp : Supported E p) (v w : Vertex n)
    (le : degree (prune E p) v≤degree (prune E p) w) :
    candidates (prune E p) p w≤candidates (prune E p) p v := by
  let H := prune E p
  let a := degree H v
  let b := degree H w
  let k := rank (residual H p (one w))
  have old := rank_drop E p hp v
  have new := rank_drop E p hp w
  have pos : 1≤a := by
    change 0<degree H v
    rw [←star_card]
    exact card_pos.mpr ⟨_,in_star H ((supported_prune E p hp p).mpr hp) v⟩
  change a≤b at le
  change rank H=a-1+rank (residual H p (one v)) at old
  change rank H=b-1+k at new
  have gap : rank (residual H p (one v))=(b-a)+k := by omega
  change b*2^k≤a*2^rank (residual H p (one v))
  rw [gap,pow_add,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  simpa only [Nat.add_sub_of_le le] using growth a (b-a) pos

theorem optimal (E : Edges n) (p : Perm n) (hp : Supported E p) {u : Vertex n}
    (chosen : select (prune E p)=some u) (v : Vertex n) :
    candidates (prune E p) p u≤candidates (prune E p) p v :=
  cost_antitone E p hp v u (maximal _ chosen v)

/-- Select the pivot on the used support; at order zero evaluate the empty observation list. -/
def evaluateBest {R : Type*} [CommSemiring R] (E : Edges n) (p : Perm n) (A : Matrix (Fin n) (Fin n) R) :=
  let H := prune E p
  match select H with
  | some v => evaluate H p (one v) A
  | none => evaluate H p (fun i : Fin 0 => i.elim0 : Fin 0 → Vertex n) A

theorem evaluateBest_eq {R : Type*} [CommSemiring R] (E : Edges n) (p : Perm n) (hp : Supported E p)
    (A : Matrix (Fin n) (Fin n) R) : evaluateBest E p A=total E A := by
  simp only [evaluateBest]
  split <;> rw [evaluate_eq,total_prune E p hp]

end D5.S3.Geometry.AngularReadouts.ExactOneSingleVertexChoice
