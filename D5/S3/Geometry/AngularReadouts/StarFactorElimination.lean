/- GID: D5/S3/Geometry/AngularReadouts/StarFactorElimination
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarFactorElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summing out a nine-valued residue with at most two remaining neighbors produces a cached scalar, unary, or binary factor over a commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.MixedStarGaps

namespace D5.S3.Geometry.AngularReadouts.StarFactorElimination
open MixedStarGaps
set_option autoImplicit false
variable {V R : Type} [DecidableEq V] [CommSemiring R]

/-- Base factors may use a formula. Messages store their entries as first-order data,
so looking up a value cannot rebuild the preceding message. -/
inductive Table (R : Type) where
  | input (f : Fin 9 → Fin 9 → R)
  | scalar (s : R)
  | unary (row : Vector R 9)
  | binary (rows : Vector (Vector R 9) 9)

def Table.read (t : Table R) (x y : Fin 9) : R :=
  match t with
  | .input f => f x y
  | .scalar s => s
  | .unary row => row[x.val]
  | .binary rows => rows[x.val][y.val]

structure Factor (V R : Type) where
  left : Option V
  right : Option V
  table : Table R

def evaluate (f : Factor V R) (c : V → Fin 9) := f.table.read (value c f.left) (value c f.right)

def product (fs : List (Factor V R)) (c : V → Fin 9) := (fs.map (fun f => evaluate f c)).prod

def touches (v : V) (f : Factor V R) := f.left == some v || f.right == some v

private def others (v : V) (fs : List (Factor V R)) : List V :=
  ((fs.flatMap (fun f => f.left.toList ++ f.right.toList)).filter (· != v)).dedup

def boundary (v : V) (fs : List (Factor V R)) : Option (Option V × Option V) :=
  match others v fs with
  | [] => some (none,none)
  | [a] => some (some a,none)
  | [a,b] => some (some a,some b)
  | _ => none

omit [CommSemiring R] in
private theorem covered (v u : V) (fs : List (Factor V R)) (a b : Option V)
    (h : boundary v fs = some (a,b)) (f : Factor V R) (mem : f ∈ fs)
    (atEnd : f.left=some u ∨ f.right=some u) (ne : u≠v) : some u=a ∨ some u=b := by
  have inside : u ∈ others v fs := by
    simp only [others,List.mem_dedup,List.mem_filter,List.mem_flatMap,List.mem_append,Option.mem_toList]
    exact ⟨⟨f,mem,atEnd⟩,by simpa using ne⟩
  unfold boundary at h
  split at h <;> simp_all
  grind

/-- Materialize messages once. Unused endpoints always carry the fixed residue zero. -/
private def cache (a b : Option V) (t : Fin 9 → Fin 9 → R) : Table R :=
  match a,b with
  | none,none => .scalar (t 0 0)
  | some _,none => .unary (Vector.ofFn (fun y => t y 0))
  | _,_ => .binary (Vector.ofFn (fun y => Vector.ofFn (t y)))

private def probe (v : V) (a : Option V) (x y z : Fin 9) (u : V) :=
  if u=v then x else if some u=a then y else z

def message (v : V) (bucket : List (Factor V R)) (a b : Option V) : Factor V R :=
  ⟨a,b,cache a b (fun y z => ∑ x : Fin 9, product bucket (probe v a x y z))⟩

private theorem message_eval (v : V) (fs : List (Factor V R)) (a b : Option V)
    (h : boundary v fs = some (a,b)) (c : V → Fin 9) :
    evaluate (message v fs a b) c = ∑ x : Fin 9, product fs (Function.update c v x) := by
  have readCache (t : Fin 9 → Fin 9 → R) :
      (cache a b t).read (value c a) (value c b) = t (value c a) (value c b) := by
    cases a <;> cases b <;> simp [cache,value,Table.read]
  simp only [evaluate,message,readCache]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg List.prod
  apply List.map_congr_left
  intro f hf
  have eq (o : Option V) (endpt : f.left=o ∨ f.right=o) :
      value (probe v a x (value c a) (value c b)) o = value (Function.update c v x) o := by
    cases o with
    | none => rfl
    | some u =>
      by_cases same : u=v
      · subst u; simp [value,probe]
      · rcases covered v u fs a b h f hf endpt same with left | right
        · simp [probe,value,same,←left]
        · by_cases left : some u=a
          · simp [probe,value,same,←left]
          · simp [probe,value,same,left,←right]
  simp only [evaluate,eq f.left (Or.inl rfl),eq f.right (Or.inr rfl)]

def step (v : V) (fs : List (Factor V R)) (a b : Option V) :=
  message v (fs.filter (touches v)) a b :: fs.filter (fun f => !touches v f)

theorem step_exact (v : V) (fs : List (Factor V R)) (a b : Option V)
    (h : boundary v (fs.filter (touches v)) = some (a,b)) (c : V → Fin 9) :
    product (step v fs a b) c = ∑ x : Fin 9, product fs (Function.update c v x) := by
  let keep := fs.filter (fun f => !touches v f)
  let bucket := fs.filter (touches v)
  have stable (x : Fin 9) : product keep (Function.update c v x) = product keep c := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro f hf
    have outside : f.left ≠ some v ∧ f.right ≠ some v := by
      simpa [touches] using (List.mem_filter.mp hf).2
    have eq (o : Option V) (ne : o ≠ some v) : value (Function.update c v x) o = value c o := by
      cases o <;> simp_all [value]
    simp only [evaluate,eq f.left outside.1,eq f.right outside.2]
  have split (d : V → Fin 9) : product bucket d * product keep d = product fs d := by
    have perm := (List.filter_append_perm (touches v) fs).map (fun f => evaluate f d)
    simpa [product,bucket,keep] using perm.prod_eq
  change evaluate (message v bucket a b) c * product keep c = _
  rw [message_eval v bucket a b h,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => by rw [← stable x,split])

end D5.S3.Geometry.AngularReadouts.StarFactorElimination
