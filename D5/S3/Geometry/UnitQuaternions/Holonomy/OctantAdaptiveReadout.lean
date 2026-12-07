/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four traces identify each proper signed rotation, and three adaptive conjugacy readings distinguish at most twenty. -/

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout

abbrev DiagonalRotation := List (Fin 4)

def diagonalLabels : List (Fin 4) := [0, 1, 2, 3]

def rotations : List DiagonalRotation :=
  diagonalLabels.flatMap fun a =>
    let others := diagonalLabels.filter (· != a)
    others.flatMap fun b =>
      let lastTwo := others.filter (· != b)
      lastTwo.map fun c => [a, b, c] ++ lastTwo.filter (· != c)

def identity : DiagonalRotation := [0, 1, 2, 3]
def x : DiagonalRotation := [2, 0, 3, 1]
def y : DiagonalRotation := [1, 2, 3, 0]
def z : DiagonalRotation := [3, 2, 0, 1]

def compose (left right : DiagonalRotation) : DiagonalRotation :=
  right.map fun index => left.getD index.val 0

def inverse (g : DiagonalRotation) : DiagonalRotation :=
  identity.map fun label => Fin.ofNat 4 (g.idxOf label)

inductive RotationClass
  | id | axialHalf | diagonalHalf | third | quarter
  deriving DecidableEq, Repr

def rotationClasses : List RotationClass :=
  [.id, .diagonalHalf, .axialHalf, .third, .quarter]

/-- The unoriented diagonal permutation is classified by its cycle type. -/
def rotationClass (g : DiagonalRotation) : RotationClass :=
  if g = identity then .id
  else if compose g g = identity then
    if (List.zip g identity).any (fun (a,b) => a == b) then .diagonalHalf else .axialHalf
  else if compose g (compose g g) = identity then .third
  else .quarter

def trace : RotationClass → Int
  | .id => 3
  | .axialHalf | .diagonalHalf => -1
  | .third => 0
  | .quarter => 1

def transcript {α : Type} (readout : RotationClass → α) (references : List DiagonalRotation)
    (g : DiagonalRotation) : List α :=
  references.map fun reference => readout (rotationClass (compose reference g))

def bucket (c : RotationClass) (reference : DiagonalRotation)
    (possible : List DiagonalRotation) : List DiagonalRotation :=
  possible.filter fun g => rotationClass (compose reference g) == c

def maxLeaves : Nat → List DiagonalRotation → Nat
  | 0, possible => if possible.isEmpty then 0 else 1
  | depth + 1, possible =>
      (rotations.map (fun r =>
        (rotationClasses.map (fun c => maxLeaves depth (bucket c r possible))).sum)).foldr max 0

def fourReferences : List DiagonalRotation := [identity, x, y, compose x y]

def axialReferences : List DiagonalRotation :=
  [identity, x, inverse x, y, inverse y, z, inverse z]

def fiberCounts {α : Type} [DecidableEq α] (readout : RotationClass → α) : Nat × Nat :=
  let readings := rotations.map (transcript readout axialReferences)
  let fibers := readings.eraseDups.map (fun reading => (readings.filter (· == reading)).length)
  ((fibers.filter (· == 1)).length, (fibers.filter (· == 2)).length)

inductive Strategy : Nat → Type
  | stop : Strategy 0
  | query {n : Nat} (reference : {r // r ∈ rotations})
      (follow : RotationClass → Strategy n) : Strategy (n + 1)

/-- Count the leaves that are reached by at least one possible transport. -/
def occupied (possible : List DiagonalRotation) {depth : Nat} : Strategy depth → Nat
  | .stop => if possible.isEmpty then 0 else 1
  | .query reference follow =>
      (rotationClasses.map (fun c => occupied (bucket c reference.val possible) (follow c))).sum

private theorem le_fold_max_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
      rcases List.mem_cons.mp h with heq | hrest
      · subst a
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

private theorem fold_max_attained (a : Nat) (xs : List Nat) :
    (a :: xs).foldr max 0 ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
      change max a ((b :: bs).foldr max 0) ∈ a :: b :: bs
      by_cases h : a ≤ (b :: bs).foldr max 0
      · rw [Nat.max_eq_right h]
        exact List.mem_cons_of_mem _ (ih b)
      · rw [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))]
        exact List.mem_cons_self

private theorem sum_classes_mono (f g : RotationClass → Nat) (h : ∀ c, f c ≤ g c) :
    (rotationClasses.map f).sum ≤ (rotationClasses.map g).sum := by
  have h0 := h .id
  have h1 := h .diagonalHalf
  have h2 := h .axialHalf
  have h3 := h .third
  have h4 := h .quarter
  simp only [rotationClasses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem maximum_leaves (depth : Nat) :
    ∀ possible, (∀ strategy : Strategy depth, occupied possible strategy ≤ maxLeaves depth possible) ∧
      ∃ strategy : Strategy depth, occupied possible strategy = maxLeaves depth possible := by
  induction depth with
  | zero =>
      intro possible
      refine ⟨?_, ⟨.stop, rfl⟩⟩
      intro strategy
      cases strategy
      exact Nat.le_refl _
  | succ depth ih =>
      intro possible
      let count (r : DiagonalRotation) :=
        (rotationClasses.map (fun c => maxLeaves depth (bucket c r possible))).sum
      show (∀ strategy : Strategy (depth + 1),
        occupied possible strategy ≤ (rotations.map count).foldr max 0) ∧
        ∃ strategy : Strategy (depth + 1),
          occupied possible strategy = (rotations.map count).foldr max 0
      constructor
      · intro strategy
        cases strategy with
        | query r follow =>
            apply Nat.le_trans _ (le_fold_max_of_mem (List.mem_map.mpr ⟨r.val, r.property, rfl⟩))
            exact sum_classes_mono _ _ (fun c => (ih (bucket c r.val possible)).1 (follow c))
      · have nonempty : rotations ≠ [] := by decide +kernel
        have h : (rotations.map count).foldr max 0 ∈ rotations.map count := by
          cases hr : rotations with
          | nil => exact False.elim (nonempty hr)
          | cons r rs => simpa only [List.map_cons] using fold_max_attained (count r) (rs.map count)
        obtain ⟨r, hr, score⟩ := List.mem_map.mp h
        let follow (c : RotationClass) := Classical.choose (ih (bucket c r possible)).2
        refine ⟨.query ⟨r, hr⟩ follow, ?_⟩
        change (rotationClasses.map (fun c => occupied (bucket c r possible) (follow c))).sum = _
        rw [← score]
        apply congrArg List.sum
        apply List.map_congr_left
        intro c _
        exact Classical.choose_spec (ih (bucket c r possible)).2

/-- The output row reads one input coordinate and multiplies it by a sign. -/
structure SignedAxisAction where
  columns : List (Fin 3)
  signs : List Int
  deriving DecidableEq

def axes : List (Fin 3) := [0, 1, 2]

def columnOrders : List (List (Fin 3)) :=
  axes.flatMap fun a =>
    let remaining := axes.filter (· != a)
    remaining.map fun b => [a, b] ++ remaining.filter (· != b)

def paritySign (order : List (Fin 3)) : Int :=
  if (order.getD 0 0 < order.getD 1 0 && order.getD 1 0 < order.getD 2 0) ||
      (order.getD 1 0 < order.getD 2 0 && order.getD 2 0 < order.getD 0 0) ||
      (order.getD 2 0 < order.getD 0 0 && order.getD 0 0 < order.getD 1 0) then 1 else -1

def properActions : List SignedAxisAction :=
  columnOrders.flatMap fun order =>
    ([1, -1] : List Int).flatMap fun a =>
      ([1, -1] : List Int).map fun b => ⟨order, [a, b, paritySign order * a * b]⟩

def mulAction (a b : SignedAxisAction) : SignedAxisAction :=
  ⟨axes.map (fun i => b.columns.getD (a.columns.getD i.val 0).val 0),
   axes.map (fun i => a.signs.getD i.val 1 * b.signs.getD (a.columns.getD i.val 0).val 1)⟩

def diagonalVectors : List (List Int) :=
  [[1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1]]

def actOnDiagonal (a : SignedAxisAction) (d : List Int) : Fin 4 :=
  let output := axes.map fun i => a.signs.getD i.val 1 * d.getD (a.columns.getD i.val 0).val 1
  let representative := if output.headD 1 = 1 then output else output.map (- ·)
  Fin.ofNat 4 (diagonalVectors.idxOf representative)

def induced (a : SignedAxisAction) : DiagonalRotation :=
  diagonalVectors.map (actOnDiagonal a)

def axisTrace (a : SignedAxisAction) : Int :=
  (axes.map fun i => if a.columns.getD i.val 0 = i then a.signs.getD i.val 1 else 0).sum

set_option maxRecDepth 40000 in
theorem physical_class_readout :
    properActions.length = 24 ∧
    (properActions.map induced).eraseDups.length = 24 ∧
    (rotations.all fun g => compose g (inverse g) == identity &&
      compose (inverse g) g == identity) = true ∧
    (properActions.all fun a => rotations.contains (induced a)) = true ∧
    (properActions.all fun a => trace (rotationClass (induced a)) == axisTrace a) = true ∧
    (properActions.all fun a => properActions.all fun b =>
      induced (mulAction a b) == compose (induced a) (induced b)) = true ∧
    induced ⟨[0, 2, 1], [1, -1, 1]⟩ = x ∧
    induced ⟨[2, 1, 0], [1, 1, -1]⟩ = y ∧
    induced ⟨[1, 0, 2], [-1, 1, 1]⟩ = z := by
  decide +kernel

set_option maxRecDepth 40000 in
theorem finite_readout_counts :
    (rotations.map (transcript trace fourReferences)).eraseDups.length = 24 ∧
    (rotationClasses.map fun c => maxLeaves 2 (bucket c identity rotations)) = [1, 5, 3, 6, 5] ∧
    fiberCounts trace = (18, 3) ∧ fiberCounts id = (18, 3) := by
  decide +kernel

private theorem rotation_length {r : DiagonalRotation} (hr : r ∈ rotations) :
    r.length = 4 := by
  have check : (rotations.all fun a => a.length == 4) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check r hr)

private theorem rotation_renumber {r : DiagonalRotation} (hr : r ∈ rotations) :
    (rotations.map (compose r)).Perm rotations ∧
    (rotations.map (fun a => compose a r)).Perm rotations := by
  have check : (rotations.all fun r =>
    (rotations.map (compose r)).isPerm rotations &&
    (rotations.map (fun a => compose a r)).isPerm rotations) = true := by decide +kernel
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r hr)
  exact ⟨List.isPerm_iff.mp left, List.isPerm_iff.mp right⟩

private theorem compose_assoc (a b c : DiagonalRotation) (hb : b.length = 4) :
    compose a (compose b c) = compose (compose a b) c := by
  simp only [compose, List.map_map]
  apply List.map_congr_left
  intro i _
  have hi : i.val < b.length := by rw [hb]; exact i.isLt
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem left_identity (r : DiagonalRotation) : compose identity r = r := by
  unfold compose
  have h : ∀ i : Fin 4, identity.getD i.val 0 = i := by decide +kernel
  calc
    List.map (fun i : Fin 4 => identity.getD i.val 0) r = r.map id :=
      List.map_congr_left (fun i _ => h i)
    _ = r := List.map_id r

private theorem maxLeaves_perm (depth : Nat) {a b : List DiagonalRotation} (h : a.Perm b) :
    maxLeaves depth a = maxLeaves depth b := by
  induction depth generalizing a b with
  | zero => simp only [maxLeaves, h.isEmpty_eq]
  | succ depth ih =>
      simp only [maxLeaves]
      apply congrArg (List.foldr max 0)
      apply List.map_congr_left
      intro r _
      apply congrArg List.sum
      exact List.map_congr_left (fun c _ => ih (h.filter _))

private theorem bucket_translate (r s : DiagonalRotation) (c : RotationClass)
    (possible : List DiagonalRotation) (hr : r ∈ rotations) :
    bucket c s (possible.map (compose r)) =
      (bucket c (compose s r) possible).map (compose r) := by
  simp only [bucket, List.filter_map]
  apply congrArg (List.map (compose r))
  apply List.filter_congr
  intro g _
  simp only [Function.comp_apply, compose_assoc s r g (rotation_length hr)]

private theorem maxLeaves_translate (depth : Nat) (r : DiagonalRotation)
    (hr : r ∈ rotations) (possible : List DiagonalRotation) :
    maxLeaves depth (possible.map (compose r)) = maxLeaves depth possible := by
  induction depth generalizing possible with
  | zero => cases possible <;> rfl
  | succ depth ih =>
      let score (s : DiagonalRotation) :=
        (rotationClasses.map (fun c => maxLeaves depth (bucket c s possible))).sum
      have scores : (rotations.map (fun s =>
        (rotationClasses.map (fun c =>
          maxLeaves depth (bucket c s (possible.map (compose r))))).sum)) =
          (rotations.map (fun s => score (compose s r))) := by
        apply List.map_congr_left
        intro s _
        apply congrArg List.sum
        apply List.map_congr_left
        intro c _
        rw [bucket_translate r s c possible hr, ih]
      change (rotations.map (fun s => (rotationClasses.map (fun c =>
        maxLeaves depth (bucket c s (possible.map (compose r))))).sum)).foldr max 0 =
        (rotations.map score).foldr max 0
      rw [scores]
      change List.foldr max 0 (rotations.map (score ∘ (fun s => compose s r))) = _
      rw [← List.map_map]
      exact ((rotation_renumber hr).2.map score).foldr_eq'
        (fun a _ b _ z => Nat.max_left_comm b a z) 0

private theorem first_query_score {r : DiagonalRotation} (hr : r ∈ rotations) :
    (rotationClasses.map (fun c => maxLeaves 2 (bucket c r rotations))).sum = 20 := by
  have bucket_perm (c : RotationClass) :
      ((bucket c r rotations).map (compose r)).Perm (bucket c identity rotations) := by
    have h := (rotation_renumber hr).1.filter (fun a => rotationClass (compose identity a) == c)
    change ((bucket c identity (rotations.map (compose r))).Perm
      (bucket c identity rotations)) at h
    rw [bucket_translate r identity c rotations hr, left_identity r] at h
    exact h
  have eq : (rotationClasses.map (fun c => maxLeaves 2 (bucket c r rotations))) =
      rotationClasses.map (fun c => maxLeaves 2 (bucket c identity rotations)) := by
    apply List.map_congr_left
    intro c _
    rw [← maxLeaves_translate 2 r hr (bucket c r rotations)]
    exact maxLeaves_perm 2 (bucket_perm c)
  rw [eq, finite_readout_counts.2.1]
  decide +kernel

theorem three_query_optimum :
    (∀ strategy : Strategy 3, occupied rotations strategy ≤ 20) ∧
    ∃ strategy : Strategy 3, occupied rotations strategy = 20 := by
  have scores : (rotations.map (fun r =>
    (rotationClasses.map (fun c => maxLeaves 2 (bucket c r rotations))).sum)) =
      rotations.map (fun _ => 20) :=
    List.map_congr_left (fun _ hr => first_query_score hr)
  have count : maxLeaves 3 rotations = 20 := by
    change (rotations.map (fun r =>
      (rotationClasses.map (fun c => maxLeaves 2 (bucket c r rotations))).sum)).foldr max 0 = 20
    rw [scores]
    decide +kernel
  simpa only [count] using maximum_leaves 3 rotations

/-- A conjugating diagonal permutation is witnessed by intertwining. -/
def conjugate (a b : DiagonalRotation) : Bool :=
  rotations.any fun h => compose h b == compose a h

set_option maxRecDepth 40000 in
theorem full_class_readout :
    (rotations.all fun a => rotations.all fun b =>
      conjugate a b == (rotationClass a == rotationClass b)) = true := by
  decide +kernel

end D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout
