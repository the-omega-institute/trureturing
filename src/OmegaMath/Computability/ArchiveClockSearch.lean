module
prelude
public import OmegaMath.Computability.ArchiveClockWitness
public import OmegaMathlib.Data.Nat.Choose.Basic

/-! Omega original.

Breadth-first search for ambiguity in a finite archive clock.
-/

noncomputable section

public section

namespace Omega.Computability

open Omega
universe u v w

structure ArchiveMismatch (Action : Type v) (Reading : Type w) where
  leftStart : Nat
  rightStart : Nat
  archive : List (PProd Action Reading)

inductive ArchiveSearchResult (Action : Type v) (Reading : Type w) where
  | exhausted
  | mismatch (witness : ArchiveMismatch Action Reading)
  | fuelExhausted

private structure SearchNode (State : Type u) (Action : Type v) (Reading : Type w) where
  states : PProd State State
  leftStart : Nat
  rightStart : Nat
  reversedArchive : List (PProd Action Reading)

private structure PendingSearch (State : Type u) (Action : Type v) (Reading : Type w) where
  front : List (SearchNode State Action Reading)
  back : List (SearchNode State Action Reading)
  visited : List (PProd State State)

private def reverseOnto {A : Type u} (xs tail : List A) : List A :=
  List.rec (motive := fun _ => List A → List A)
    (fun rest => rest)
    (fun head _ reverseRest rest => reverseRest (List.cons head rest)) xs tail

private def popSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) :
    Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading)) :=
  List.casesOn pending.front
    (List.casesOn (reverseOnto pending.back List.nil) Option.none
      (fun node rest => Option.some ⟨node, {pending with front := rest, back := List.nil}⟩))
    (fun node rest => Option.some ⟨node, {pending with front := rest}⟩)

private def visitedPair {State : Type u} (sameState : State → State → Bool)
    (left right : State) (visited : List (PProd State State)) : Bool :=
  List.rec Bool.false
    (fun pair _ found =>
      Bool.or
        (Bool.or (Bool.and (sameState left pair.fst) (sameState right pair.snd))
          (Bool.and (sameState left pair.snd) (sameState right pair.fst)))
        found) visited

private def skipsSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) : Bool :=
  Bool.or (sameState node.states.fst node.states.snd)
    (visitedPair sameState node.states.fst node.states.snd pending.visited)

private def enqueueSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  Bool.rec (motive := fun _ => PendingSearch State Action Reading)
    { pending with
      back := List.cons node pending.back
      visited := List.cons ⟨node.states.fst, node.states.snd⟩ pending.visited }
    pending
    (skipsSearchNode sameState node pending)

private def seedSearchAfter {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (left : State) (leftIndex : Nat) (tail : List State)
    (rightIndex : Nat) (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  List.rec (motive := fun _ => Nat → PendingSearch State Action Reading → PendingSearch State Action Reading)
    (fun _ queue => queue)
    (fun right _ remaining index queue =>
      remaining index.succ
        (enqueueSearchNode sameState ⟨⟨left, right⟩, leftIndex, index, List.nil⟩ queue))
    tail rightIndex pending

private def seedSearchFrom {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (states : List State) (offset : Nat)
    (pending : PendingSearch State Action Reading) : PendingSearch State Action Reading :=
  List.rec (motive := fun _ => Nat → PendingSearch State Action Reading → PendingSearch State Action Reading)
    (fun _ queue => queue)
    (fun left tail remaining index queue =>
      remaining index.succ (seedSearchAfter sameState left index tail index.succ queue))
    states offset pending

private def seedSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (starts : List State) :
    PendingSearch State Action Reading :=
  seedSearchFrom sameState starts Nat.zero ⟨List.nil, List.nil, List.nil⟩

private def extendSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) : SearchNode State Action Reading :=
  ⟨⟨leftNext.fst, rightNext.fst⟩, node.leftStart, node.rightStart,
    List.cons ⟨action, leftNext.snd⟩ node.reversedArchive⟩

private def searchNodeWitness {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) : ArchiveMismatch Action Reading :=
  ⟨node.leftStart, node.rightStart, reverseOnto node.reversedArchive List.nil⟩

private def scanNodeActions {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action)
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading) :
    Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading) :=
  List.rec (motive := fun _ => PendingSearch State Action Reading →
      Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading))
    Sum.inr
    (fun action _ remaining queue =>
      Option.casesOn (step node.states.fst action) (remaining queue) (fun leftNext =>
        Option.casesOn (step node.states.snd action) (remaining queue) (fun rightNext =>
          Bool.rec (motive := fun _ => Sum (ArchiveMismatch Action Reading)
              (PendingSearch State Action Reading))
            (remaining queue)
            (let successor := extendSearchNode node action leftNext rightNext
             Bool.rec (motive := fun _ => Sum (ArchiveMismatch Action Reading)
                 (PendingSearch State Action Reading))
               (Sum.inl (searchNodeWitness successor))
               (remaining (enqueueSearchNode sameState successor queue))
               (sameCost (cost node.states.fst action) (cost node.states.snd action)))
            (sameReading leftNext.snd rightNext.snd))))
    actions pending

private def scanNext {State : Type u} {Action : Type v} {Reading : Type w}
    (scan : SearchNode State Action Reading → PendingSearch State Action Reading →
      Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading))
    (later : PendingSearch State Action Reading → ArchiveSearchResult Action Reading)
    (picked : Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))) :
    ArchiveSearchResult Action Reading :=
  Option.casesOn (motive := fun _ => ArchiveSearchResult Action Reading)
    picked ArchiveSearchResult.exhausted (fun pair =>
      Sum.casesOn (motive := fun _ => ArchiveSearchResult Action Reading)
        (scan pair.fst pair.snd) ArchiveSearchResult.mismatch later)

private def runArchiveSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action)
    (fuel : Nat) (initial : PendingSearch State Action Reading) : ArchiveSearchResult Action Reading :=
  Nat.rec (motive := fun _ => PendingSearch State Action Reading → ArchiveSearchResult Action Reading)
    (fun pending => Option.casesOn (popSearchNode pending) ArchiveSearchResult.exhausted
      (fun _ => ArchiveSearchResult.fuelExhausted))
    (fun _ later pending => scanNext (scanNodeActions sameState sameReading sameCost step cost actions)
      later (popSearchNode pending))
    fuel initial

/-- Scan at most `fuel` queued pairs, preserving the original zero-based start
    indices. The comparators must reflect equality. The supplied action list
    determines which transitions are searched. A fully drained queue and a
    remaining queue are distinct. -/
def searchArchiveClock {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (starts : List State)
    (fuel : Nat) : ArchiveSearchResult Action Reading :=
  runArchiveSearch sameState sameReading sameCost step cost actions fuel (seedSearch sameState starts)


private theorem reverseOnto_append {A : Type u} (xs ys zs : List A) :
    Eq (reverseOnto xs (ys.append zs)) ((reverseOnto xs ys).append zs) :=
  List.rec (motive := fun entries => ∀ (tail : List A),
      Eq (reverseOnto entries (tail.append zs)) ((reverseOnto entries tail).append zs))
    (fun _ => rfl)
    (fun head _ ih tail => ih (List.cons head tail)) xs ys

private theorem appendAssociative {A : Type u} (xs ys zs : List A) :
    Eq ((xs.append ys).append zs) (xs.append (ys.append zs)) :=
  List.rec (motive := fun left => Eq ((left.append ys).append zs) (left.append (ys.append zs)))
    rfl (fun head _ ih => congrArg (List.cons head) ih) xs

private theorem appendEmpty {A : Type u} (xs : List A) : Eq (xs.append List.nil) xs :=
  List.rec (motive := fun list => Eq (list.append List.nil) list)
    rfl (fun head _ ih => congrArg (List.cons head) ih) xs

private def queuedNodes {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) : List (SearchNode State Action Reading) :=
  pending.front.append (reverseOnto pending.back List.nil)

private theorem queuedNodes_enqueue {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) :
    Eq (queuedNodes (enqueueSearchNode sameState node pending))
      (Bool.rec (motive := fun _ => List (SearchNode State Action Reading))
        ((queuedNodes pending).append (List.cons node List.nil)) (queuedNodes pending)
        (skipsSearchNode sameState node pending)) :=
  let Nodes := List (SearchNode State Action Reading)
  let extension := List.cons node List.nil
  let added : PendingSearch State Action Reading :=
    ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  Bool.rec (motive := fun skip =>
    Eq (queuedNodes (Bool.rec (motive := fun _ => PendingSearch State Action Reading) added pending skip))
      (Bool.rec (motive := fun _ => Nodes) ((queuedNodes pending).append extension) (queuedNodes pending) skip))
    ((congrArg (List.append pending.front) (reverseOnto_append pending.back List.nil extension)).trans
      (appendAssociative pending.front (reverseOnto pending.back List.nil) extension).symm)
    rfl (skipsSearchNode sameState node pending)

private theorem queuedNodes_pop {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) :
    Eq (Option.map (fun pair => PProd.mk pair.fst (queuedNodes pair.snd)) (popSearchNode pending))
      (List.casesOn (queuedNodes pending) Option.none (fun node rest => Option.some ⟨node, rest⟩)) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd Node Queue)
  let Head := Option (PProd Node (List Node))
  let toNodes : Pop → Head := Option.map (fun pair => PProd.mk pair.fst (queuedNodes pair.snd))
  let takeHead := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head)
    nodes Option.none (fun node rest => Option.some (PProd.mk node rest))
  let statement := fun (queue : Queue) => Eq (toNodes (popSearchNode queue)) (takeHead (queuedNodes queue))
  PendingSearch.rec (motive := statement) (fun front back visited =>
    List.casesOn (motive := fun nodes => statement ⟨nodes, back, visited⟩) front
      (List.casesOn (motive := fun nodes => Eq (toNodes (List.casesOn (motive := fun _ => Pop)
          nodes Option.none (fun node rest => Option.some ⟨node, ⟨rest, List.nil, visited⟩⟩)))
          (takeHead nodes)) (reverseOnto back List.nil) rfl
        (fun node rest => congrArg (fun queue => Option.some (PProd.mk node queue)) (appendEmpty rest)))
      (fun _ _ => rfl)) pending

private theorem extendedNodeArchive {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) :
    Eq (searchNodeWitness (extendSearchNode node action leftNext rightNext)).archive
      ((searchNodeWitness node).archive.append (List.cons ⟨action, leftNext.snd⟩ List.nil)) :=
  reverseOnto_append node.reversedArchive List.nil (List.cons ⟨action, leftNext.snd⟩ List.nil)

private theorem extendedNodePaths {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (x y : State) (total : Int) (action : Action)
    (leftNext rightNext : PProd State Reading)
    (leftPath : archiveEnds step cost (searchNodeWitness node).archive x node.states.fst total)
    (rightPath : archiveEnds step cost (searchNodeWitness node).archive y node.states.snd total)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd) :
    let longer := (searchNodeWitness (extendSearchNode node action leftNext rightNext)).archive
    And (archiveEnds step cost longer x leftNext.fst (total.add (cost node.states.fst action)))
      (archiveEnds step cost longer y rightNext.fst (total.add (cost node.states.snd action))) :=
  let earlier := (searchNodeWitness node).archive
  let edge : List (PProd Action Reading) := List.cons ⟨action, leftNext.snd⟩ List.nil
  have rightStepWithReading : Eq (step node.states.snd action)
      (Option.some ⟨rightNext.fst, leftNext.snd⟩) :=
    Eq.subst (motive := fun reading => Eq (step node.states.snd action)
      (Option.some ⟨rightNext.fst, reading⟩)) readingsAgree.symm rightStep
  have left := archiveEnds_append step cost earlier edge x node.states.fst leftNext.fst total
    (cost node.states.fst action) leftPath
    (archiveEnds_single step cost node.states.fst leftNext.fst action leftNext.snd leftStep)
  have right := archiveEnds_append step cost earlier edge y node.states.snd rightNext.fst total
    (cost node.states.snd action) rightPath
    (archiveEnds_single step cost node.states.snd rightNext.fst action leftNext.snd rightStepWithReading)
  Eq.subst (motive := fun path =>
    And (archiveEnds step cost path x leftNext.fst (total.add (cost node.states.fst action)))
      (archiveEnds step cost path y rightNext.fst (total.add (cost node.states.snd action))))
    (extendedNodeArchive node action leftNext rightNext).symm (And.intro left right)



/-- A reported archive replays from its original start indices with unequal costs. -/
def archiveMismatchReplays {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool) (starts : List State)
    (witness : ArchiveMismatch Action Reading) : Prop :=
  Exists (fun x : State => Exists (fun y : State => Exists (fun left : Int => Exists (fun right : Int =>
    And (Eq (archiveStartAt starts witness.leftStart) (Option.some x))
      (And (Eq (archiveStartAt starts witness.rightStart) (Option.some y))
        (And (Eq (replayArchiveClock step cost sameReading witness.archive x) (Option.some left))
          (And (Eq (replayArchiveClock step cost sameReading witness.archive y) (Option.some right))
            (Not (Eq left right)))))))))

private def validSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (node : SearchNode State Action Reading) : Prop :=
  Exists (fun x : State => Exists (fun y : State => Exists (fun total : Int =>
    And (Eq (archiveStartAt starts node.leftStart) (Option.some x))
      (And (Eq (archiveStartAt starts node.rightStart) (Option.some y))
        (And (archiveEnds step cost (searchNodeWitness node).archive x node.states.fst total)
          (archiveEnds step cost (searchNodeWitness node).archive y node.states.snd total))))))

private theorem extendValidSearchNode {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) (valid : validSearchNode step cost starts node)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd)
    (costsAgree : Eq (cost node.states.fst action) (cost node.states.snd action)) :
    validSearchNode step cost starts (extendSearchNode node action leftNext rightNext) :=
  valid.elim (fun x hx => hx.elim (fun y hy => hy.elim (fun total reached =>
    let next := extendSearchNode node action leftNext rightNext
    have paths := extendedNodePaths step cost node x y total action leftNext rightNext
      reached.right.right.left reached.right.right.right leftStep rightStep readingsAgree
    have rightPath := Eq.subst (motive := fun t => archiveEnds step cost (searchNodeWitness next).archive
        y rightNext.fst (total.add t)) costsAgree.symm paths.right
    Exists.intro x (Exists.intro y (Exists.intro (total.add (cost node.states.fst action))
      (And.intro reached.left (And.intro reached.right.left (And.intro paths.left rightPath))))))))

private theorem extendSearchNodeMismatch {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (starts : List State) (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) (valid : validSearchNode step cost starts node)
    (leftStep : Eq (step node.states.fst action) (Option.some leftNext))
    (rightStep : Eq (step node.states.snd action) (Option.some rightNext))
    (readingsAgree : Eq leftNext.snd rightNext.snd)
    (costsDiffer : Not (Eq (cost node.states.fst action) (cost node.states.snd action))) :
    archiveMismatchReplays step cost sameReading starts
      (searchNodeWitness (extendSearchNode node action leftNext rightNext)) :=
  valid.elim (fun x hx => hx.elim (fun y hy => hy.elim (fun total reached =>
    let witness := searchNodeWitness (extendSearchNode node action leftNext rightNext)
    let leftTotal := total.add (cost node.states.fst action)
    let rightTotal := total.add (cost node.states.snd action)
    have paths := extendedNodePaths step cost node x y total action leftNext rightNext
      reached.right.right.left reached.right.right.right leftStep rightStep readingsAgree
    have leftReplay := (replayArchiveClock_correct_iff step cost sameReading readingSound
      witness.archive x leftTotal).mpr
        (archiveEnds_to_archiveHasClock step cost witness.archive x leftNext.fst leftTotal paths.left)
    have rightReplay := (replayArchiveClock_correct_iff step cost sameReading readingSound
      witness.archive y rightTotal).mpr
        (archiveEnds_to_archiveHasClock step cost witness.archive y rightNext.fst rightTotal paths.right)
    Exists.intro x (Exists.intro y (Exists.intro leftTotal (Exists.intro rightTotal
      (And.intro reached.left (And.intro reached.right.left
        (And.intro leftReplay (And.intro rightReplay (fun eq => costsDiffer (Int.add_left_cancel eq))))))))))))



private def allSearchNodes {A : Type u} (P : A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun head _ rest => And (P head) rest) xs

private def validPendingSearch {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (pending : PendingSearch State Action Reading) : Prop :=
  And (allSearchNodes (validSearchNode step cost starts) pending.front)
    (allSearchNodes (validSearchNode step cost starts) pending.back)

private theorem enqueuePreservesValidity {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) (nodeValid : validSearchNode step cost starts node)
    (pendingValid : validPendingSearch step cost starts pending) :
    validPendingSearch step cost starts (enqueueSearchNode sameState node pending) :=
  let added : PendingSearch State Action Reading :=
    ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  have addedValid : validPendingSearch step cost starts added :=
    And.intro pendingValid.left (And.intro nodeValid pendingValid.right)
  Bool.rec
    (motive := fun duplicate =>
      validPendingSearch step cost starts (Bool.rec (motive := fun _ => PendingSearch State Action Reading)
        added pending duplicate))
    addedValid pendingValid
    (skipsSearchNode sameState node pending)

private theorem checkBool {P : Bool → Prop} (b : Bool)
    (ifFalse : Eq b Bool.false → P Bool.false) (ifTrue : Eq b Bool.true → P Bool.true) : P b :=
  (Bool.rec (motive := fun known => Eq b known → P known) ifFalse ifTrue b) rfl

private theorem checkOption {A : Type u} {P : Option A → Prop} (value : Option A)
    (ifNone : P Option.none) (ifSome : ∀ x, Eq value (Option.some x) → P (Option.some x)) :
    P value :=
  (Option.casesOn (motive := fun known => Eq value known → P known)
    value (fun _ => ifNone) ifSome) rfl

private theorem scanPreservesInvariant {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (actions : List Action)
    (validQueue : PendingSearch State Action Reading → Prop)
    (validWitness : ArchiveMismatch Action Reading → Prop)
    (checksWitness : ∀ a l r, validWitness (searchNodeWitness (extendSearchNode node a l r)))
    (checksOffer : ∀ a l r queue, validQueue queue →
      validQueue (enqueueSearchNode sameState (extendSearchNode node a l r) queue))
    (queue : PendingSearch State Action Reading) (good : validQueue queue) :
    Sum.casesOn (motive := fun _ => Prop) (scanNodeActions sameState sameReading sameCost step cost actions node queue)
      validWitness validQueue :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let valid := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop) out validWitness validQueue
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ q, validQueue q → valid (scan actions q))
    (fun _ evidence => evidence)
    (fun action more ih q evidence =>
      let fallback := scan more q
      let compared := sameCost (cost node.states.fst action) (cost node.states.snd action)
      let onPair := fun (l r : PProd State Reading) =>
        let child := extendSearchNode node action l r
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan more (enqueueSearchNode sameState child q)) compared) (sameReading l.snd r.snd)
      let onLeft := fun (l : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        (step node.states.snd action) fallback (onPair l)
      have skip := ih q evidence
      checkOption (P := fun l => valid (Option.casesOn (motive := fun _ => Scan) l fallback onLeft))
        (step node.states.fst action) skip (fun l _ =>
          checkOption (P := fun r => valid (Option.casesOn (motive := fun _ => Scan) r fallback (onPair l)))
            (step node.states.snd action) skip (fun r _ =>
              let child := extendSearchNode node action l r
              let advanced := enqueueSearchNode sameState child q
              let hit : Scan := Sum.inl (searchNodeWitness child)
              let next := scan more advanced
              let onReading := Bool.rec (motive := fun _ => Scan) hit next compared
              checkBool (P := fun flag => valid (Bool.rec (motive := fun _ => Scan) fallback onReading flag))
                (sameReading l.snd r.snd) (fun _ => skip) (fun _ =>
                  checkBool (P := fun flag => valid (Bool.rec (motive := fun _ => Scan) hit next flag))
                    compared (fun _ => checksWitness action l r)
                    (fun _ => ih advanced (checksOffer action l r q evidence))))))
    actions queue good

private def nodeDepth {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) : Nat :=
  (searchNodeWitness node).archive.length

private theorem extendNodeDepth {State : Type u} {Action : Type v} {Reading : Type w}
    (node : SearchNode State Action Reading) (action : Action)
    (leftNext rightNext : PProd State Reading) :
    Eq (nodeDepth (extendSearchNode node action leftNext rightNext)) (nodeDepth node).succ :=
  let archive := (searchNodeWitness node).archive
  let edge : PProd Action Reading := ⟨action, leftNext.snd⟩
  have extra : Eq (List.length (archive.append (List.cons edge List.nil))) archive.length.succ :=
    List.rec (motive := fun path => Eq (List.length (path.append (List.cons edge List.nil))) path.length.succ)
      rfl (fun _ _ ih => congrArg Nat.succ ih) archive
  (congrArg List.length (extendedNodeArchive node action leftNext rightNext)).trans extra

/-- Depths are nondecreasing between the two inclusive bounds. -/
private def orderedDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper : Nat) (nodes : List (SearchNode State Action Reading)) : Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun before => Nat.le before upper)
    (fun node _ remaining before => And (Nat.le before (nodeDepth node)) (remaining (nodeDepth node)))
    nodes lower

private theorem widenDepthBound {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper extra : Nat) (nodes : List (SearchNode State Action Reading))
    (grows : Nat.le upper extra) (ordered : orderedDepths lower upper nodes) :
    orderedDepths lower extra nodes :=
  List.rec (motive := fun entries => ∀ lo, orderedDepths lo upper entries → orderedDepths lo extra entries)
    (fun _ bound => Nat.le_trans bound grows)
    (fun node _ ih _ bound => And.intro bound.left (ih (nodeDepth node) bound.right))
    nodes lower ordered

private theorem enqueueAtDepthBound {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading) (lower upper : Nat)
    (atBound : Eq (nodeDepth node) upper) (ordered : orderedDepths lower upper (queuedNodes pending)) :
    orderedDepths lower upper (queuedNodes (enqueueSearchNode sameState node pending)) :=
  let Add := fun (nodes : List (SearchNode State Action Reading)) => List.append nodes (List.cons node List.nil)
  have appendAtBound : ∀ lo nodes, orderedDepths lo upper nodes → orderedDepths lo upper (Add nodes) :=
    fun lo nodes => List.rec
      (motive := fun entries => ∀ floor, orderedDepths floor upper entries → orderedDepths floor upper (Add entries))
      (fun floor bound => And.intro
        (Eq.subst (motive := fun n => Nat.le floor n) atBound.symm bound)
        (Eq.subst (motive := fun n => Nat.le n upper) atBound.symm (Nat.le_refl upper)))
      (fun entry _ ih _ bound => And.intro bound.left (ih (nodeDepth entry) bound.right))
      nodes lo
  have next := Bool.rec (motive := fun skip => orderedDepths lower upper
      (Bool.rec (motive := fun _ => List (SearchNode State Action Reading))
        (Add (queuedNodes pending)) (queuedNodes pending) skip))
    (appendAtBound lower (queuedNodes pending) ordered) ordered (skipsSearchNode sameState node pending)
  Eq.subst (motive := orderedDepths lower upper) (queuedNodes_enqueue sameState node pending).symm next

private theorem scanPreservesDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (node : SearchNode State Action Reading)
    (pending : PendingSearch State Action Reading)
    (ordered : orderedDepths (nodeDepth node) (nodeDepth node).succ (queuedNodes pending)) :
    Sum.casesOn (motive := fun _ => Prop) (scanNodeActions sameState sameReading sameCost step cost actions node pending)
      (fun witness => Eq witness.archive.length (nodeDepth node).succ)
      (fun rest => orderedDepths (nodeDepth node) (nodeDepth node).succ (queuedNodes rest)) :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let depth := nodeDepth node
  let orderedQueue := fun (queue : Queue) => orderedDepths depth depth.succ (queuedNodes queue)
  let valid := fun (result : Scan) => Sum.casesOn (motive := fun _ => Prop) result
    (fun witness => Eq witness.archive.length depth.succ) orderedQueue
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ queue, orderedQueue queue → valid (scan actions queue))
    (fun _ good => good)
    (fun action rest ih queue good =>
      let fallback := scan rest queue
      let onPair := fun (left right : PProd State Reading) =>
        let child := extendSearchNode node action left right
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan rest (enqueueSearchNode sameState child queue))
            (sameCost (cost node.states.fst action) (cost node.states.snd action)))
          (sameReading left.snd right.snd)
      let onLeft := fun (left : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        (step node.states.snd action) fallback (onPair left)
      have skip := ih queue good
      checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => Scan) result fallback onLeft))
        (step node.states.fst action) skip (fun left _ =>
          checkOption (P := fun result => valid
              (Option.casesOn (motive := fun _ => Scan) result fallback (onPair left)))
            (step node.states.snd action) skip (fun right _ =>
              let child := extendSearchNode node action left right
              let updated := enqueueSearchNode sameState child queue
              let compared := sameCost (cost node.states.fst action) (cost node.states.snd action)
              let hit : Scan := Sum.inl (searchNodeWitness child)
              let proceed : Scan := scan rest updated
              have nextDepth := extendNodeDepth node action left right
              let result := Bool.rec (motive := fun _ => Scan) hit proceed compared
              checkBool (P := fun same => valid (Bool.rec (motive := fun _ => Scan) fallback result same))
                (sameReading left.snd right.snd) (fun _ => skip) (fun _ =>
                  checkBool (P := fun same => valid (Bool.rec (motive := fun _ => Scan) hit proceed same))
                    compared (fun _ => nextDepth)
                    (fun _ => ih updated (enqueueAtDepthBound sameState child queue depth depth.succ nextDepth good))))))
    actions pending ordered

private theorem orderedDepthsBound {State : Type u} {Action : Type v} {Reading : Type w}
    (lower upper : Nat) (nodes : List (SearchNode State Action Reading)) :
    orderedDepths lower upper nodes → Nat.le lower upper :=
  List.rec (motive := fun entries => ∀ lo, orderedDepths lo upper entries → Nat.le lo upper)
    (fun _ bound => bound)
    (fun node _ ih _ bound => Nat.le_trans bound.left (ih (nodeDepth node) bound.right))
    nodes lower

private theorem popOrderedDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (pending : PendingSearch State Action Reading) (lower upper : Nat)
    (ordered : orderedDepths lower upper (queuedNodes pending)) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode pending) True
      (fun picked => And (Nat.le lower (nodeDepth picked.fst))
        (orderedDepths (nodeDepth picked.fst) upper (queuedNodes picked.snd))) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Head := Option (PProd Node (List Node))
  let Pop := Option (PProd Node Queue)
  let valid := fun (picked : Head) => Option.casesOn (motive := fun _ => Prop) picked True
    (fun pair => And (Nat.le lower (nodeDepth pair.fst)) (orderedDepths (nodeDepth pair.fst) upper pair.snd))
  let toNodes : Pop → Head := Option.map (fun picked => PProd.mk picked.fst (queuedNodes picked.snd))
  let takeHead := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head)
    nodes Option.none (fun head rest => Option.some (PProd.mk head rest))
  have fromList : valid (takeHead (queuedNodes pending)) :=
    (List.casesOn (motive := fun nodes => orderedDepths lower upper nodes → valid (takeHead nodes))
      (queuedNodes pending) (fun _ => True.intro) (fun _ _ evidence => evidence)) ordered
  have mapped : valid (toNodes (popSearchNode pending)) :=
    Eq.subst (motive := valid) (queuedNodes_pop pending).symm fromList
  (Option.casesOn (motive := fun picked : Pop => valid (toNodes picked) →
      Option.casesOn (motive := fun _ => Prop) picked True (fun pair =>
        And (Nat.le lower (nodeDepth pair.fst)) (orderedDepths (nodeDepth pair.fst) upper (queuedNodes pair.snd))))
    (popSearchNode pending) (fun proof => proof) (fun _ proof => proof)) mapped

private theorem seedSearchDepths {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (starts : List State) :
    orderedDepths Nat.zero Nat.zero
      (queuedNodes (seedSearch (Action := Action) (Reading := Reading) sameState starts)) :=
  let Queue := PendingSearch State Action Reading
  let zeroDepth := fun (queue : Queue) => orderedDepths Nat.zero Nat.zero (queuedNodes queue)
  have after : ∀ (left : State) leftIndex tail index (queue : Queue), zeroDepth queue →
      zeroDepth (seedSearchAfter sameState left leftIndex tail index queue) :=
    fun left leftIndex tail =>
      List.rec (motive := fun states => ∀ i (queue : Queue), zeroDepth queue →
          zeroDepth (seedSearchAfter sameState left leftIndex states i queue))
        (fun _ _ evidence => evidence)
        (fun right _ ih index queue evidence =>
          let root : SearchNode State Action Reading := ⟨⟨left, right⟩, leftIndex, index, List.nil⟩
          ih index.succ (enqueueSearchNode sameState root queue)
            (enqueueAtDepthBound sameState root queue Nat.zero Nat.zero rfl evidence))
        tail
  List.rec (motive := fun states => ∀ i (queue : Queue), zeroDepth queue →
      zeroDepth (seedSearchFrom sameState states i queue))
    (fun _ _ evidence => evidence)
    (fun left tail ih index queue evidence =>
      ih index.succ (seedSearchAfter sameState left index tail index.succ queue)
        (after left index tail index.succ queue evidence))
    starts Nat.zero ⟨List.nil, List.nil, List.nil⟩ (Nat.le_refl Nat.zero)

private theorem falseDoesNotEqualTrue (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) h True.intro

private theorem boolAndTrue (left right : Bool) : Iff (Eq (Bool.and left right) Bool.true)
    (And (Eq left Bool.true) (Eq right Bool.true)) :=
  Bool.rec (motive := fun value => Iff (Eq (Bool.and value right) Bool.true)
      (And (Eq value Bool.true) (Eq right Bool.true)))
    (Iff.intro (fun impossible => False.elim (falseDoesNotEqualTrue impossible))
      (fun proof => False.elim (falseDoesNotEqualTrue proof.left)))
    (Iff.intro (fun proof => And.intro rfl proof) (fun proof => proof.right)) left

private theorem boolOrTrue (left right : Bool) : Iff (Eq (Bool.or left right) Bool.true)
    (Or (Eq left Bool.true) (Eq right Bool.true)) :=
  Bool.rec (motive := fun value => Iff (Eq (Bool.or value right) Bool.true)
      (Or (Eq value Bool.true) (Eq right Bool.true)))
    (Iff.intro Or.inr (fun either => either.elim
      (fun no => False.elim (falseDoesNotEqualTrue no)) (fun yes => yes)))
    (Iff.intro (fun _ => Or.inl rfl) (fun _ => rfl)) left

private def sameUnorderedPair {State : Type u} (p q : PProd State State) : Prop :=
  Or (And (Eq p.fst q.fst) (Eq p.snd q.snd)) (And (Eq p.fst q.snd) (Eq p.snd q.fst))

private def containsMatching {A : Type u} (P : A → Prop) (xs : List A) : Prop :=
  List.rec (motive := fun _ => Prop) False (fun head _ rest => Or (P head) rest) xs

private def coversPair {State : Type u} (p : PProd State State) (visited : List (PProd State State)) : Prop :=
  Or (Eq p.fst p.snd) (containsMatching (sameUnorderedPair p) visited)

private theorem visitedPairCorrect {State : Type u} (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (p : PProd State State) (visited : List (PProd State State)) :
    Iff (Eq (visitedPair sameState p.fst p.snd visited) Bool.true)
      (containsMatching (sameUnorderedPair p) visited) :=
  let matchOrientation := fun (x y : State) => Bool.and (sameState p.fst x) (sameState p.snd y)
  have orientation (x y : State) : Iff (Eq (matchOrientation x y) Bool.true)
      (And (Eq p.fst x) (Eq p.snd y)) :=
    let cmp := boolAndTrue (sameState p.fst x) (sameState p.snd y)
    Iff.intro
      (fun proof =>
        let pair := cmp.mp proof
        And.intro ((stateSound p.fst x).mp pair.left) ((stateSound p.snd y).mp pair.right))
      (fun pair => cmp.mpr (And.intro ((stateSound p.fst x).mpr pair.left) ((stateSound p.snd y).mpr pair.right)))
  have pairCorrect (q : PProd State State) :
      Iff (Eq (Bool.or (matchOrientation q.fst q.snd) (matchOrientation q.snd q.fst)) Bool.true)
        (sameUnorderedPair p q) :=
    let either := boolOrTrue (matchOrientation q.fst q.snd) (matchOrientation q.snd q.fst)
    Iff.intro
      (fun proof => (either.mp proof).elim
        (fun straight => Or.inl ((orientation q.fst q.snd).mp straight))
        (fun swapped => Or.inr ((orientation q.snd q.fst).mp swapped)))
      (fun proof => either.mpr (proof.elim
        (fun straight => Or.inl ((orientation q.fst q.snd).mpr straight))
        (fun swapped => Or.inr ((orientation q.snd q.fst).mpr swapped))))
  List.rec (motive := fun candidates =>
      Iff (Eq (visitedPair sameState p.fst p.snd candidates) Bool.true)
        (containsMatching (sameUnorderedPair p) candidates))
    (Iff.intro falseDoesNotEqualTrue (fun no => False.elim no))
    (fun other rest ih =>
      let matchesHead := Bool.or (matchOrientation other.fst other.snd) (matchOrientation other.snd other.fst)
      let either := boolOrTrue matchesHead (visitedPair sameState p.fst p.snd rest)
      Iff.intro
        (fun proof => (either.mp proof).elim (fun atHead => Or.inl ((pairCorrect other).mp atHead))
          (fun inTail => Or.inr (ih.mp inTail)))
        (fun proof => either.mpr (proof.elim (fun atHead => Or.inl ((pairCorrect other).mpr atHead))
          (fun inTail => Or.inr (ih.mpr inTail)))))
    visited

private theorem skipsSearchNodeCorrect {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading) :
    Iff (Eq (skipsSearchNode sameState node pending) Bool.true) (coversPair node.states pending.visited) :=
  let p := node.states
  let either := boolOrTrue (sameState p.fst p.snd) (visitedPair sameState p.fst p.snd pending.visited)
  let diagonal := stateSound p.fst p.snd
  let seen := visitedPairCorrect sameState stateSound p pending.visited
  Iff.intro (fun proof => (either.mp proof).elim (fun same => Or.inl (diagonal.mp same))
      (fun occurs => Or.inr (seen.mp occurs)))
    (fun proof => either.mpr (proof.elim (fun same => Or.inl (diagonal.mpr same))
      (fun occurs => Or.inr (seen.mpr occurs))))

private theorem matchingPairTrans {State : Type u} {a b c : PProd State State}
    (ab : sameUnorderedPair a b) (bc : sameUnorderedPair b c) : sameUnorderedPair a c :=
  ab.elim
    (fun aligned => bc.elim
      (fun same => Or.inl (And.intro (aligned.left.trans same.left) (aligned.right.trans same.right)))
      (fun swap => Or.inr (And.intro (aligned.left.trans swap.left) (aligned.right.trans swap.right))))
    (fun reversed => bc.elim
      (fun same => Or.inr (And.intro (reversed.left.trans same.right) (reversed.right.trans same.left)))
      (fun swap => Or.inl (And.intro (reversed.left.trans swap.right) (reversed.right.trans swap.left))))

private theorem containsMatchingImplies {A : Type u} {P Q : A → Prop}
    (xs : List A) (implies : ∀ x, P x → Q x) :
    containsMatching P xs → containsMatching Q xs :=
  List.rec (motive := fun entries => containsMatching P entries → containsMatching Q entries)
    (fun no => no)
    (fun head _ ih yes => yes.elim (fun atHead => Or.inl (implies head atHead)) (fun tail => Or.inr (ih tail))) xs

private theorem matchingPairCovered {State : Type u} {p q : PProd State State}
    (visited : List (PProd State State)) (samePair : sameUnorderedPair p q)
    (covered : coversPair q visited) : coversPair p visited :=
  covered.elim
    (fun diagonal => Or.inl (samePair.elim
      (fun aligned => aligned.left.trans (diagonal.trans aligned.right.symm))
      (fun reversed => reversed.left.trans (diagonal.symm.trans reversed.right.symm))))
    (fun found => Or.inr (containsMatchingImplies visited
      (fun _ equivalent => matchingPairTrans samePair equivalent) found))

private theorem enqueueCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (node : SearchNode State Action Reading) (pending : PendingSearch State Action Reading)
    (p : PProd State State) :
    Iff (coversPair p (enqueueSearchNode sameState node pending).visited)
      (Or (coversPair p pending.visited) (sameUnorderedPair p node.states)) :=
  let Queue := PendingSearch State Action Reading
  let added : Queue := ⟨pending.front, List.cons node pending.back, List.cons node.states pending.visited⟩
  let expected := Or (coversPair p pending.visited) (sameUnorderedPair p node.states)
  let whenAdded : Iff (coversPair p added.visited) expected :=
    Iff.intro
      (fun covered => covered.elim (fun same => Or.inl (Or.inl same))
        (fun seen => seen.elim (fun fresh => Or.inr fresh) (fun old => Or.inl (Or.inr old))))
      (fun covered => covered.elim
        (fun old => old.elim Or.inl (fun earlier => Or.inr (Or.inr earlier)))
        (fun fresh => Or.inr (Or.inl fresh)))
  checkBool (P := fun skip => Iff
      (coversPair p (Bool.rec (motive := fun _ => Queue) added pending skip).visited) expected)
    (skipsSearchNode sameState node pending)
    (fun _ => whenAdded)
    (fun skipped =>
      let existing := (skipsSearchNodeCorrect sameState stateSound node pending).mp skipped
      Iff.intro Or.inl
        (fun covered => covered.elim (fun old => old)
          (fun same => matchingPairCovered pending.visited same existing)))

private def preservesCoverage {State : Type u} (before after : List (PProd State State)) : Prop :=
  ∀ p, coversPair p before → coversPair p after

private theorem seedAfterCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (left : State) (leftIndex : Nat) (tail : List State) (rightIndex : Nat)
    (pending : PendingSearch State Action Reading) :
    let visited := (seedSearchAfter sameState left leftIndex tail rightIndex pending).visited
    And (preservesCoverage pending.visited visited)
      (∀ other, containsMatching (Eq other) tail → coversPair ⟨left, other⟩ visited) :=
  let Queue := PendingSearch State Action Reading
  let valid := fun tail index (queue : Queue) =>
    let visited := (seedSearchAfter sameState left leftIndex tail index queue).visited
    And (preservesCoverage queue.visited visited)
      (∀ other, containsMatching (Eq other) tail → coversPair ⟨left, other⟩ visited)
  List.rec (motive := fun tail => ∀ index (queue : Queue), valid tail index queue)
    (fun _ _ => And.intro (fun _ present => present) (fun _ impossible => False.elim impossible))
    (fun head _ ih index queue =>
      let root : SearchNode State Action Reading := ⟨⟨left, head⟩, leftIndex, index, List.nil⟩
      let extended := enqueueSearchNode sameState root queue
      let afterwards := ih index.succ extended
      let coversRoot := enqueueCoverage sameState stateSound root queue
      And.intro (fun p present => afterwards.left p ((coversRoot p).mpr (Or.inl present)))
        (fun other seen => seen.elim
          (fun atHead => afterwards.left ⟨left, other⟩
            ((coversRoot ⟨left, other⟩).mpr (Or.inr (Or.inl (And.intro rfl atHead)))))
          (fun atTail => afterwards.right other atTail)))
    tail rightIndex pending

private theorem seedFromCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (starts : List State) (offset : Nat) (pending : PendingSearch State Action Reading) :
    let visited := (seedSearchFrom sameState starts offset pending).visited
    And (preservesCoverage pending.visited visited) (∀ x y,
      containsMatching (Eq x) starts → containsMatching (Eq y) starts → coversPair ⟨x, y⟩ visited) :=
  let Queue := PendingSearch State Action Reading
  let valid := fun starts offset (queue : Queue) =>
    let visited := (seedSearchFrom sameState starts offset queue).visited
    And (preservesCoverage queue.visited visited) (∀ x y,
      containsMatching (Eq x) starts → containsMatching (Eq y) starts → coversPair ⟨x, y⟩ visited)
  List.rec (motive := fun starts => ∀ offset (queue : Queue), valid starts offset queue)
    (fun _ _ => And.intro (fun _ present => present) (fun _ _ no _ => False.elim no))
    (fun head tail ih index queue =>
      let headSeeds := seedSearchAfter sameState head index tail index.succ queue
      let after := seedAfterCoverage sameState stateSound head index tail index.succ queue
      let rest := ih index.succ headSeeds
      let visited := (seedSearchFrom sameState tail index.succ headSeeds).visited
      And.intro (fun p present => rest.left p (after.left p present))
        (fun x y xMember yMember => xMember.elim
          (fun xHead => yMember.elim
            (fun yHead => Or.inl (xHead.trans yHead.symm))
            (fun yTail =>
              matchingPairCovered (p := ⟨x, y⟩) (q := ⟨head, y⟩) visited (Or.inl (And.intro xHead rfl))
                (rest.left ⟨head, y⟩ (after.right y yTail))))
          (fun xTail => yMember.elim
            (fun yHead =>
              matchingPairCovered (p := ⟨x, y⟩) (q := ⟨head, x⟩) visited (Or.inr (And.intro rfl yHead))
                (rest.left ⟨head, x⟩ (after.right x xTail)))
            (fun yTail => rest.right x y xTail yTail))))
    starts offset pending

private theorem lookupYieldsMember {State : Type u} (states : List State) (index : Nat) (state : State)
    (atIndex : Eq (archiveStartAt states index) (Option.some state)) :
    containsMatching (Eq state) states :=
  let result := fun entries index state => Eq (archiveStartAt entries index) (Option.some state)
  List.rec (motive := fun entries => ∀ index state, result entries index state → containsMatching (Eq state) entries)
    (fun _ _ no => Eq.subst (motive := fun (value : Option State) =>
      Option.casesOn (motive := fun _ => Prop) value True (fun _ => False)) no True.intro)
    (fun head tail ih index state =>
      Nat.rec (motive := fun n => result (List.cons head tail) n state →
          containsMatching (Eq state) (List.cons head tail))
        (fun atHead => Or.inl (congrArg (fun (value : Option State) => value.getD head) atHead.symm))
        (fun n _ atTail => Or.inr (ih n state atTail)) index)
    states index state atIndex

private theorem seedSearchCoversIndexedPair {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (starts : List State) (i j : Nat) (x y : State)
    (atI : Eq (archiveStartAt starts i) (Option.some x))
    (atJ : Eq (archiveStartAt starts j) (Option.some y)) :
    coversPair ⟨x, y⟩ (seedSearch (Action := Action) (Reading := Reading) sameState starts).visited :=
  let initial : PendingSearch State Action Reading := ⟨List.nil, List.nil, List.nil⟩
  (seedFromCoverage sameState stateSound starts Nat.zero initial).right x y
    (lookupYieldsMember starts i x atI) (lookupYieldsMember starts j y atJ)

private def scannedActionCovered {State : Type u} {Reading : Type w}
    (left right : Option (PProd State Reading)) (leftCost rightCost : Int)
    (visited : List (PProd State State)) : Prop :=
  Option.casesOn (motive := fun _ => Prop) left True (fun l =>
    Option.casesOn (motive := fun _ => Prop) right True (fun r =>
      Eq l.snd r.snd → And (Eq leftCost rightCost) (coversPair ⟨l.fst, r.fst⟩ visited)))

private theorem scanRowCoverage {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (node : SearchNode State Action Reading) (actions : List Action) (pending : PendingSearch State Action Reading) :
    Sum.casesOn (motive := fun _ => Prop)
      (scanNodeActions sameState sameReading sameCost step cost actions node pending) (fun _ => True)
      (fun next => And (preservesCoverage pending.visited next.visited)
        (allSearchNodes (fun action => scannedActionCovered (step node.states.fst action)
          (step node.states.snd action) (cost node.states.fst action) (cost node.states.snd action) next.visited) actions)) :=
  let Queue := PendingSearch State Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let read := fun (l r : PProd State Reading) => sameReading l.snd r.snd
  let left := node.states.fst
  let right := node.states.snd
  let checked := fun (q : Queue) (action : Action) => scannedActionCovered (step left action) (step right action)
    (cost left action) (cost right action) q.visited
  let valid := fun actions (queue : Queue) (result : Scan) =>
    Sum.casesOn (motive := fun _ => Prop) result (fun _ => True)
      (fun next => And (preservesCoverage queue.visited next.visited) (allSearchNodes (checked next) actions))
  let scan := fun actions => scanNodeActions sameState sameReading sameCost step cost actions node
  List.rec (motive := fun actions => ∀ queue : Queue, valid actions queue (scan actions queue))
    (fun _ => And.intro (fun _ found => found) True.intro)
    (fun action more ih queue =>
      let leftCost := cost left action
      let rightCost := cost right action
      let leftStep := step left action
      let rightStep := step right action
      let Transition := Option (PProd State Reading)
      let consider := fun (l r : Transition) (result : Scan) =>
        Sum.casesOn (motive := fun _ => Prop) result (fun _ => True)
          (fun next => And (preservesCoverage queue.visited next.visited)
            (And (scannedActionCovered l r leftCost rightCost next.visited) (allSearchNodes (checked next) more)))
      have finishRow (l r : Transition) (current : Queue)
          (includesOld : preservesCoverage queue.visited current.visited)
          (first : ∀ next : Queue, preservesCoverage current.visited next.visited →
            scannedActionCovered l r leftCost rightCost next.visited) :
          consider l r (scan more current) :=
        (Sum.casesOn (motive := fun result => valid more current result → consider l r result)
          (scan more current) (fun _ old => old)
          (fun next old => And.intro (fun p previous => old.left p (includesOld p previous))
            (And.intro (first next old.left) old.right))) (ih current)
      let fallback := scan more queue
      let compared := sameCost leftCost rightCost
      let onPair := fun (l r : PProd State Reading) =>
        let child := extendSearchNode node action l r
        Bool.rec (motive := fun _ => Scan) fallback
          (Bool.rec (motive := fun _ => Scan) (Sum.inl (searchNodeWitness child))
            (scan more (enqueueSearchNode sameState child queue)) compared) (read l r)
      let onLeft := fun (l : PProd State Reading) => Option.casesOn (motive := fun _ => Scan)
        rightStep fallback (onPair l)
      checkOption (P := fun l => consider l rightStep
        (Option.casesOn (motive := fun _ => Scan) l fallback onLeft)) leftStep
        (finishRow Option.none rightStep queue (fun _ found => found) (fun _ _ => True.intro))
        (fun l _ => checkOption (P := fun r => consider (Option.some l) r
          (Option.casesOn (motive := fun _ => Scan) r fallback (onPair l))) rightStep
          (finishRow (Option.some l) Option.none queue (fun _ found => found) (fun _ _ => True.intro))
          (fun r _ =>
            let child := extendSearchNode node action l r
            let enqueued := enqueueSearchNode sameState child queue
            let hit : Scan := Sum.inl (searchNodeWitness child)
            let proceed := scan more enqueued
            let next := Bool.rec (motive := fun _ => Scan) hit proceed compared
            let resultValid := consider (Option.some l) (Option.some r)
            checkBool (P := fun b => resultValid (Bool.rec (motive := fun _ => Scan) fallback next b)) (read l r)
              (fun unequal =>
                finishRow (Option.some l) (Option.some r) queue (fun _ found => found) (fun _ _ equal =>
                  False.elim (falseDoesNotEqualTrue (unequal.symm.trans ((readingSound l.snd r.snd).mpr equal)))))
              (fun _ => checkBool (P := fun b => resultValid (Bool.rec (motive := fun _ => Scan) hit proceed b))
                compared (fun _ => True.intro)
                (fun equal =>
                  have costsAgree := (costSound leftCost rightCost).mp equal
                  let coverage := enqueueCoverage sameState stateSound child queue
                  have childCovered : coversPair child.states enqueued.visited :=
                    (coverage child.states).mpr (Or.inr (Or.inl (And.intro rfl rfl)))
                  finishRow (Option.some l) (Option.some r) enqueued
                    (fun p found => (coverage p).mpr (Or.inl found))
                    (fun _ includesChild _ => And.intro costsAgree (includesChild child.states childCovered)))))))
    actions pending

private theorem containsMatchingAppend {A : Type u} (P : A → Prop) (xs ys : List A) :
    Iff (containsMatching P (xs.append ys)) (Or (containsMatching P xs) (containsMatching P ys)) :=
  List.rec (motive := fun entries => Iff (containsMatching P (entries.append ys))
      (Or (containsMatching P entries) (containsMatching P ys)))
    (Iff.intro Or.inr (fun found => found.elim False.elim (fun inRight => inRight)))
    (fun _ _ ih =>
      Iff.intro (fun found => found.elim (fun atHead => Or.inl (Or.inl atHead))
        (fun inRest => (ih.mp inRest).elim (fun inLeft => Or.inl (Or.inr inLeft)) Or.inr))
      (fun found => found.elim
        (fun inLeft => inLeft.elim Or.inl (fun inTail => Or.inr (ih.mpr (Or.inl inTail))))
        (fun inRight => Or.inr (ih.mpr (Or.inr inRight))))) xs

private def settledRow {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State)) : Prop :=
  ∀ a, containsMatching (Eq a) actions → ∀ l r,
    Eq (step p.fst a) (Option.some l) → Eq (step p.snd a) (Option.some r) →
      Eq l.snd r.snd → And (Eq (cost p.fst a) (cost p.snd a)) (coversPair ⟨l.fst, r.fst⟩ visited)

private theorem allSearchNodesAt {A : Type u} (P : A → Prop) (xs : List A) (x : A) :
    allSearchNodes P xs → containsMatching (Eq x) xs → P x :=
  List.rec (motive := fun entries => allSearchNodes P entries → containsMatching (Eq x) entries → P x)
    (fun _ impossible => False.elim impossible)
    (fun _ _ ih good found => found.elim
      (fun atHead => Eq.subst (motive := P) atHead.symm good.left)
      (fun inTail => ih good.right inTail)) xs

private theorem scannedActionsSettleRow {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State))
    (scanned : allSearchNodes (fun a => scannedActionCovered (step p.fst a) (step p.snd a)
      (cost p.fst a) (cost p.snd a) visited) actions) :
    settledRow step cost actions p visited :=
  fun a listed l _r hl hr reading =>
    let Certified := fun l r => scannedActionCovered l r (cost p.fst a) (cost p.snd a) visited
    have check := allSearchNodesAt (fun a => scannedActionCovered (step p.fst a) (step p.snd a)
      (cost p.fst a) (cost p.snd a) visited) actions a scanned listed
    have right := Eq.subst (motive := Certified (Option.some l)) hr
      (Eq.subst (motive := fun left => Certified left (step p.snd a)) hl check)
    right reading

private theorem diagonalRowSettled {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State) (visited : List (PProd State State))
    (diagonal : Eq p.fst p.snd) : settledRow step cost actions p visited :=
  fun a _ _l r hl hr _ =>
    have agreement := hl.symm.trans ((congrArg (fun s => step s a) diagonal).trans hr)
    And.intro (congrArg (fun s => cost s a) diagonal)
      (Or.inl (congrArg (fun (result : Option (PProd State Reading)) => (result.getD r).fst) agreement))

private theorem popPreservesVisited {State : Type u} {Action : Type v} {Reading : Type w}
    (queue : PendingSearch State Action Reading) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode queue) True
      (fun picked => Eq picked.snd.visited queue.visited) :=
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd (SearchNode State Action Reading) Queue)
  let valid (visited : List (PProd State State)) (picked : Pop) :=
    Option.casesOn (motive := fun _ => Prop) picked True (fun c => Eq c.snd.visited visited)
  let statement := fun (q : Queue) => valid q.visited (popSearchNode q)
  PendingSearch.rec (motive := statement) (fun front back visited =>
    let refill := fun nodes => List.casesOn (motive := fun _ => Pop) nodes Option.none
      (fun node rest => Option.some ⟨node, ⟨rest, List.nil, visited⟩⟩)
    List.casesOn (motive := fun nodes => statement ⟨nodes, back, visited⟩) front
      (List.casesOn (motive := fun nodes => valid visited (refill nodes))
        (reverseOnto back List.nil) True.intro (fun _ _ => rfl))
      (fun _ _ => rfl)) queue

private theorem scanActionsPreserveValidity {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (actions : List Action) (node : SearchNode State Action Reading)
    (nodeValid : validSearchNode step cost starts node)
    (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    Sum.casesOn (motive := fun _ => Prop)
      (scanNodeActions sameState sameReading sameCost step cost actions node pending)
      (archiveMismatchReplays step cost sameReading starts) (validPendingSearch step cost starts) :=
  let ScanResult := Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading)
  let valid := fun (result : ScanResult) =>
    Sum.casesOn (motive := fun _ => Prop) result
      (archiveMismatchReplays step cost sameReading starts) (validPendingSearch step cost starts)
  let scan := fun acts => scanNodeActions sameState sameReading sameCost step cost acts node
  List.rec (motive := fun acts => ∀ queue, validPendingSearch step cost starts queue →
      valid (scan acts queue))
    (fun _ evidence => evidence)
    (fun action tail ih queue evidence =>
      let leftStep := step node.states.fst action
      let rightStep := step node.states.snd action
      let remaining := scan tail
      let fallback := remaining queue
      let onPair := fun (l r : PProd State Reading) =>
        let successor := extendSearchNode node action l r
        Bool.rec (motive := fun _ => ScanResult) fallback
          (Bool.rec (motive := fun _ => ScanResult) (Sum.inl (searchNodeWitness successor))
            (remaining (enqueueSearchNode sameState successor queue))
            (sameCost (cost node.states.fst action) (cost node.states.snd action)))
          (sameReading l.snd r.snd)
      let onLeft := fun (l : PProd State Reading) =>
        Option.casesOn (motive := fun _ => ScanResult) rightStep fallback (onPair l)
      have fallbackValid := ih queue evidence
      checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => ScanResult) result fallback onLeft))
        leftStep fallbackValid (fun l hl =>
          checkOption (P := fun result => valid (Option.casesOn (motive := fun _ => ScanResult) result fallback (onPair l)))
            rightStep fallbackValid (fun r hr =>
              let successor := extendSearchNode node action l r
              let witness := searchNodeWitness successor
              let extended := remaining (enqueueSearchNode sameState successor queue)
              checkBool (P := fun equal => valid (Bool.rec (motive := fun _ => ScanResult) fallback
                (Bool.rec (motive := fun _ => ScanResult) (Sum.inl witness) extended
                  (sameCost (cost node.states.fst action) (cost node.states.snd action))) equal))
                (sameReading l.snd r.snd) (fun _ => fallbackValid) (fun readChecked =>
                  have readingsAgree := (readingSound l.snd r.snd).mp readChecked
                  let costL := cost node.states.fst action
                  let costR := cost node.states.snd action
                  checkBool (P := fun equal => valid (Bool.rec (motive := fun _ => ScanResult)
                    (Sum.inl witness) extended equal)) (sameCost costL costR)
                    (fun costChecked =>
                      have unequal : Not (Eq costL costR) := fun h =>
                        falseDoesNotEqualTrue (costChecked.symm.trans ((costSound costL costR).mpr h))
                      extendSearchNodeMismatch step cost sameReading readingSound starts node action l r
                        nodeValid hl hr readingsAgree unequal)
                    (fun costChecked =>
                      have successorValid := extendValidSearchNode step cost starts node action l r nodeValid
                        hl hr readingsAgree ((costSound costL costR).mp costChecked)
                      ih (enqueueSearchNode sameState successor queue)
                        (enqueuePreservesValidity sameState step cost starts successor queue
                          successorValid evidence))))))
    actions pending pendingValid



private theorem reverseOntoValid {A : Type u} (P : A → Prop) (xs tail : List A)
    (validXs : allSearchNodes P xs) (validTail : allSearchNodes P tail) :
    allSearchNodes P (reverseOnto xs tail) :=
  List.rec (motive := fun entries => ∀ (suffix : List A),
      allSearchNodes P entries → allSearchNodes P suffix →
      allSearchNodes P (reverseOnto entries suffix))
    (fun _ _ evidence => evidence)
    (fun head _ ih suffix entriesValid suffixValid =>
      ih (List.cons head suffix) entriesValid.right (And.intro entriesValid.left suffixValid))
    xs tail validXs validTail

private theorem popSearchNodeValid {State : Type u} {Action : Type v} {Reading : Type w}
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (starts : List State) (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode pending) True
      (fun picked => And (validSearchNode step cost starts picked.fst)
        (validPendingSearch step cost starts picked.snd)) :=
  let nodeValid := validSearchNode step cost starts
  let reversed := reverseOnto pending.back List.nil
  have reversedValid : allSearchNodes nodeValid reversed :=
    reverseOntoValid nodeValid pending.back List.nil pendingValid.right True.intro
  let resultValid := fun (result : Option (PProd (SearchNode State Action Reading)
        (PendingSearch State Action Reading))) =>
    Option.casesOn (motive := fun _ => Prop) result True
      (fun picked => And (nodeValid picked.fst) (validPendingSearch step cost starts picked.snd))
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  let fromReversed := fun (nodes : List (SearchNode State Action Reading)) =>
    List.casesOn (motive := fun _ => Popped) nodes Option.none
      (fun head rest => Option.some ⟨head, {pending with front := rest, back := List.nil}⟩)
  have reversedResultValid : resultValid (fromReversed reversed) :=
    (List.casesOn (motive := fun nodes => allSearchNodes nodeValid nodes →
        resultValid (fromReversed nodes)) reversed (fun _ => True.intro)
      (fun _ _ evidence =>
        And.intro evidence.left (And.intro evidence.right True.intro))) reversedValid
  let fromFront := fun (nodes : List (SearchNode State Action Reading)) =>
    List.casesOn (motive := fun _ => Popped) nodes (fromReversed reversed)
      (fun head rest => Option.some ⟨head, {pending with front := rest}⟩)
  (List.casesOn (motive := fun nodes => allSearchNodes nodeValid nodes →
      resultValid (fromFront nodes)) pending.front (fun _ => reversedResultValid)
    (fun _ _ evidence =>
      And.intro evidence.left (And.intro evidence.right pendingValid.right))) pendingValid.left



private def startsAtIndices {State : Type u} (lookup : Nat → Option State)
    (states : List State) (offset : Nat) : Prop :=
  List.rec (motive := fun _ => Nat → Prop) (fun _ => True)
    (fun head _ rest index => And (Eq (lookup index) (Option.some head)) (rest index.succ))
    states offset

private theorem shiftStartsAtIndices {State : Type u} (lookup : Nat → Option State)
    (states : List State) (offset : Nat)
    (found : startsAtIndices (fun n => lookup n.succ) states offset) :
    startsAtIndices lookup states offset.succ :=
  List.rec (motive := fun xs => ∀ n,
      startsAtIndices (fun index => lookup index.succ) xs n → startsAtIndices lookup xs n.succ)
    (fun _ evidence => evidence)
    (fun _ _ ih n evidence => And.intro evidence.left (ih n.succ evidence.right))
    states offset found

private theorem allStartsAtIndices {State : Type u} (states : List State) :
    startsAtIndices (archiveStartAt states) states Nat.zero :=
  List.rec (motive := fun xs => startsAtIndices (archiveStartAt xs) xs Nat.zero)
    True.intro
    (fun head tail ih => And.intro rfl
      (shiftStartsAtIndices (archiveStartAt (List.cons head tail)) tail Nat.zero ih)) states

private theorem seedSearchAfterValid {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State)
    (left : State) (leftIndex : Nat) (leftAt : Eq (archiveStartAt starts leftIndex) (Option.some left))
    (tail : List State) (rightIndex : Nat) (tailAt : startsAtIndices (archiveStartAt starts) tail rightIndex)
    (pending : PendingSearch State Action Reading)
    (pendingValid : validPendingSearch step cost starts pending) :
    validPendingSearch step cost starts (seedSearchAfter sameState left leftIndex tail rightIndex pending) :=
  List.rec (motive := fun rights => ∀ index, startsAtIndices (archiveStartAt starts) rights index →
    ∀ queue, validPendingSearch step cost starts queue →
      validPendingSearch step cost starts (seedSearchAfter sameState left leftIndex rights index queue))
    (fun _ _ _ evidence => evidence)
    (fun right _ ih index positions queue evidence =>
      let root : SearchNode State Action Reading := ⟨⟨left, right⟩, leftIndex, index, List.nil⟩
      have rootValid : validSearchNode step cost starts root :=
        Exists.intro left (Exists.intro right (Exists.intro Int.zero
          (And.intro leftAt (And.intro positions.left
            (And.intro (And.intro rfl rfl) (And.intro rfl rfl))))))
      ih index.succ positions.right (enqueueSearchNode sameState root queue)
        (enqueuePreservesValidity sameState step cost starts root queue rootValid evidence))
    tail rightIndex tailAt pending pendingValid

private theorem seedSearchValid {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (starts : List State) :
    validPendingSearch step cost starts (seedSearch sameState starts) :=
  List.rec (motive := fun states => ∀ i, startsAtIndices (archiveStartAt starts) states i →
      ∀ pending, validPendingSearch step cost starts pending →
        validPendingSearch step cost starts (seedSearchFrom sameState states i pending))
    (fun _ _ _ evidence => evidence)
    (fun left tail ih index positions queue evidence =>
      ih index.succ positions.right (seedSearchAfter sameState left index tail index.succ queue)
        (seedSearchAfterValid sameState step cost starts left index positions.left tail index.succ
          positions.right queue evidence))
    starts Nat.zero (allStartsAtIndices starts) ⟨List.nil, List.nil, List.nil⟩
    (And.intro True.intro True.intro)



/-- Any reported mismatch can be replayed from its two original start positions.
    This holds even if the search stops before it has processed every pair. -/
theorem searchArchiveClock_sound {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ p q, Iff (Eq (sameReading p q) Bool.true) (Eq p q))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ p q, Iff (Eq (sameCost p q) Bool.true) (Eq p q))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (witness : ArchiveMismatch Action Reading)
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch witness)) :
    archiveMismatchReplays step cost sameReading starts witness :=
  let Queue := PendingSearch State Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let Result := ArchiveSearchResult Action Reading
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let ValidResult := fun (res : Result) => ArchiveSearchResult.rec (motive := fun _ => Prop)
    True (archiveMismatchReplays step cost sameReading starts) True res
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  have validRun : ∀ n (pending : Queue), validPendingSearch step cost starts pending →
      ValidResult (run n pending) :=
    Nat.rec (motive := fun n => ∀ pending : Queue, validPendingSearch step cost starts pending →
        ValidResult (run n pending))
      (fun pending _ => Option.casesOn
        (motive := fun n : Popped => ValidResult
          (Option.casesOn (motive := fun _ => Result) n ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode pending) True.intro (fun _ => True.intro))
      (fun n ih pending queueValid =>
        let goodPop := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop)
          picked True (fun pair => And (validSearchNode step cost starts pair.fst)
            (validPendingSearch step cost starts pair.snd))
        checkOption (P := fun picked => ValidResult (scanNext scan (run n) picked))
          (popSearchNode pending) True.intro (fun picked got =>
            have both := Eq.subst (motive := goodPop) got
              (popSearchNodeValid step cost starts pending queueValid)
            let InputValid := fun scanResult => Sum.casesOn (motive := fun _ => Prop)
              scanResult (archiveMismatchReplays step cost sameReading starts)
              (validPendingSearch step cost starts)
            let returnOrContinue := fun scanResult =>
              Sum.casesOn (motive := fun _ => Result) scanResult ArchiveSearchResult.mismatch (run n)
            have scanned := scanActionsPreserveValidity sameState sameReading readingSound sameCost
              costSound step cost starts actions picked.fst both.left picked.snd both.right
            (Sum.casesOn (motive := fun result => InputValid result →
                  ValidResult (returnOrContinue result)) (scan picked.fst picked.snd)
              (fun _ replays => replays) (fun pendingAfter actionsValid => ih pendingAfter actionsValid))
              scanned))
  have beforeReturning := validRun fuel (seedSearch sameState starts) (seedSearchValid sameState step cost starts)
  Eq.subst (motive := ValidResult) found beforeReturning


/-- A mismatch uses at least one action and at most as many actions as the
    search's budget of pair scans. -/
theorem searchArchiveClock_length_bounds {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (starts : List State) (fuel : Nat)
    (witness : ArchiveMismatch Action Reading)
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch witness)) :
    And (Nat.le Nat.one witness.archive.length) (Nat.le witness.archive.length fuel) :=
  let Queue := PendingSearch State Action Reading
  let Result := ArchiveSearchResult Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  let lengthWithin := fun (lo hi : Nat) (hit : ArchiveMismatch Action Reading) =>
    And (Nat.le lo.succ hit.archive.length) (Nat.le hit.archive.length hi)
  let valid := fun (lo hi : Nat) (res : Result) => ArchiveSearchResult.rec (motive := fun _ => Prop)
    True (lengthWithin lo hi) True res
  have boundedRun : ∀ (n lo hi : Nat) (queue : Queue),
      Nat.le hi (Nat.succ lo) → orderedDepths lo hi (queuedNodes queue) → valid lo (hi.add n) (run n queue) :=
    Nat.rec (motive := fun n => ∀ (lo hi : Nat) (queue : Queue),
        Nat.le hi (Nat.succ lo) → orderedDepths lo hi (queuedNodes queue) → valid lo (hi.add n) (run n queue))
      (fun lo hi queue _ _ => Option.casesOn
        (motive := fun picked : Popped => valid lo (hi.add Nat.zero)
          (Option.casesOn (motive := fun _ => Result) picked ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode queue) True.intro (fun _ => True.intro))
      (fun n ih lo hi queue span ordered =>
        let goodPop := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop) picked True
          (fun pair => And (Nat.le lo (nodeDepth pair.fst))
            (orderedDepths (nodeDepth pair.fst) hi (queuedNodes pair.snd)))
        checkOption (P := fun picked => valid lo (hi.add n.succ) (scanNext scan (run n) picked))
          (popSearchNode queue) True.intro (fun picked pickedEq =>
            let node := picked.fst
            let rest := picked.snd
            let d := nodeDepth node
            have evidence : goodPop (Option.some picked) := Eq.subst (motive := goodPop) pickedEq
              (popOrderedDepths queue lo hi ordered)
            have dUpper := orderedDepthsBound d hi (queuedNodes rest) evidence.right
            have depthSpan : Nat.le hi lo.succ := span
            have lowerSteps : Nat.le lo.succ d.succ := Nat.succ_le_succ evidence.left
            have room := widenDepthBound d hi d.succ (queuedNodes rest)
              (Nat.le_trans depthSpan lowerSteps) evidence.right
            let validRow := fun (out : Sum (ArchiveMismatch Action Reading) Queue) =>
              Sum.casesOn (motive := fun _ => Prop) out (fun hit => Eq hit.archive.length d.succ)
                (fun next => orderedDepths d d.succ (queuedNodes next))
            have fixedRow := scanPreservesDepths sameState sameReading sameCost step cost actions node rest room
            let result := fun out => Sum.casesOn (motive := fun _ => Result)
              out ArchiveSearchResult.mismatch (run n)
            have shifted (upper : Nat) : Eq (upper.succ.add n) (upper.add n.succ) :=
              (Nat.succ_add upper n).trans (Nat.add_succ upper n).symm
            (Sum.casesOn (motive := fun out => validRow out → valid lo (hi.add n.succ) (result out))
              (scan node rest)
              (fun _ atDepth =>
                have hUpper : Nat.le d.succ (hi.add n.succ) :=
                  Eq.subst (motive := fun bound => Nat.le d.succ bound) (shifted hi)
                    (Nat.le_trans (Nat.succ_le_succ dUpper) (Nat.le_add_right hi.succ n))
                Eq.subst (motive := fun len => And (Nat.le lo.succ len) (Nat.le len (hi.add n.succ)))
                  atDepth.symm (And.intro (Nat.succ_le_succ evidence.left) hUpper))
              (fun next depths =>
                let widen := fun res => valid d (d.succ.add n) res → valid lo (hi.add n.succ) res
                (ArchiveSearchResult.rec (motive := widen)
                  (fun v => v)
                  (fun _hit v => And.intro (Nat.le_trans lowerSteps v.left)
                    (Nat.le_trans v.right (Eq.subst (motive := fun bound => Nat.le (d.succ.add n) bound)
                      (shifted hi) (Nat.add_le_add_right (Nat.succ_le_succ dUpper) n))))
                  (fun v => v) (run n next)) (ih d d.succ next (Nat.le_refl d.succ) depths))) fixedRow))
  let seeds := seedSearch sameState starts
  have verified := boundedRun fuel Nat.zero Nat.zero seeds (Nat.le.step (Nat.le_refl Nat.zero)) (seedSearchDepths sameState starts)
  have bounds : lengthWithin Nat.zero (Nat.zero.add fuel) witness :=
    Eq.subst (motive := valid Nat.zero (Nat.zero.add fuel)) found verified
  And.intro bounds.left (Eq.subst (motive := fun hi => Nat.le witness.archive.length hi)
    (Nat.zero_add fuel) bounds.right)

private def keepsTerminalResult {Action : Type v} {Reading : Type w}
    (earlier later : ArchiveSearchResult Action Reading) : Prop :=
  ArchiveSearchResult.rec (motive := fun _ => Prop) (Eq later ArchiveSearchResult.exhausted)
    (fun hit => Eq later (ArchiveSearchResult.mismatch hit)) True earlier

private theorem keepsTerminalResult_trans {Action : Type v} {Reading : Type w}
    (a b c : ArchiveSearchResult Action Reading)
    (ab : keepsTerminalResult a b) (bc : keepsTerminalResult b c) :
    keepsTerminalResult a c :=
  (ArchiveSearchResult.rec (motive := fun result => keepsTerminalResult result b → keepsTerminalResult result c)
    (fun same => Eq.subst (motive := fun r => keepsTerminalResult r c) same bc)
    (fun _ same => Eq.subst (motive := fun r => keepsTerminalResult r c) same bc)
    (fun _ => True.intro) a) ab

/-- Extending the scan budget preserves a returned witness or an empty queue. -/
theorem searchArchiveClock_terminal_add_fuel {State : Type u} {Action : Type v} {Reading : Type w}
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool)
    (sameCost : Int → Int → Bool) (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (starts : List State) (fuel extra : Nat)
    (result : ArchiveSearchResult Action Reading)
    (terminal : Not (Eq result ArchiveSearchResult.fuelExhausted))
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel) result) :
    Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts (fuel.add extra)) result :=
  let Queue := PendingSearch State Action Reading
  let Result := ArchiveSearchResult Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  have holds (res : Result) : keepsTerminalResult res res :=
    ArchiveSearchResult.rec (motive := fun res => keepsTerminalResult res res) rfl (fun _ => rfl) True.intro res
  have oneMore : ∀ n (queue : Queue), keepsTerminalResult (run n queue) (run n.succ queue) :=
    Nat.rec (motive := fun n => ∀ queue : Queue, keepsTerminalResult (run n queue) (run n.succ queue))
      (fun queue =>
        let atZero := fun (picked : Popped) => Option.casesOn (motive := fun _ => Result)
          picked ArchiveSearchResult.exhausted (fun _ => ArchiveSearchResult.fuelExhausted)
        Option.casesOn (motive := fun picked : Popped =>
            keepsTerminalResult (atZero picked) (scanNext scan (run Nat.zero) picked))
          (popSearchNode queue) rfl (fun _ => True.intro))
      (fun n ih queue =>
        Option.casesOn (motive := fun picked : Popped =>
            keepsTerminalResult (scanNext scan (run n) picked) (scanNext scan (run n.succ) picked))
          (popSearchNode queue) rfl (fun pair =>
            let report := fun (out : Scan) => Sum.casesOn (motive := fun _ => Result)
              out ArchiveSearchResult.mismatch
            Sum.casesOn (motive := fun (out : Scan) =>
                keepsTerminalResult (report out (run n)) (report out (run n.succ)))
              (scan pair.fst pair.snd) (fun _ => rfl) ih))
  let seeds : Queue := seedSearch sameState starts
  let change := fun (added : Nat) => keepsTerminalResult (run fuel seeds) (run (fuel.add added) seeds)
  have allExtra : change extra := Nat.rec (motive := change)
    (Eq.subst (motive := fun n => keepsTerminalResult (run fuel seeds) (run n seeds)) (Nat.add_zero fuel).symm
      (holds (run fuel seeds)))
    (fun k h => Eq.subst (motive := fun n => keepsTerminalResult (run fuel seeds) (run n seeds))
      (Nat.add_succ fuel k).symm
        (keepsTerminalResult_trans (run fuel seeds) (run (fuel.add k) seeds) (run (fuel.add k).succ seeds)
          h (oneMore (fuel.add k) seeds))) extra
  let later := run (fuel.add extra) seeds
  have remains := Eq.subst (motive := fun previous => keepsTerminalResult previous later) found allExtra
  (ArchiveSearchResult.rec (motive := fun previous =>
      Not (Eq previous ArchiveSearchResult.fuelExhausted) →
        keepsTerminalResult previous later → Eq later previous)
    (fun _ eq => eq) (fun _ _ eq => eq) (fun impossible _ => False.elim (impossible rfl)) result)
    terminal remains

section
variable {State : Type u} {Action : Type v} {Reading : Type w}

private def historyKeys (nodes : List (SearchNode State Action Reading)) : List (PProd State State) :=
  List.rec List.nil (fun node _ rest => List.cons node.states rest) nodes

private def rankedPairCovered (depth : Nat) (p : PProd State State)
    (nodes : List (SearchNode State Action Reading)) : Prop :=
  Or (Eq p.fst p.snd) (containsMatching
    (fun node => And (sameUnorderedPair p node.states) (Nat.le (nodeDepth node) depth)) nodes)

private theorem rankedPairCoveredAtBound (depth : Nat) (p : PProd State State)
    (nodes : List (SearchNode State Action Reading))
    (within : allSearchNodes (fun node => Nat.le (nodeDepth node) depth) nodes)
    (covered : coversPair p (historyKeys nodes)) : rankedPairCovered depth p nodes :=
  let known := fun (node : SearchNode State Action Reading) =>
    And (sameUnorderedPair p node.states) (Nat.le (nodeDepth node) depth)
  have combine : ∀ history : List (SearchNode State Action Reading),
      allSearchNodes (fun node => Nat.le (nodeDepth node) depth) history →
      containsMatching (sameUnorderedPair p) (historyKeys history) → containsMatching known history :=
    List.rec (motive := fun history => allSearchNodes (fun node => Nat.le (nodeDepth node) depth) history →
      containsMatching (sameUnorderedPair p) (historyKeys history) → containsMatching known history)
      (fun _ impossible => impossible)
      (fun _ _ ih sizes found => found.elim
        (fun atHead => Or.inl (And.intro atHead sizes.left))
        (fun inTail => Or.inr (ih sizes.right inTail)))
  covered.elim Or.inl (fun present => Or.inr (combine nodes within present))

private theorem rankedPairCoveredMonotone (lower upper : Nat) (p : PProd State State)
    (nodes : List (SearchNode State Action Reading)) (ordered : Nat.le lower upper)
    (covered : rankedPairCovered lower p nodes) : rankedPairCovered upper p nodes :=
  covered.elim Or.inl (fun found => Or.inr (containsMatchingImplies nodes
    (fun _ evidence => And.intro evidence.left (Nat.le_trans evidence.right ordered)) found))

private theorem settledRowRanksSuccessors
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (p : PProd State State)
    (history : List (SearchNode State Action Reading)) (limit : Nat)
    (within : allSearchNodes (fun node => Nat.le (nodeDepth node) limit) history)
    (settled : settledRow step cost actions p (historyKeys history)) :
    ∀ a, containsMatching (Eq a) actions → ∀ l r,
      Eq (step p.fst a) (Option.some l) → Eq (step p.snd a) (Option.some r) →
        Eq l.snd r.snd → And (Eq (cost p.fst a) (cost p.snd a))
          (rankedPairCovered limit ⟨l.fst, r.fst⟩ history) :=
  fun a listed l r hl hr read =>
    have next := settled a listed l r hl hr read
    And.intro next.left (rankedPairCoveredAtBound limit ⟨l.fst, r.fst⟩ history within next.right)

private def nodeIn {N : Type u} (node : N) (nodes : List N) : Prop :=
  containsMatching (Eq node) nodes

private def rankedHistoryExtension
    (original : PendingSearch State Action Reading)
    (originalHistory : List (SearchNode State Action Reading)) (limit : Nat)
    (queue : PendingSearch State Action Reading)
    (history : List (SearchNode State Action Reading)) : Prop :=
  And (Eq (historyKeys history) queue.visited)
    (And (allSearchNodes (fun node => Nat.le (nodeDepth node) limit) history)
      (And (∀ node, nodeIn node originalHistory → nodeIn node history)
        (And (∀ node, nodeIn node (queuedNodes original) → nodeIn node (queuedNodes queue))
          (∀ node, nodeIn node history → Or (nodeIn node originalHistory) (nodeIn node (queuedNodes queue))))))

private theorem extendRankedHistory
    (sameState : State → State → Bool)
    (original current : PendingSearch State Action Reading)
    (originalHistory currentHistory : List (SearchNode State Action Reading))
    (limit : Nat) (node : SearchNode State Action Reading) (nodeBound : Nat.le (nodeDepth node) limit)
    (extension : rankedHistoryExtension original originalHistory limit current currentHistory) :
    Exists (rankedHistoryExtension original originalHistory limit (enqueueSearchNode sameState node current)) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let skip := skipsSearchNode sameState node current
  let add : Queue := ⟨current.front, List.cons node current.back, List.cons node.states current.visited⟩
  let update := fun (bit : Bool) => Bool.rec (motive := fun _ => Queue) add current bit
  let invariant := rankedHistoryExtension original originalHistory limit
  checkBool (P := fun bit => Exists (invariant (update bit))) skip
    (fun _ =>
      have appended : Eq (queuedNodes add) ((queuedNodes current).append (List.cons node List.nil)) :=
        (congrArg (List.append current.front)
          (reverseOnto_append current.back List.nil (List.cons node List.nil))).trans
          (appendAssociative current.front (reverseOnto current.back List.nil) (List.cons node List.nil)).symm
      have retain (old : Node) (inQueue : nodeIn old (queuedNodes current)) : nodeIn old (queuedNodes add) :=
        Eq.subst (motive := nodeIn old) appended.symm
          ((containsMatchingAppend (Eq old) (queuedNodes current) (List.cons node List.nil)).mpr (Or.inl inQueue))
      have join (fresh : Node) (same : Eq fresh node) : nodeIn fresh (queuedNodes add) :=
        Eq.subst (motive := nodeIn fresh) appended.symm
          ((containsMatchingAppend (Eq fresh) (queuedNodes current) (List.cons node List.nil)).mpr
            (Or.inr (Or.inl same)))
      Exists.intro (List.cons node currentHistory)
        (And.intro (congrArg (List.cons node.states) extension.left)
          (And.intro (And.intro nodeBound extension.right.left)
            (And.intro (fun old had => Or.inr (extension.right.right.left old had))
              (And.intro (fun old waiting => retain old (extension.right.right.right.left old waiting))
                (fun candidate found => found.elim (fun fresh => Or.inr (join candidate fresh))
                  (fun previous => (extension.right.right.right.right candidate previous).elim Or.inl
                    (fun waiting => Or.inr (retain candidate waiting)))))))))
    (fun _ => Exists.intro currentHistory extension)

private def historyTracksRow
    (original : PendingSearch State Action Reading) (known : List (SearchNode State Action Reading))
    (limit : Nat) (out : Sum (ArchiveMismatch Action Reading) (PendingSearch State Action Reading)) : Prop :=
  Sum.casesOn (motive := fun _ => Prop) out (fun _ => True) (fun next =>
    Exists (rankedHistoryExtension original known limit next))

private theorem scanFollowsRankedHistory
    (sameState : State → State → Bool) (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (original : PendingSearch State Action Reading) (known : List (SearchNode State Action Reading))
    (node : SearchNode State Action Reading) (actions : List Action)
    (queue : PendingSearch State Action Reading) (history : List (SearchNode State Action Reading))
    (tracked : rankedHistoryExtension original known (nodeDepth node).succ queue history) :
    historyTracksRow original known (nodeDepth node).succ
      (scanNodeActions sameState sameReading sameCost step cost actions node queue) :=
  let limit := (nodeDepth node).succ
  let Keeps := fun next => Exists (rankedHistoryExtension original known limit next)
  scanPreservesInvariant sameState sameReading sameCost step cost node actions Keeps (fun _ => True)
    (fun _ _ _ => True.intro)
    (fun a l r current evidence => evidence.elim (fun prior proof =>
      let child := extendSearchNode node a l r
      have within : Nat.le (nodeDepth child) limit :=
        Eq.subst (motive := fun depth => Nat.le depth limit) (extendNodeDepth node a l r).symm (Nat.le_refl limit)
      extendRankedHistory sameState original current known prior limit child within proof))
    queue (Exists.intro history tracked)

private theorem seedBuildsRankedHistory (sameState : State → State → Bool)
    (starts : List State) :
    Exists (rankedHistoryExtension
      (⟨List.nil, List.nil, List.nil⟩ : PendingSearch State Action Reading)
      List.nil Nat.zero (seedSearch sameState starts)) :=
  let Queue := PendingSearch State Action Reading
  let Node := SearchNode State Action Reading
  let blank : Queue := ⟨List.nil, List.nil, List.nil⟩
  let keeps := rankedHistoryExtension blank List.nil Nat.zero
  let step := fun (q : Queue) (node : Node) => enqueueSearchNode sameState node q
  have seedsAfter (x : State) (index : Nat) (rest : List State) :
      ∀ j (queue : Queue) past, keeps queue past →
        Exists (keeps (seedSearchAfter sameState x index rest j queue)) :=
    List.rec (motive := fun xs => ∀ j (q : Queue) past, keeps q past →
      Exists (keeps (seedSearchAfter sameState x index xs j q)))
      (fun _ _ past good => Exists.intro past good)
      (fun y _ ih j q past good =>
        let node : Node := ⟨⟨x, y⟩, index, j, List.nil⟩
        (extendRankedHistory sameState blank q List.nil past Nat.zero node (Nat.le_refl Nat.zero) good).elim
          (fun extended proof => ih j.succ (step q node) extended proof))
      rest
  (List.rec (motive := fun xs => ∀ i (q : Queue) past, keeps q past →
      Exists (keeps (seedSearchFrom sameState xs i q)))
    (fun _ _ past good => Exists.intro past good)
    (fun x rest ih i q past good =>
      (seedsAfter x i rest i.succ q past good).elim
        (fun h evidence => ih i.succ (seedSearchAfter sameState x i rest i.succ q) h evidence))
    starts Nat.zero blank List.nil)
    (And.intro rfl (And.intro True.intro (And.intro (fun _ no => no)
      (And.intro (fun _ no => no) (fun _ no => False.elim no)))))

private theorem containsMatchingWitness {X : Type u} (P : X → Prop)
    (nodes : List X) (found : containsMatching P nodes) :
    Exists (fun node => And (nodeIn node nodes) (P node)) :=
  List.rec (motive := fun xs => containsMatching P xs → Exists (fun node => And (nodeIn node xs) (P node)))
    (fun no => False.elim no)
    (fun node _ ih evidence => evidence.elim
      (fun here => Exists.intro node (And.intro (Or.inl rfl) here))
      (fun rest => (ih rest).elim (fun witness h => Exists.intro witness (And.intro (Or.inr h.left) h.right))))
    nodes found

private theorem memberMatches {X : Type u} (P : X → Prop)
    (nodes : List X) (node : X) (present : nodeIn node nodes) (holds : P node) :
    containsMatching P nodes :=
  containsMatchingImplies nodes (fun _ equal => Eq.subst (motive := P) equal holds) present

private theorem retainedNodesPreserveRanks
    (earlier later : List (SearchNode State Action Reading))
    (retains : ∀ node, nodeIn node earlier → nodeIn node later)
    (depth : Nat) (p : PProd State State) (known : rankedPairCovered depth p earlier) :
    rankedPairCovered depth p later :=
  let spec := fun (node : SearchNode State Action Reading) =>
    And (sameUnorderedPair p node.states) (Nat.le (nodeDepth node) depth)
  known.elim Or.inl (fun present => Or.inr ((containsMatchingWitness spec earlier present).elim
    (fun node h => memberMatches spec later node (retains node h.left) h.right)))

private theorem popSplitsQueue (queue : PendingSearch State Action Reading) :
    Option.casesOn (motive := fun _ => Prop) (popSearchNode queue) (Eq (queuedNodes queue) List.nil)
      (fun picked => Eq (queuedNodes queue) (List.cons picked.fst (queuedNodes picked.snd))) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd Node Queue)
  let Head := Option (PProd Node (List Node))
  let rebuild := fun (head : Head) => Option.casesOn (motive := fun _ => List Node) head List.nil
    (fun pair => List.cons pair.fst pair.snd)
  let selected := fun (nodes : List Node) => List.casesOn (motive := fun _ => Head) nodes Option.none
    (fun n rest => Option.some (PProd.mk n rest))
  let fromQueue : Pop → Head := Option.map (fun picked => PProd.mk picked.fst (queuedNodes picked.snd))
  have roundTrip : Eq (rebuild (selected (queuedNodes queue))) (queuedNodes queue) :=
    List.casesOn (motive := fun nodes => Eq (rebuild (selected nodes)) nodes) (queuedNodes queue) rfl (fun _ _ => rfl)
  have reconstructed := ((congrArg rebuild (queuedNodes_pop queue)).trans roundTrip).symm
  (Option.casesOn (motive := fun result : Pop => Eq (queuedNodes queue) (rebuild (fromQueue result)) →
      Option.casesOn (motive := fun _ => Prop) result (Eq (queuedNodes queue) List.nil)
        (fun picked => Eq (queuedNodes queue) (List.cons picked.fst (queuedNodes picked.snd))))
    (popSearchNode queue) (fun eq => eq) (fun _ eq => eq)) reconstructed

private theorem orderedDepthsBoundsMember
    (lower upper : Nat) (nodes : List (SearchNode State Action Reading))
    (ordered : orderedDepths lower upper nodes) (chosen : SearchNode State Action Reading)
    (present : nodeIn chosen nodes) : Nat.le lower (nodeDepth chosen) :=
  List.rec (motive := fun entries => ∀ low, orderedDepths low upper entries →
      nodeIn chosen entries → Nat.le low (nodeDepth chosen))
    (fun _ _ empty => False.elim empty)
    (fun node _ ih low ordered found => found.elim
      (fun atHead => Eq.subst (motive := fun target => Nat.le low (nodeDepth target)) atHead.symm ordered.left)
      (fun inTail => Nat.le_trans ordered.left (ih (nodeDepth node) ordered.right inTail)))
    nodes lower ordered present

private def rankedRow
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int) (actions : List Action)
    (p : PProd State State) (depth : Nat) (history : List (SearchNode State Action Reading)) : Prop :=
  ∀ a, containsMatching (Eq a) actions → ∀ l r,
    Eq (step p.fst a) (Option.some l) → Eq (step p.snd a) (Option.some r) →
      Eq l.snd r.snd → And (Eq (cost p.fst a) (cost p.snd a)) (rankedPairCovered depth ⟨l.fst, r.fst⟩ history)

private theorem transportRankedPair
    (depth : Nat) (p q : PProd State State) (history : List (SearchNode State Action Reading))
    (same : sameUnorderedPair p q) (covered : rankedPairCovered depth q history) :
    rankedPairCovered depth p history :=
  covered.elim
    (fun diagonal => Or.inl (same.elim
      (fun aligned => aligned.left.trans (diagonal.trans aligned.right.symm))
      (fun reversed => reversed.left.trans (diagonal.symm.trans reversed.right.symm))))
    (fun found => Or.inr (containsMatchingImplies history
      (fun _ evidence => And.intro (matchingPairTrans same evidence.left) evidence.right) found))

private theorem transportRankedRow
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (history : List (SearchNode State Action Reading))
    (p q : PProd State State) (depth : Nat)
    (same : sameUnorderedPair p q) (row : rankedRow step cost actions q depth history) :
    rankedRow step cost actions p depth history :=
  let move := fun (x y : State) (a : Action) (z : PProd State Reading) (e : Eq x y)
      (f : Eq (step x a) (Option.some z)) => (congrArg (fun s => step s a) e).symm.trans f
  fun a listed l r hl hr reading =>
    same.elim
      (fun aligned =>
        let result := row a listed l r (move p.fst q.fst a l aligned.left hl)
          (move p.snd q.snd a r aligned.right hr) reading
        And.intro ((congrArg (fun s => cost s a) aligned.left).trans
          (result.left.trans (congrArg (fun s => cost s a) aligned.right).symm)) result.right)
      (fun reversed =>
        let result := row a listed r l (move p.snd q.fst a r reversed.right hr)
          (move p.fst q.snd a l reversed.left hl) reading.symm
        And.intro ((congrArg (fun s => cost s a) reversed.left).trans
          (result.left.symm.trans (congrArg (fun s => cost s a) reversed.right).symm))
          (transportRankedPair depth ⟨l.fst, r.fst⟩ ⟨r.fst, l.fst⟩ history
            (Or.inr (And.intro rfl rfl)) result.right))

private def rankedHistoryClassifies
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (queue : PendingSearch State Action Reading)
    (history : List (SearchNode State Action Reading)) : Prop :=
  ∀ node, nodeIn node history →
    Or (rankedRow step cost actions node.states (nodeDepth node).succ history) (nodeIn node (queuedNodes queue))

private theorem headDepthExcludesShorter
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ a b, Iff (Eq (sameReading a b) Bool.true) (Eq a b))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (complete : ∀ a, containsMatching (Eq a) actions)
    (allowed : State → Prop) (depth : Nat) (queue : PendingSearch State Action Reading)
    (history : List (SearchNode State Action Reading))
    (classifies : rankedHistoryClassifies step cost actions queue history)
    (noEarlierPending : ∀ node, nodeIn node (queuedNodes queue) → Nat.le depth (nodeDepth node))
    (initial : ∀ p q, allowed p → allowed q → rankedPairCovered Nat.zero ⟨p, q⟩ history) :
    Not (allowedReplayAmbiguityWithin step cost sameReading allowed depth) :=
  let covered := fun (d : Nat) (p q : State) => rankedPairCovered d ⟨p, q⟩ history
  noReplayAmbiguityWithin_of_depthCoverage step cost sameReading readingSound allowed depth covered initial
    (fun k p q a l r early reached hl hr reads =>
      reached.elim
        (fun diagonal =>
          have shared := diagonalRowSettled step cost actions ⟨p, q⟩ (historyKeys history) diagonal
            a (complete a) l r hl hr reads
          have sameNext := hl.symm.trans ((congrArg (fun s => step s a) diagonal).trans hr)
          And.intro shared.left (Or.inl (congrArg (fun (z : Option (PProd State Reading)) => (z.getD r).fst) sameNext)))
        (fun hasNode =>
          let proof := fun (node : SearchNode State Action Reading) =>
            And (sameUnorderedPair ⟨p, q⟩ node.states) (Nat.le (nodeDepth node) k)
          (containsMatchingWitness proof history hasNode).elim (fun row h =>
            (classifies row h.left).elim
              (fun settled =>
                have processed := transportRankedRow step cost actions history ⟨p, q⟩ row.states
                  (nodeDepth row).succ h.right.left settled a (complete a) l r hl hr reads
                And.intro processed.left (rankedPairCoveredMonotone (nodeDepth row).succ k.succ ⟨l.fst, r.fst⟩
                  history (Nat.succ_le_succ h.right.right) processed.right))
              (fun pending =>
                False.elim (Omega.Arithmetic.lt_irrefl k
                  (Omega.Arithmetic.lt_of_lt_of_le early (Nat.le_trans (noEarlierPending row pending) h.right.right)))))))

private theorem completedRowClassifiesRankedHistory
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int) (actions : List Action)
    (before after : PendingSearch State Action Reading)
    (picked : PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
    (got : Eq (popSearchNode before) (Option.some picked))
    (known updated : List (SearchNode State Action Reading))
    (old : rankedHistoryClassifies step cost actions before known)
    (next : rankedHistoryExtension picked.snd known (nodeDepth picked.fst).succ after updated)
    (scanned : settledRow step cost actions picked.fst.states after.visited) :
    rankedHistoryClassifies step cost actions after updated :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Pop := Option (PProd Node Queue)
  let historicalLists := fun (value : Pop) => Option.casesOn (motive := fun _ => Prop) value
    (Eq (queuedNodes before) List.nil)
    (fun pair => Eq (queuedNodes before) (List.cons pair.fst (queuedNodes pair.snd)))
  have asList := Eq.subst (motive := historicalLists) got (popSplitsQueue before)
  have rowAtDepth := settledRowRanksSuccessors step cost actions picked.fst.states updated (nodeDepth picked.fst).succ
    next.right.left (Eq.subst (motive := settledRow step cost actions picked.fst.states) next.left.symm scanned)
  let rowCertified := fun (node : Node) => rankedRow step cost actions node.states (nodeDepth node).succ updated
  fun node member =>
    (next.right.right.right.right node member).elim
      (fun previous => (old node previous).elim
        (fun processed => Or.inl (fun a listed l r hl hr read =>
          have oldNext := processed a listed l r hl hr read
          And.intro oldNext.left (retainedNodesPreserveRanks known updated next.right.right.left (nodeDepth node).succ
            ⟨l.fst, r.fst⟩ oldNext.right)))
        (fun waiting =>
          let location := Eq.subst (motive := nodeIn node) asList waiting
          location.elim
            (fun taken => Or.inl (Eq.subst (motive := rowCertified) taken.symm rowAtDepth))
            (fun still => Or.inr (next.right.right.right.left node still))))
      Or.inr

private theorem headDepthBoundsPending
    (before : PendingSearch State Action Reading)
    (picked : PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
    (got : Eq (popSearchNode before) (Option.some picked))
    (lower upper : Nat) (ordered : orderedDepths lower upper (queuedNodes before)) :
    ∀ node, nodeIn node (queuedNodes before) → Nat.le (nodeDepth picked.fst) (nodeDepth node) :=
  let Node := SearchNode State Action Reading
  let Pop := Option (PProd Node (PendingSearch State Action Reading))
  let historicalLists := fun (value : Pop) => Option.casesOn (motive := fun _ => Prop) value
    (Eq (queuedNodes before) List.nil) (fun pair => Eq (queuedNodes before) (List.cons pair.fst (queuedNodes pair.snd)))
  have asList := Eq.subst (motive := historicalLists) got (popSplitsQueue before)
  have fromHead : orderedDepths (nodeDepth picked.fst) upper (queuedNodes picked.snd) :=
    (Eq.subst (motive := orderedDepths lower upper) asList ordered).right
  fun node member =>
    let index := Eq.subst (motive := nodeIn node) asList member
    index.elim
      (fun first => Eq.subst (motive := fun (n : Node) => Nat.le (nodeDepth picked.fst) (nodeDepth n))
        first.symm (Nat.le_refl (nodeDepth picked.fst)))
      (fun remaining => orderedDepthsBoundsMember (nodeDepth picked.fst) upper (queuedNodes picked.snd)
        fromHead node remaining)

private def archiveSearchAgreement (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool) (allowed : State → Prop) : Prop :=
  ∀ archive x y left right, allowed x → allowed y →
      Eq (replayArchiveClock step cost sameReading archive x) (Option.some left) →
      Eq (replayArchiveClock step cost sameReading archive y) (Option.some right) → Eq left right

private theorem rankedCoverageIncludesKey (depth : Nat) (p : PProd State State)
    (history : List (SearchNode State Action Reading)) (proved : rankedPairCovered depth p history) :
    coversPair p (historyKeys history) :=
  let certificate := fun (node : SearchNode State Action Reading) =>
    And (sameUnorderedPair p node.states) (Nat.le (nodeDepth node) depth)
  have maps : ∀ nodes : List (SearchNode State Action Reading),
      containsMatching certificate nodes → containsMatching (sameUnorderedPair p) (historyKeys nodes) :=
    List.rec (motive := fun nodes => containsMatching certificate nodes →
        containsMatching (sameUnorderedPair p) (historyKeys nodes))
      (fun impossible => impossible)
      (fun _ _ ih found => found.elim (fun atHead => Or.inl atHead.left) (fun inTail => Or.inr (ih inTail)))
  proved.elim Or.inl (fun found => Or.inr (maps history found))

private theorem rankedHistorySettledWhenDrained
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (complete : ∀ a, containsMatching (Eq a) actions)
    (allowed : State → Prop) (limit : Nat) (queue : PendingSearch State Action Reading)
    (history : List (SearchNode State Action Reading))
    (classifies : rankedHistoryClassifies step cost actions queue history)
    (within : allSearchNodes (fun node => Nat.le (nodeDepth node) limit) history)
    (initial : ∀ x y, allowed x → allowed y → rankedPairCovered Nat.zero ⟨x, y⟩ history)
    (drained : Eq (popSearchNode queue) Option.none) : archiveSearchAgreement step cost sameReading allowed :=
  let keys := historyKeys history
  let related := fun (x y : State) => coversPair ⟨x, y⟩ keys
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  let pendingAsList := fun (result : Popped) => Option.casesOn (motive := fun _ => Prop) result
    (Eq (queuedNodes queue) List.nil)
    (fun picked => Eq (queuedNodes queue) (List.cons picked.fst (queuedNodes picked.snd)))
  have blank := Eq.subst (motive := pendingAsList) drained (popSplitsQueue queue)
  have closed (x y : State) (a : Action) (left right : PProd State Reading) : related x y →
      Eq (step x a) (Option.some left) → Eq (step y a) (Option.some right) →
        Eq left.snd right.snd → And (Eq (cost x a) (cost y a)) (related left.fst right.fst) :=
    fun present hl hr read =>
      let p : PProd State State := ⟨x, y⟩
      (rankedPairCoveredAtBound limit p history within present).elim
        (fun diagonal => diagonalRowSettled step cost actions p keys diagonal a (complete a) left right hl hr read)
        (fun represented =>
          let witness := fun (node : SearchNode State Action Reading) =>
            And (sameUnorderedPair p node.states) (Nat.le (nodeDepth node) limit)
          (containsMatchingWitness witness history represented).elim (fun node found =>
            (classifies node found.left).elim
              (fun row =>
                have pass := transportRankedRow step cost actions history p node.states (nodeDepth node).succ
                  found.right.left row a (complete a) left right hl hr read
                And.intro pass.left (rankedCoverageIncludesKey (nodeDepth node).succ ⟨left.fst, right.fst⟩
                  history pass.right))
              (fun waits => False.elim (Eq.subst (motive := nodeIn node) blank waits))))
  fun archive x y l r hx hy lx ry =>
    archiveClocks_agree_of_synchronizedClosure step cost related closed archive x y l r
      (rankedCoverageIncludesKey Nat.zero ⟨x, y⟩ history (initial x y hx hy))
      ((replayArchiveClock_correct_iff step cost sameReading readingSound archive x l).mp lx)
      ((replayArchiveClock_correct_iff step cost sameReading readingSound archive y r).mp ry)

private def rankedSearchResult (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (sameReading : Reading → Reading → Bool) (allowed : State → Prop)
    (result : ArchiveSearchResult Action Reading) : Prop :=
  ArchiveSearchResult.rec (motive := fun _ => Prop) (archiveSearchAgreement step cost sameReading allowed)
    (fun hit => Not (allowedReplayAmbiguityWithin step cost sameReading allowed hit.archive.length.pred)) True result

private theorem rankedHistoryWiden
    (history : List (SearchNode State Action Reading)) (lower upper : Nat) (grow : Nat.le lower upper)
    (depths : allSearchNodes (fun node => Nat.le (nodeDepth node) lower) history) :
    allSearchNodes (fun node => Nat.le (nodeDepth node) upper) history :=
  List.rec (motive := fun entries => allSearchNodes (fun node => Nat.le (nodeDepth node) lower) entries →
      allSearchNodes (fun node => Nat.le (nodeDepth node) upper) entries)
    (fun no => no) (fun _ _ ih h => And.intro (Nat.le_trans h.left grow) (ih h.right)) history depths

private def rankedSearchInvariant (step : State → Action → Option (PProd State Reading))
    (cost : State → Action → Int) (actions : List Action) (allowed : State → Prop)
    (lower upper : Nat) (queue : PendingSearch State Action Reading) (history : List (SearchNode State Action Reading)) :
    Prop :=
  And (Nat.le upper lower.succ)
    (And (orderedDepths lower upper (queuedNodes queue))
      (And (rankedHistoryClassifies step cost actions queue history)
        (And (Eq (historyKeys history) queue.visited)
          (And (allSearchNodes (fun node => Nat.le (nodeDepth node) upper) history)
            (∀ p q, allowed p → allowed q → rankedPairCovered Nat.zero ⟨p, q⟩ history)))))

private theorem runWithRankedHistory
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (complete : ∀ a, containsMatching (Eq a) actions) (allowed : State → Prop)
    (fuel lower upper : Nat) (queue : PendingSearch State Action Reading)
    (history : List (SearchNode State Action Reading))
    (invariant : rankedSearchInvariant step cost actions allowed lower upper queue history) :
    rankedSearchResult step cost sameReading allowed (runArchiveSearch sameState sameReading sameCost step cost actions fuel queue) :=
  let Node := SearchNode State Action Reading
  let Queue := PendingSearch State Action Reading
  let Result := ArchiveSearchResult Action Reading
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let Popped := Option (PProd Node Queue)
  let valid := rankedSearchResult step cost sameReading allowed
  let ready := rankedSearchInvariant step cost actions allowed
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  have agreement (lower upper : Nat) (queue : Queue) (history : List Node) (state : ready lower upper queue history)
      (done : Eq (popSearchNode queue) Option.none) : archiveSearchAgreement step cost sameReading allowed :=
    rankedHistorySettledWhenDrained sameReading readingSound step cost actions complete allowed upper queue history
      state.right.right.left state.right.right.right.right.left state.right.right.right.right.right done
  Nat.rec (motive := fun n => ∀ (lower upper : Nat) (queue : Queue) (history : List Node),
      ready lower upper queue history → valid (run n queue))
    (fun lower upper queue history state =>
      (Option.casesOn (motive := fun picked : Popped => Eq (popSearchNode queue) picked → valid
        (Option.casesOn (motive := fun _ => Result) picked ArchiveSearchResult.exhausted
          (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode queue) (agreement lower upper queue history state) (fun _ _ => True.intro)) rfl)
    (fun n ih bottom top waiting prior known =>
      (Option.casesOn (motive := fun picked : Popped => Eq (popSearchNode waiting) picked →
          valid (scanNext scan (run n) picked)) (popSearchNode waiting)
        (agreement bottom top waiting prior known) (fun picked got =>
          let head := picked.fst
          let pending := picked.snd
          let depth := nodeDepth head
          let neverShorter := headDepthExcludesShorter sameReading readingSound step cost actions complete allowed
            depth waiting prior known.right.right.left
            (headDepthBoundsPending waiting picked got bottom top known.right.left)
            known.right.right.right.right.right
          let GoodPop := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop) picked True
            (fun pair => And (Nat.le bottom (nodeDepth pair.fst))
              (orderedDepths (nodeDepth pair.fst) top (queuedNodes pair.snd)))
          have poppedOrder := Eq.subst (motive := GoodPop) got (popOrderedDepths waiting bottom top known.right.left)
          have nextUpper : Nat.le top depth.succ := Nat.le_trans known.left (Nat.succ_le_succ poppedOrder.left)
          have room := widenDepthBound depth top depth.succ (queuedNodes pending) nextUpper poppedOrder.right
          let Visited := fun (picked : Popped) => Option.casesOn (motive := fun _ => Prop) picked True
            (fun pair => Eq pair.snd.visited waiting.visited)
          have sameVisited := Eq.subst (motive := Visited) got (popPreservesVisited waiting)
          have pendingHistory : rankedHistoryExtension pending prior depth.succ pending prior :=
            And.intro (known.right.right.right.left.trans sameVisited.symm)
              (And.intro (rankedHistoryWiden prior top depth.succ nextUpper known.right.right.right.right.left)
                (And.intro (fun _ h => h) (And.intro (fun _ h => h) (fun _ h => Or.inl h))))
          let ranked := historyTracksRow pending prior depth.succ
          let depthPass := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop) out
            (fun h => Eq h.archive.length depth.succ) (fun q => orderedDepths depth depth.succ (queuedNodes q))
          let verifiesRow := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop) out (fun _ => True)
            (fun q => And (preservesCoverage pending.visited q.visited)
              (allSearchNodes (fun a => scannedActionCovered (step head.states.fst a) (step head.states.snd a)
                (cost head.states.fst a) (cost head.states.snd a) q.visited) actions))
          let result := fun (out : Scan) => Sum.casesOn (motive := fun _ => Result) out ArchiveSearchResult.mismatch (run n)
          (Sum.casesOn (motive := fun out => depthPass out → ranked out → verifiesRow out → valid (result out))
            (scan head pending)
            (fun _hit hitDepth _ _ => Eq.subst
              (motive := fun d => Not (allowedReplayAmbiguityWithin step cost sameReading allowed d))
              ((congrArg Nat.pred hitDepth).trans (Nat.pred_succ depth)).symm neverShorter)
            (fun next ordered reps scanned => reps.elim (fun updated extendsHistory =>
              have checked := scannedActionsSettleRow step cost actions head.states next.visited scanned.right
              have classified := completedRowClassifiesRankedHistory step cost actions waiting next picked got prior updated
                known.right.right.left extendsHistory checked
              have initial := fun p q hp hq =>
                retainedNodesPreserveRanks prior updated extendsHistory.right.right.left Nat.zero ⟨p, q⟩
                  (known.right.right.right.right.right p q hp hq)
              ih depth depth.succ next updated
                (And.intro (Nat.le_refl depth.succ) (And.intro ordered (And.intro classified
                  (And.intro extendsHistory.left (And.intro extendsHistory.right.left initial))))))))
            (scanPreservesDepths sameState sameReading sameCost step cost actions head pending room)
            (scanFollowsRankedHistory sameState sameReading sameCost step cost pending prior
              head actions pending prior pendingHistory)
            (scanRowCoverage sameState stateSound sameReading readingSound sameCost costSound
              step cost head actions pending))) rfl)
    fuel lower upper queue history invariant

private theorem verifyRankedArchiveSearch
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (complete : ∀ a, Exists (fun j => Eq (archiveStartAt actions j) (Option.some a))) :
    rankedSearchResult step cost sameReading
      (fun x => Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
      (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel) :=
  let allowed := fun (x : State) => Exists (fun j => Eq (archiveStartAt starts j) (Option.some x))
  let first : PendingSearch State Action Reading := seedSearch sameState starts
  let enumerated := fun a => (complete a).elim (fun j haveA => lookupYieldsMember actions j a haveA)
  (seedBuildsRankedHistory (Action := Action) (Reading := Reading) sameState starts).elim
    (fun history seeded =>
      have classified : rankedHistoryClassifies step cost actions first history := fun node part =>
        Or.inr ((seeded.right.right.right.right node part).elim False.elim (fun pending => pending))
      have firstCoverage : ∀ p q, allowed p → allowed q → rankedPairCovered Nat.zero ⟨p, q⟩ history :=
        fun p q fromP fromQ => fromP.elim (fun pi atP => fromQ.elim (fun qj atQ =>
          have indexed := seedSearchCoversIndexedPair (Action := Action) (Reading := Reading)
            sameState stateSound starts pi qj p q atP atQ
          rankedPairCoveredAtBound Nat.zero ⟨p, q⟩ history seeded.right.left
            (Eq.subst (motive := coversPair ⟨p, q⟩) seeded.left.symm indexed)))
      have begins : rankedSearchInvariant step cost actions allowed Nat.zero Nat.zero first history :=
        And.intro (Nat.le.step (Nat.le_refl Nat.zero)) (And.intro (seedSearchDepths sameState starts)
          (And.intro classified (And.intro seeded.left (And.intro seeded.right.left firstCoverage))))
      runWithRankedHistory sameState stateSound sameReading readingSound sameCost costSound step cost actions
        enumerated allowed fuel Nat.zero Nat.zero first history begins)

/-- With a complete action enumeration, a returned mismatch is shortest among
    archives that replay with unequal costs from two listed starts. -/
theorem searchArchiveClock_shortest
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (complete : ∀ a, Exists (fun j => Eq (archiveStartAt actions j) (Option.some a)))
    (hit : ArchiveMismatch Action Reading)
    (found : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch hit)) :
    Not (allowedReplayAmbiguityWithin step cost sameReading
      (fun x => Exists (fun j => Eq (archiveStartAt starts j) (Option.some x))) hit.archive.length.pred) :=
  let allowed := fun (x : State) => Exists (fun j => Eq (archiveStartAt starts j) (Option.some x))
  Eq.subst (motive := rankedSearchResult step cost sameReading allowed) found
    (verifyRankedArchiveSearch sameState stateSound sameReading readingSound sameCost costSound step cost actions
      starts fuel complete)

/-- If the queue drains and the action list enumerates all actions, successful
    replays from any two indexed starts have the same total cost. -/
theorem searchArchiveClock_exhausted_replay_agreement
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool)
    (readingSound : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (sameCost : Int → Int → Bool)
    (costSound : ∀ x y, Iff (Eq (sameCost x y) Bool.true) (Eq x y))
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (fuel : Nat)
    (actionsComplete : ∀ a, Exists (fun j => Eq (archiveStartAt actions j) (Option.some a)))
    (exhausted : Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.exhausted)
    (archive : List (PProd Action Reading)) (i j : Nat) (x y : State) (left right : Int)
    (atI : Eq (archiveStartAt starts i) (Option.some x))
    (atJ : Eq (archiveStartAt starts j) (Option.some y))
    (replayI : Eq (replayArchiveClock step cost sameReading archive x) (Option.some left))
    (replayJ : Eq (replayArchiveClock step cost sameReading archive y) (Option.some right)) : Eq left right :=
  let allowed := fun (x : State) => Exists (fun j => Eq (archiveStartAt starts j) (Option.some x))
  have agree : archiveSearchAgreement step cost sameReading allowed :=
    Eq.subst (motive := rankedSearchResult step cost sameReading allowed) exhausted
      (verifyRankedArchiveSearch sameState stateSound sameReading readingSound sameCost costSound step cost actions
        starts fuel actionsComplete)
  agree archive x y left right (Exists.intro i atI) (Exists.intro j atJ) replayI replayJ

private def visitPairsDistinct (entries : List (PProd State State)) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun pair rest valid => And (Not (Eq pair.fst pair.snd))
      (And (Not (containsMatching (sameUnorderedPair pair) rest)) valid)) entries

private def queueAccountsForVisits (processed : Nat)
    (queue : PendingSearch State Action Reading) : Prop :=
  And (visitPairsDistinct queue.visited)
    (Eq queue.visited.length (processed.add (queuedNodes queue).length))

private theorem lengthAppendSingleton {A : Type u} (xs : List A) (entry : A) :
    Eq (xs.append (List.cons entry List.nil)).length xs.length.succ :=
  List.rec (motive := fun items => Eq (items.append (List.cons entry List.nil)).length items.length.succ)
    rfl (fun _ _ ih => congrArg Nat.succ ih) xs

private theorem enqueueAccountsForVisits (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (processed : Nat) (node : SearchNode State Action Reading)
    (queue : PendingSearch State Action Reading) (valid : queueAccountsForVisits processed queue) :
    queueAccountsForVisits processed (enqueueSearchNode sameState node queue) :=
  let Queue := PendingSearch State Action Reading
  let added : Queue := ⟨queue.front, List.cons node queue.back, List.cons node.states queue.visited⟩
  let decision := skipsSearchNode sameState node queue
  let exact := skipsSearchNodeCorrect sameState stateSound node queue
  checkBool (P := fun flag => queueAccountsForVisits processed
      (Bool.rec (motive := fun _ => Queue) added queue flag)) decision
    (fun offered =>
      have new : Not (coversPair node.states queue.visited) :=
        fun h => falseDoesNotEqualTrue (offered.symm.trans (exact.mpr h))
      have fresh := And.intro (fun diag => new (Or.inl diag)) (And.intro (fun old => new (Or.inr old)) valid.left)
      have queueAppended : Eq (queuedNodes added) ((queuedNodes queue).append (List.cons node List.nil)) :=
        (congrArg (List.append queue.front) (reverseOnto_append queue.back List.nil (List.cons node List.nil))).trans
          (appendAssociative queue.front (reverseOnto queue.back List.nil) (List.cons node List.nil)).symm
      have increment := (congrArg List.length queueAppended).trans (lengthAppendSingleton (queuedNodes queue) node)
      And.intro fresh ((congrArg Nat.succ valid.right).trans
        ((Nat.add_succ processed (queuedNodes queue).length).symm.trans
          (congrArg (Nat.add processed) increment.symm))))
    (fun _ => valid)

private theorem popAccountsForVisits (processed : Nat) (queue : PendingSearch State Action Reading)
    (valid : queueAccountsForVisits processed queue)
    (pair : PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
    (popped : Eq (popSearchNode queue) (Option.some pair)) :
    queueAccountsForVisits processed.succ pair.snd :=
  let Popped := Option (PProd (SearchNode State Action Reading) (PendingSearch State Action Reading))
  let Visited := fun (result : Popped) => Option.casesOn (motive := fun _ => Prop) result True
    (fun found => Eq found.snd.visited queue.visited)
  let Pending := fun (result : Popped) => Option.casesOn (motive := fun _ => Prop) result
    (Eq (queuedNodes queue) List.nil) (fun found => Eq (queuedNodes queue) (List.cons found.fst (queuedNodes found.snd)))
  have visits : Eq pair.snd.visited queue.visited :=
    Eq.subst (motive := Visited) popped (popPreservesVisited queue)
  have rows : Eq (queuedNodes queue) (List.cons pair.fst (queuedNodes pair.snd)) :=
    Eq.subst (motive := Pending) popped (popSplitsQueue queue)
  let remaining := (queuedNodes pair.snd).length
  And.intro (Eq.subst (motive := visitPairsDistinct) visits.symm valid.left)
    ((congrArg List.length visits).trans (valid.right.trans
      ((congrArg (fun nodes => processed.add (List.length nodes)) rows).trans
        ((Nat.add_succ processed remaining).trans (Nat.succ_add processed remaining).symm))))

private theorem seedsAccountForVisits (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y)) (starts : List State) :
    queueAccountsForVisits Nat.zero (seedSearch (Action := Action) (Reading := Reading) sameState starts) :=
  let Queue := PendingSearch State Action Reading
  let Node := SearchNode State Action Reading
  let valid := queueAccountsForVisits (State := State) (Action := Action) (Reading := Reading) Nat.zero
  let push := enqueueSearchNode (Action := Action) (Reading := Reading) sameState
  have after (left : State) (index : Nat) (tail : List State) :
      ∀ j (queue : Queue), valid queue → valid (seedSearchAfter sameState left index tail j queue) :=
    List.rec (motive := fun entries => ∀ j (queue : Queue), valid queue →
      valid (seedSearchAfter sameState left index entries j queue))
      (fun _ _ h => h)
      (fun right _ ih j queue h =>
        let node : Node := ⟨⟨left, right⟩, index, j, List.nil⟩
        ih j.succ (push node queue) (enqueueAccountsForVisits sameState stateSound Nat.zero node queue h))
      tail
  List.rec (motive := fun entries => ∀ index (queue : Queue), valid queue →
    valid (seedSearchFrom sameState entries index queue))
    (fun _ _ h => h)
    (fun left tail ih index queue h =>
      ih index.succ (seedSearchAfter sameState left index tail index.succ queue)
        (after left index tail index.succ queue h))
    starts Nat.zero ⟨List.nil, List.nil, List.nil⟩ (And.intro True.intro (Nat.add_zero Nat.zero).symm)

private theorem runDecidesAtCapacity
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (capacity : Nat)
    (bounded : ∀ entries : List (PProd State State), visitPairsDistinct entries → Nat.le entries.length capacity)
    (fuel processed : Nat) (initial : PendingSearch State Action Reading)
    (room : Nat.le capacity (processed.add fuel)) (accounted : queueAccountsForVisits processed initial) :
    ArchiveSearchResult.rec (motive := fun _ => Prop) True (fun _ => True) False
      (runArchiveSearch sameState sameReading sameCost step cost actions fuel initial) :=
  let Queue := PendingSearch State Action Reading
  let Result := ArchiveSearchResult Action Reading
  let Popped := Option (PProd (SearchNode State Action Reading) Queue)
  let Scan := Sum (ArchiveMismatch Action Reading) Queue
  let run := runArchiveSearch sameState sameReading sameCost step cost actions
  let scan := scanNodeActions sameState sameReading sameCost step cost actions
  let valid := fun (out : Result) => ArchiveSearchResult.rec (motive := fun _ => Prop)
    True (fun _ => True) False out
  Nat.rec (motive := fun n => ∀ (count : Nat) (queue : Queue), Nat.le capacity (count.add n) →
      queueAccountsForVisits count queue → valid (run n queue))
    (fun count queue budget accounted =>
      (Option.casesOn (motive := fun picked : Popped => Eq (popSearchNode queue) picked → valid
          (Option.casesOn (motive := fun _ => Result) picked ArchiveSearchResult.exhausted
            (fun _ => ArchiveSearchResult.fuelExhausted)))
        (popSearchNode queue) (fun _ => True.intro) (fun picked got =>
          let remaining := (queuedNodes picked.snd).length
          have newCount := popAccountsForVisits count queue accounted picked got
          have fit : Nat.le (count.succ.add remaining) count :=
            Eq.subst (motive := fun n => Nat.le n count) newCount.right
              (Nat.le_trans (bounded picked.snd.visited newCount.left)
                (Eq.subst (motive := Nat.le capacity) (Nat.add_zero count) budget))
          Omega.Arithmetic.lt_irrefl count (Nat.le_trans (Nat.le_add_right count.succ remaining) fit))) rfl)
    (fun n ih count queue budget accounted =>
      checkOption (P := fun picked => valid (scanNext scan (run n) picked)) (popSearchNode queue)
        True.intro (fun picked got =>
          have newCount := popAccountsForVisits count queue accounted picked got
          have fit : Nat.le capacity (count.succ.add n) :=
            Eq.subst (motive := Nat.le capacity)
              ((Nat.add_succ count n).trans (Nat.succ_add count n).symm) budget
          let verified := fun (out : Scan) => Sum.casesOn (motive := fun _ => Prop)
            out (fun _ => True) (queueAccountsForVisits count.succ)
          let finish := fun (out : Scan) => Sum.casesOn (motive := fun _ => Result)
            out ArchiveSearchResult.mismatch (run n)
          (Sum.casesOn (motive := fun out => verified out → valid (finish out))
            (scan picked.fst picked.snd) (fun _ _ => True.intro)
            (fun next proof => ih count.succ next fit proof))
            (scanPreservesInvariant sameState sameReading sameCost step cost picked.fst actions
              (queueAccountsForVisits count.succ) (fun _ => True) (fun _ _ _ => True.intro)
              (fun a l r q h => enqueueAccountsForVisits sameState stateSound count.succ
                (extendSearchNode picked.fst a l r) q h) picked.snd newCount)))
    fuel processed initial room accounted

private theorem searchArchiveClock_decidesAtCapacity
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts : List State) (capacity fuel : Nat)
    (bounded : ∀ entries : List (PProd State State), visitPairsDistinct entries → Nat.le entries.length capacity)
    (enough : Nat.le capacity fuel) :
    Not (Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.fuelExhausted) :=
  let initial : PendingSearch State Action Reading := seedSearch sameState starts
  have decider := runDecidesAtCapacity sameState stateSound sameReading sameCost step cost actions capacity
    bounded fuel Nat.zero initial (Eq.subst (motive := Nat.le capacity) (Nat.zero_add fuel).symm enough)
    (seedsAccountForVisits sameState stateSound starts)
  fun undecided => Eq.subst (motive := fun (outcome : ArchiveSearchResult Action Reading) =>
    ArchiveSearchResult.rec (motive := fun _ => Prop) True (fun _ => True) False outcome) undecided decider

private theorem lengthInsertBetween {A : Type u} (before suffix : List A) (entry : A) :
    Eq (before.append (List.cons entry suffix)).length (before.append suffix).length.succ :=
  List.rec (motive := fun items => Eq (items.append (List.cons entry suffix)).length (items.append suffix).length.succ)
    rfl (fun _ _ ih => congrArg Nat.succ ih) before

private theorem splitAtMatching {A : Type u} (P : A → Prop) (entries : List A)
    (found : containsMatching P entries) :
    Exists (fun before : List A => Exists (fun entry : A => Exists (fun suffix : List A =>
      And (Eq entries (before.append (List.cons entry suffix))) (P entry)))) :=
  List.rec (motive := fun xs => containsMatching P xs →
    Exists (fun before : List A => Exists (fun entry : A => Exists (fun suffix : List A =>
      And (Eq xs (before.append (List.cons entry suffix))) (P entry)))))
    (fun impossible => False.elim impossible)
    (fun head tail ih evidence => evidence.elim
      (fun atHead => Exists.intro List.nil (Exists.intro head (Exists.intro tail (And.intro rfl atHead))))
      (fun inTail => (ih inTail).elim (fun front result => result.elim (fun entry hasTail =>
        hasTail.elim (fun rest details => Exists.intro (List.cons head front)
          (Exists.intro entry (Exists.intro rest (And.intro (congrArg (List.cons head) details.left) details.right))))))))
    entries found

private theorem samePairSymmetric (p q : PProd State State) (related : sameUnorderedPair p q) :
    sameUnorderedPair q p :=
  related.elim (fun direct => Or.inl (And.intro direct.left.symm direct.right.symm))
    (fun reversed => Or.inr (And.intro reversed.right.symm reversed.left.symm))

private theorem enumeratesAllDistinctPairsLength (entries enumeration : List (PProd State State))
    (distinct : visitPairsDistinct entries)
    (covered : ∀ p, containsMatching (Eq p) entries → containsMatching (sameUnorderedPair p) enumeration) :
    Nat.le entries.length enumeration.length :=
  let Pair := PProd State State
  let Covered := fun (entries enumeration : List Pair) =>
    ∀ p, containsMatching (Eq p) entries → containsMatching (sameUnorderedPair p) enumeration
  List.rec (motive := fun xs => ∀ enumeration : List Pair, visitPairsDistinct xs → Covered xs enumeration →
      Nat.le xs.length enumeration.length)
    (fun keys _ _ => Nat.zero_le keys.length)
    (fun head tail ih keys valid mapped =>
      (splitAtMatching (sameUnorderedPair head) keys (mapped head (Or.inl rfl))).elim
        (fun before h => h.elim (fun entry r => r.elim (fun suffix chosen =>
          let trimmed := before.append suffix
          have headGone (p : Pair) (present : containsMatching (Eq p) tail) :
              containsMatching (sameUnorderedPair p) trimmed :=
            let accepts := sameUnorderedPair p
            have inFull := Eq.subst (motive := containsMatching accepts) chosen.left
              (mapped p (Or.inr present))
            have sides := (containsMatchingAppend accepts before (List.cons entry suffix)).mp inFull
            have survives := sides.elim Or.inl (fun atOrAfter => atOrAfter.elim
              (fun atEntry =>
                have same := matchingPairTrans (a := head) (b := entry) (c := p)
                  chosen.right (samePairSymmetric p entry atEntry)
                have repeated := containsMatchingImplies tail
                  (fun _ equals => Eq.subst (motive := sameUnorderedPair head) equals same) present
                False.elim (valid.right.left repeated))
              (fun after => Or.inr after))
            (containsMatchingAppend accepts before suffix).mpr survives
          have removeOne := (congrArg List.length chosen.left).trans (lengthInsertBetween before suffix entry)
          Eq.subst (motive := fun size => Nat.le tail.length.succ size) removeOne.symm
            (Nat.succ_le_succ (ih trimmed valid.right.right headGone))))))
    entries enumeration distinct covered

private theorem distinctEntryHasDifferentStates (p : PProd State State) (entries : List (PProd State State))
    (valid : visitPairsDistinct entries) (present : containsMatching (Eq p) entries) : Not (Eq p.fst p.snd) :=
  List.rec (motive := fun xs => visitPairsDistinct xs → containsMatching (Eq p) xs → Not (Eq p.fst p.snd))
    (fun _ no => False.elim no)
    (fun _ _ ih list found => found.elim
      (fun atHead => Eq.subst (motive := fun (pair : PProd State State) => Not (Eq pair.fst pair.snd))
        atHead.symm list.left)
      (fun rest => ih list.right.right rest))
    entries valid present

private def pairsWith (left : State) (rest : List State) : List (PProd State State) :=
  List.rec List.nil (fun right _ more => List.cons ⟨left, right⟩ more) rest

private def enumerateUnorderedPairs (states : List State) : List (PProd State State) :=
  List.rec List.nil (fun first rest tailPairs => (pairsWith first rest).append tailPairs) states

private theorem pairsWithCovers (source x y : State) (rest : List State)
    (compared : Or (And (Eq x source) (containsMatching (Eq y) rest))
      (And (Eq y source) (containsMatching (Eq x) rest))) :
    containsMatching (sameUnorderedPair ⟨x, y⟩) (pairsWith source rest) :=
  let covered := fun (state : State) (others : List State) => containsMatching (Eq state) others
  let check := fun (tail : List State) => Or (And (Eq x source) (covered y tail))
    (And (Eq y source) (covered x tail))
  List.rec (motive := fun tail => check tail → containsMatching (sameUnorderedPair ⟨x, y⟩) (pairsWith source tail))
    (fun missing => missing.elim (fun absent => False.elim absent.right) (fun absent => False.elim absent.right))
    (fun _ _ ih here => here.elim
      (fun forwards => forwards.right.elim
        (fun first => Or.inl (Or.inl (And.intro forwards.left first)))
        (fun later => Or.inr (ih (Or.inl (And.intro forwards.left later)))))
      (fun backwards => backwards.right.elim
        (fun first => Or.inl (Or.inr (And.intro first backwards.left)))
        (fun later => Or.inr (ih (Or.inr (And.intro backwards.left later))))))
    rest compared

private theorem enumerateUnorderedPairsCovers (states : List State) (x y : State)
    (hx : containsMatching (Eq x) states) (hy : containsMatching (Eq y) states) (offDiag : Not (Eq x y)) :
    containsMatching (sameUnorderedPair ⟨x, y⟩) (enumerateUnorderedPairs states) :=
  let accepts := sameUnorderedPair ⟨x, y⟩
  List.rec (motive := fun states => containsMatching (Eq x) states → containsMatching (Eq y) states →
      containsMatching accepts (enumerateUnorderedPairs states))
    (fun missing _ => False.elim missing)
    (fun head rest ih hasX hasY =>
      let cell := containsMatchingAppend accepts (pairsWith head rest) (enumerateUnorderedPairs rest)
      cell.mpr (hasX.elim
        (fun hereX => hasY.elim
          (fun hereY => False.elim (offDiag (hereX.trans hereY.symm)))
          (fun restY => Or.inl (pairsWithCovers head x y rest (Or.inl (And.intro hereX restY)))))
        (fun restX => hasY.elim
          (fun hereY => Or.inl (pairsWithCovers head x y rest (Or.inr (And.intro hereY restX))))
          (fun restY => Or.inr (ih restX restY)))))
    states hx hy

/-- The number of unordered pairs of distinct indices from a list of length `n`. -/
@[expose] def archiveStatePairBudget (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun previous budget => previous.add budget) n

theorem archiveStatePairBudget_eq_choose (n : Nat) :
    Eq (archiveStatePairBudget n) (Nat.choose n Nat.zero.succ.succ) :=
  have chooseOne : ∀ k, Eq (Nat.choose k Nat.zero.succ) k :=
    Nat.rec (motive := fun k => Eq (Nat.choose k Nat.zero.succ) k)
      (Nat.choose_zero_succ Nat.zero)
      (fun previous ih => (Nat.choose_succ_succ previous Nat.zero).trans
        ((congrArg (fun size => Nat.add size (Nat.choose previous Nat.zero.succ))
          (Nat.choose_zero_right previous)).trans
          ((congrArg (Nat.add Nat.zero.succ) ih).trans
            ((Nat.succ_add Nat.zero previous).trans (congrArg Nat.succ (Nat.zero_add previous))))))
  Nat.rec (motive := fun k => Eq (archiveStatePairBudget k) (Nat.choose k Nat.zero.succ.succ))
    (Nat.choose_zero_succ Nat.zero.succ).symm
    (fun previous ih => (congrArg (Nat.add previous) ih).trans
      ((congrArg (fun size => Nat.add size (Nat.choose previous Nat.zero.succ.succ))
        (chooseOne previous).symm).trans (Nat.choose_succ_succ previous Nat.zero.succ).symm))
    n

private theorem pairEnumerationLength (states : List State) :
    Eq (enumerateUnorderedPairs states).length (archiveStatePairBudget states.length) :=
  have appendLength {A : Type u} (before after : List A) :
      Eq (before.append after).length (before.length.add after.length) :=
    List.rec (motive := fun left => Eq (left.append after).length (left.length.add after.length))
      (Nat.zero_add after.length).symm
      (fun _ rest ih => (congrArg Nat.succ ih).trans (Nat.succ_add rest.length after.length).symm) before
  have pairedLength (left : State) (states : List State) : Eq (pairsWith left states).length states.length :=
    List.rec (motive := fun items => Eq (pairsWith left items).length items.length)
      rfl (fun _ _ ih => congrArg Nat.succ ih) states
  List.rec (motive := fun states => Eq (enumerateUnorderedPairs states).length (archiveStatePairBudget states.length))
    rfl (fun head rest ih =>
      (appendLength (pairsWith head rest) (enumerateUnorderedPairs rest)).trans
        ((congrArg (fun size => Nat.add size (enumerateUnorderedPairs rest).length) (pairedLength head rest)).trans
          (congrArg (Nat.add rest.length) ih))) states

private def bothPairOrientations (pairs : List (PProd State State)) : List (PProd State State) :=
  List.rec List.nil (fun pair _ rest => List.cons pair (List.cons ⟨pair.snd, pair.fst⟩ rest)) pairs

/-- List both orientations of each unordered pair of distinct indices. -/
def archiveOrderedStatePairs (states : List State) : List (PProd State State) :=
  bothPairOrientations (enumerateUnorderedPairs states)

private theorem bothPairOrientationsLength (pairs : List (PProd State State)) :
    Eq (bothPairOrientations pairs).length (pairs.length.add pairs.length) :=
  List.rec (motive := fun xs => Eq (bothPairOrientations xs).length (xs.length.add xs.length))
    (Nat.zero_add Nat.zero).symm
    (fun _ xs ih => (congrArg (fun n : Nat => n.succ.succ) ih).trans
      (((Nat.succ_add xs.length xs.length.succ).trans
        (congrArg Nat.succ (Nat.add_succ xs.length xs.length))).symm)) pairs

private theorem doubledPairBudget (n : Nat) :
    Eq ((archiveStatePairBudget n).add (archiveStatePairBudget n)) (n.mul n.pred) :=
  have rearrange (x y : Nat) : Eq ((x.add y).add (x.add y)) ((y.add y).add (x.add x)) :=
    (Nat.add_assoc x y (x.add y)).trans
      ((congrArg x.add (((Nat.add_assoc y x y).symm.trans (congrArg (fun z : Nat => z.add y) (Nat.add_comm y x))).trans
        (Nat.add_assoc x y y))).trans
        ((Nat.add_assoc x x (y.add y)).symm.trans (Nat.add_comm (x.add x) (y.add y))))
  have advance (x : Nat) : Eq ((x.mul x.pred).add (x.add x)) (x.succ.mul x) :=
    Nat.rec (motive := fun x => Eq ((x.mul x.pred).add (x.add x)) (x.succ.mul x))
      ((congrArg (fun z : Nat => (Nat.zero.mul z).add (Nat.zero.add Nat.zero)) Nat.pred_zero).trans
        ((congrArg (Nat.add (Nat.zero.mul Nat.zero)) (Nat.zero_add Nat.zero)).trans
          ((Nat.add_zero _).trans ((Nat.mul_zero Nat.zero).trans (Nat.mul_zero Nat.one).symm))))
      (fun previous _ =>
        let x := previous.succ
        (congrArg (fun z : Nat => (x.mul z).add (x.add x)) (Nat.pred_succ previous)).trans
          (((Nat.add_assoc (x.mul previous) x x).symm.trans
            (congrArg (fun z : Nat => z.add x) (Nat.mul_succ x previous).symm)).trans (Nat.succ_mul x x).symm)) x
  Nat.rec (motive := fun x => Eq ((archiveStatePairBudget x).add (archiveStatePairBudget x)) (x.mul x.pred))
    ((Nat.zero_add Nat.zero).trans ((Nat.mul_zero Nat.zero).symm.trans
      (congrArg Nat.zero.mul Nat.pred_zero.symm)))
    (fun x ih => (rearrange x (archiveStatePairBudget x)).trans
      ((congrArg (fun z : Nat => z.add (x.add x)) ih).trans
        ((advance x).trans (congrArg x.succ.mul (Nat.pred_succ x).symm)))) n

theorem archiveOrderedStatePairs_length (states : List State) :
    Eq (archiveOrderedStatePairs states).length (states.length.mul states.length.pred) :=
  (bothPairOrientationsLength (enumerateUnorderedPairs states)).trans
    ((Eq.map₂ Nat.add (pairEnumerationLength states) (pairEnumerationLength states)).trans
      (doubledPairBudget states.length))

private theorem orientationsContain (p : PProd State State) (pairs : List (PProd State State))
    (listed : containsMatching (sameUnorderedPair p) pairs) :
    containsMatching (Eq p) (bothPairOrientations pairs) :=
  List.rec (motive := fun xs => containsMatching (sameUnorderedPair p) xs →
      containsMatching (Eq p) (bothPairOrientations xs)) (fun absent => absent)
    (fun _ _ ih appears => appears.elim
      (fun here => here.elim (fun forward => Or.inl (Eq.map₂ PProd.mk forward.left forward.right))
        (fun reversed => Or.inr (Or.inl (Eq.map₂ PProd.mk reversed.left reversed.right))))
      (fun later => Or.inr (Or.inr (ih later)))) pairs listed

private theorem memberHasArchiveIndex {Item : Type u} (items : List Item) (value : Item)
    (listed : containsMatching (Eq value) items) :
    Exists (fun i => Eq (archiveStartAt items i) (Option.some value)) :=
  List.rec (motive := fun xs => containsMatching (Eq value) xs →
    Exists (fun i => Eq (archiveStartAt xs i) (Option.some value)))
    (fun absent => False.elim absent)
    (fun _ _ ih found => found.elim
      (fun here => Exists.intro Nat.zero (congrArg Option.some here.symm))
      (fun later => (ih later).elim fun i atIndex => Exists.intro i.succ atIndex)) items listed

theorem archiveOrderedStatePairs_covers (states : List State) (pair : PProd State State)
    (firstListed : Exists (fun i => Eq (archiveStartAt states i) (Option.some pair.fst)))
    (secondListed : Exists (fun i => Eq (archiveStartAt states i) (Option.some pair.snd)))
    (different : Not (Eq pair.fst pair.snd)) :
    Exists (fun i => Eq (archiveStartAt (archiveOrderedStatePairs states) i) (Option.some pair)) :=
  let member := fun state (known : Exists (fun i => Eq (archiveStartAt states i) (Option.some state))) =>
    known.elim (fun i hi => lookupYieldsMember states i state hi)
  let listed := enumerateUnorderedPairsCovers states pair.fst pair.snd
    (member pair.fst firstListed) (member pair.snd secondListed) different
  memberHasArchiveIndex (archiveOrderedStatePairs states) pair
    (orientationsContain pair (enumerateUnorderedPairs states) listed)

/-- A complete finite state enumeration gives a scan budget of one visit per
    unordered pair of distinct indices. The result decides the supplied action list. -/
theorem searchArchiveClock_decidesWithinPairBudget
    (sameState : State → State → Bool)
    (stateSound : ∀ x y, Iff (Eq (sameState x y) Bool.true) (Eq x y))
    (sameReading : Reading → Reading → Bool) (sameCost : Int → Int → Bool)
    (step : State → Action → Option (PProd State Reading)) (cost : State → Action → Int)
    (actions : List Action) (starts everyState : List State) (fuel : Nat)
    (stateEnumeration : ∀ s, Exists (fun j => Eq (archiveStartAt everyState j) (Option.some s)))
    (enough : Nat.le (archiveStatePairBudget everyState.length) fuel) :
    Not (Eq (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.fuelExhausted) :=
  let listsAll := fun s => (stateEnumeration s).elim (fun j found => lookupYieldsMember everyState j s found)
  let pairs := enumerateUnorderedPairs everyState
  searchArchiveClock_decidesAtCapacity sameState stateSound sameReading sameCost step cost actions starts
    (archiveStatePairBudget everyState.length) fuel
    (fun entries distinct =>
      have extended := enumeratesAllDistinctPairsLength entries pairs distinct (fun p found =>
        enumerateUnorderedPairsCovers everyState p.fst p.snd (listsAll p.fst) (listsAll p.snd)
          (distinctEntryHasDifferentStates p entries distinct found))
      Eq.subst (motive := Nat.le entries.length) (pairEnumerationLength everyState) extended)
    enough

end

end Omega.Computability
