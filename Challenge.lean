/-
  Challenge.lean — Worker 20B (`w20b_formal_bsw_size_width_and_trees`)
  Choice-Free Pure-`Init` Lean v4.36.0 Specification (0 Nat-subtraction):
    1. Subsuming Tree-Like Resolution (`ResTree`, `clauseSubsumes`, `treeDerives`),
       Universal Soundness, Constructive Tree <-> DAG Width Equivalence (`treeToLines`,
       `buildTreesFromLines`), and Subclause-Forwarding Literal Restriction (`restrictTree`)
       with Asymmetric Root-Pivot Branching Shrinkage.
    2. Choice-Free `Nat-subtraction`-Free Ben-Sasson–Wigderson (2001) Lemma 3.2 (`liftTree`,
       `plugUnitTree`, `stitchRefutations`), Constructive Width Compression, and Exact
       Tree-Like Size-Width Tradeoff Theorem (`initWidth F + d ≤ wMin → 2 ^ d ≤ treeLeaves T`,
       BSW 2001 Theorem 3.5).
    3. Astra-Hardened Subclause-Forwarding DAG Restriction Compiler (`restrictDAG`) and
       Deduplicated High-Degree Literal Incidence & Greedy Pigeonhole Restriction Theorem
       (`countWideClauses * w ≤ 2 * nVars * killed` and `wideAfter + killed ≤ wideBefore`).
    4. Structural `O(|V|)` Connected Odd-Charge Tseitin Expansion-to-Width & Exponential
       Tree-Size Engine (Zero `2^|E|` Reduction) Instantiated on High-Expansion Families:
       - Odd-Charge `K_4` (`initWidth = 3`, `width ≥ 4`, `treeLeaves ≥ 4 ≥ 2^1`),
       - 3-Regular Petersen Cubic Expander `Pet_10` (`initWidth = 3`, `2 < |U| ≤ 4`
         cut expansion `≥ 5`, `width ≥ 5`, `treeLeaves ≥ 2^2 = 4` & `≥ 8`),
       - Odd-Charge `K_6` (`initWidth = 5`, `2 < |U| ≤ 4` cut expansion `≥ 8`,
         `width ≥ 8`, `treeLeaves ≥ 2^3 = 8` & `≥ 16`),
       plus Disconnected `K_3 ⊔ K_3` and Even-Charge Boundary Falsifiers.
-/
module

prelude
public import Init.Data.Bool
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Data.List.Lemmas
public import Init.Data.Repr
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.String.Basic

@[expose] public section

namespace BSWSizeWidthAndTrees

-- ============================================================================
-- PART I: Propositional Clauses, Distinct-Variable Width, DAGs & `ResTree`
-- ============================================================================

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause

def emptyClause : Clause := []

def evalLiteral (lit : Literal) (a : Nat → Bool) : Bool :=
  a lit.1 == lit.2

def evalClause : Clause → (Nat → Bool) → Bool
  | [], _ => false
  | lit :: rest, a => evalLiteral lit a || evalClause rest a

def evalCNF : CNF → (Nat → Bool) → Bool
  | [], _ => true
  | c :: cs, a => evalClause c a && evalCNF cs a

def hasLit (v : Nat) (pol : Bool) : Clause → Bool
  | [] => false
  | (u, b) :: rest => ((u == v) && (b == pol)) || hasLit v pol rest

def varInClause (v : Nat) (c : Clause) : Bool :=
  hasLit v true c || hasLit v false c

def clauseVarsBelow (nVars : Nat) : Clause → Bool
  | [] => true
  | (v, _) :: rest => Nat.blt v nVars && clauseVarsBelow nVars rest

def allClausesVarsBelow (nVars : Nat) : List Clause → Bool
  | [] => true
  | c :: cs => clauseVarsBelow nVars c && allClausesVarsBelow nVars cs

def countVarsBelow : Nat → Clause → Nat
  | 0, _ => 0
  | v + 1, c => (if varInClause v c then 1 else 0) + countVarsBelow v c

def natInList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natInList x ys

def listNoDup : List Nat → Bool
  | [] => true
  | x :: xs => (!(natInList x xs)) && listNoDup xs

def clauseVars : Clause → List Nat
  | [] => []
  | (v, _) :: rest =>
    let vs := clauseVars rest
    if natInList v vs then vs else v :: vs

/-- Exact distinct-variable width of a clause `c`. -/
def width (c : Clause) : Nat :=
  (clauseVars c).length

def initWidth : CNF → Nat
  | [] => 0
  | c :: cs => Nat.max (width c) (initWidth cs)

def clauseSubsumes : Clause → Clause → Bool
  | [], _ => true
  | (v, b) :: rest, dst => hasLit v b dst && clauseSubsumes rest dst

def setAssign (a : Nat → Bool) (v : Nat) (val : Bool) : Nat → Bool :=
  fun x => if x == v then val else a x

def flipAssign (a : Nat → Bool) (e : Nat) : Nat → Bool :=
  fun x => if x == e then !(a x) else a x

def filterOutVar (v : Nat) : Clause → Clause
  | [] => []
  | (u, b) :: rest =>
    if u == v then filterOutVar v rest else (u, b) :: filterOutVar v rest

/-- Restrict clause `c` under `x_v := val`: returns `none` if `c` is satisfied,
    or `some (filterOutVar v c)` otherwise. -/
def restrictClause (v : Nat) (val : Bool) (c : Clause) : Option Clause :=
  if hasLit v val c then none else some (filterOutVar v c)

def restrictCNF (v : Nat) (val : Bool) : CNF → CNF
  | [] => []
  | c :: cs =>
    match restrictClause v val c with
    | none => restrictCNF v val cs
    | some c' => c' :: restrictCNF v val cs

/-- Chronological Resolution derivation step (`ax idx` or `res pivot left right`). -/
inductive ResStep where
  | ax (idx : Nat)
  | res (pivot : Nat) (left right : Nat)
  deriving DecidableEq, Repr

def nthClause : List Clause → Nat → Option Clause
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, k + 1 => nthClause cs k

def subsetLitsExcept (skipVar : Nat) (skipPol : Bool) (src dst : Clause) : Bool :=
  match src with
  | [] => true
  | (v, b) :: rest =>
    (((v == skipVar) && (b == skipPol)) || hasLit v b dst) &&
    subsetLitsExcept skipVar skipPol rest dst

def subsetOfResolvent (pivot : Nat) (cL cR : Clause) : Clause → Bool
  | [] => true
  | (v, b) :: rest =>
    (!(v == pivot)) && (hasLit v b cL || hasLit v b cR) &&
    subsetOfResolvent pivot cL cR rest

/-- Exact propositional resolvent check on `pivot`: `cL` has `+pivot`, `cR` has `-pivot`,
    and `c` has exact literal set `(cL \ {+pivot}) ∪ (cR \ {-pivot})`. -/
def isResolvent (pivot : Nat) (cL cR c : Clause) : Bool :=
  hasLit pivot true cL &&
  hasLit pivot false cR &&
  subsetLitsExcept pivot true cL c &&
  subsetLitsExcept pivot false cR c &&
  subsetOfResolvent pivot cL cR c

def validStep (F : CNF) (derived : List Clause) (c : Clause) (step : ResStep) : Bool :=
  match step with
  | .ax idx =>
    match nthClause F idx with
    | some axClause => c == axClause
    | none => false
  | .res pivot leftIdx rightIdx =>
    match nthClause derived leftIdx, nthClause derived rightIdx with
    | some cL, some cR => isResolvent pivot cL cR c
    | _, _ => false

def validLinesAux (F : CNF) (derived : List Clause) : List (Clause × ResStep) → Bool
  | [] => true
  | (c, step) :: rest =>
    validStep F derived c step && validLinesAux F (derived ++ [c]) rest

def endsWithEmpty : List (Clause × ResStep) → Bool
  | [] => false
  | [(c, _)] => c == []
  | _ :: rest => endsWithEmpty rest

def validRefutation (F : CNF) (lines : List (Clause × ResStep)) : Bool :=
  validLinesAux F [] lines && endsWithEmpty lines

def clausesOf : List (Clause × ResStep) → List Clause
  | [] => []
  | (c, _) :: rest => c :: clausesOf rest

def dagWidth : List (Clause × ResStep) → Nat
  | [] => 0
  | (c, _) :: rest => Nat.max (width c) (dagWidth rest)

/-- Explicit binary Resolution derivation tree. -/
inductive ResTree where
  | leaf (axIdx : Nat) (c : Clause)
  | node (pivot : Nat) (c : Clause) (left right : ResTree)
  deriving DecidableEq, Repr

def ResTree.conclusion : ResTree → Clause
  | .leaf _ c => c
  | .node _ c _ _ => c

def validTree (F : CNF) : ResTree → Bool
  | .leaf idx c =>
    match nthClause F idx with
    | some axClause => c == axClause
    | none => false
  | .node pivot c left right =>
    validTree F left &&
    validTree F right &&
    isResolvent pivot left.conclusion right.conclusion c

/-- Subsuming tree derivation: `T` is a valid Resolution tree over `F` whose root clause
    subsumes `C` (`T.conclusion ⊆ C`). When `C = []`, `T.conclusion` is forced to be `[]`. -/
def treeDerives (F : CNF) (T : ResTree) (C : Clause) : Bool :=
  validTree F T && clauseSubsumes T.conclusion C

def treeLeaves : ResTree → Nat
  | .leaf _ _ => 1
  | .node _ _ left right => treeLeaves left + treeLeaves right

def treeWidth : ResTree → Nat
  | .leaf _ c => width c
  | .node _ c left right =>
    Nat.max (width c) (Nat.max (treeWidth left) (treeWidth right))

def treeToLinesAux : ResTree → Nat → List (Clause × ResStep) × Nat
  | .leaf idx c, offset => ([(c, .ax idx)], offset)
  | .node pivot c left right, offset =>
    let (lLines, lRoot) := treeToLinesAux left offset
    let (rLines, rRoot) := treeToLinesAux right (offset + lLines.length)
    let myIdx := (offset + lLines.length) + rLines.length
    ((lLines ++ rLines) ++ [(c, .res pivot lRoot rRoot)], myIdx)

/-- Linearize a `ResTree` into a chronological Resolution DAG derivation of identical width. -/
def treeToLines (T : ResTree) : List (Clause × ResStep) :=
  (treeToLinesAux T 0).1

def nthTree : List ResTree → Nat → Option ResTree
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, k + 1 => nthTree ts k

def buildTreesFromLines (built : List ResTree) : List (Clause × ResStep) → List ResTree
  | [] => built
  | (c, .ax idx) :: rest =>
    buildTreesFromLines (built ++ [.leaf idx c]) rest
  | (c, .res pivot lIdx rIdx) :: rest =>
    match nthTree built lIdx, nthTree built rIdx with
    | some tL, some tR =>
      buildTreesFromLines (built ++ [.node pivot c tL tR]) rest
    | _, _ => built

-- ============================================================================
-- PART II: Constructive `restrictTree` & BSW Lemma 3.2 Width Stitching
-- ============================================================================

def findRestrictedAxOpt (v : Nat) (val : Bool) : CNF → Nat → Option (Nat × Clause)
  | [], _ => none
  | c :: _, 0 =>
    match restrictClause v val c with
    | none => none
    | some rc => some (0, rc)
  | c :: cs, k + 1 =>
    match restrictClause v val c, findRestrictedAxOpt v val cs k with
    | none, some (rIdx, rc) => some (rIdx, rc)
    | some _, some (rIdx, rc) => some (rIdx + 1, rc)
    | _, none => none

def findRestrictedAx (v : Nat) (val : Bool) (F : CNF) (idx : Nat) : Nat × Clause :=
  match findRestrictedAxOpt v val F idx with
  | some p => p
  | none => (0, [])

def findParentAxOpt (v : Nat) (val : Bool) : CNF → Nat → Option (Nat × Clause)
  | [], _ => none
  | c :: cs, rIdx =>
    match restrictClause v val c with
    | none =>
      match findParentAxOpt v val cs rIdx with
      | some (origIdx, origC) => some (origIdx + 1, origC)
      | none => none
    | some _ =>
      match rIdx with
      | 0 => some (0, c)
      | k + 1 =>
        match findParentAxOpt v val cs k with
        | some (origIdx, origC) => some (origIdx + 1, origC)
        | none => none

def findParentAx (v : Nat) (val : Bool) (F : CNF) (rIdx : Nat) : Nat × Clause :=
  match findParentAxOpt v val F rIdx with
  | some p => p
  | none => (0, [])

/-- Subclause-forwarding literal restriction on `ResTree` under `x_v := val`. -/
def restrictTree (v : Nat) (val : Bool) (F : CNF) : ResTree → ResTree
  | .leaf idx _ =>
    let (rIdx, rc) := findRestrictedAx v val F idx
    .leaf rIdx rc
  | .node pivot _ left right =>
    if pivot == v then
      if val then restrictTree v true F right else restrictTree v false F left
    else
      let lSub := restrictTree v val F left
      let rSub := restrictTree v val F right
      if !(hasLit pivot true lSub.conclusion) then
        lSub
      else if !(hasLit pivot false rSub.conclusion) then
        rSub
      else
        let resC := filterOutVar pivot lSub.conclusion ++ filterOutVar pivot rSub.conclusion
        .node pivot resC lSub rSub

/-- Un-restrict a tree derivation over `restrictCNF v val F` back to `F`, introducing at most
    the single complementary literal `(v, !val)` and increasing width by at most `+1`. -/
def liftTree (v : Nat) (val : Bool) (F : CNF) : ResTree → ResTree
  | .leaf rIdx _ =>
    let (origIdx, origC) := findParentAx v val F rIdx
    .leaf origIdx origC
  | .node pivot _ left right =>
    let lLift := liftTree v val F left
    let rLift := liftTree v val F right
    if !(hasLit pivot true lLift.conclusion) then
      lLift
    else if !(hasLit pivot false rLift.conclusion) then
      rLift
    else
      let resC := filterOutVar pivot lLift.conclusion ++ filterOutVar pivot rLift.conclusion
      .node pivot resC lLift rLift

/-- Resolve away `(v, !unitPol)` from every leaf of `T_other` (over `restrictCNF v unitPol F`)
    using `unitTree` (a valid tree over `F` deriving `{(v, unitPol)}`). -/
def plugUnitTree (v : Nat) (unitPol : Bool) (F : CNF) (unitTree : ResTree) :
    ResTree → ResTree
  | .leaf rIdx d1 =>
    let (origIdx, origC) := findParentAx v unitPol F rIdx
    if !(hasLit v (!unitPol) origC) then
      .leaf origIdx origC
    else if unitPol then
      .node v d1 unitTree (.leaf origIdx origC)
    else
      .node v d1 (.leaf origIdx origC) unitTree
  | .node pivot c left right =>
    .node pivot c
      (plugUnitTree v unitPol F unitTree left)
      (plugUnitTree v unitPol F unitTree right)

/-- Constructive BSW 2001 Lemma 3.2 width-stitching combinator. -/
def stitchRefutations (v : Nat) (smallVal : Bool) (F : CNF)
    (tSmall tLarge : ResTree) : ResTree :=
  let lifted := liftTree v smallVal F tSmall
  let unitPol := !smallVal
  if !(hasLit v unitPol lifted.conclusion) then
    lifted
  else
    plugUnitTree v unitPol F lifted tLarge

-- ============================================================================
-- PART III: Deduplicated Greedy High-Degree Incidence & `restrictDAG` Compiler
-- ============================================================================

def listNoDupLits : Clause → Bool
  | [] => true
  | (v, b) :: rest => (!(hasLit v b rest)) && listNoDupLits rest

def dedupClause : Clause → Clause
  | [] => []
  | (v, b) :: rest =>
    let rest' := dedupClause rest
    if hasLit v b rest' then rest' else (v, b) :: rest'

def countWideClauses (minW : Nat) : List Clause → Nat
  | [] => 0
  | c :: cs =>
    (if Nat.ble minW (width c) then 1 else 0) + countWideClauses minW cs

def litHitWideCount (minW v : Nat) (pol : Bool) : List Clause → Nat
  | [] => 0
  | c :: cs =>
    (if Nat.ble minW (width c) && hasLit v pol (dedupClause c) then 1 else 0) +
    litHitWideCount minW v pol cs

def bestPolForVar (minW v : Nat) (cs : List Clause) : Literal × Nat :=
  let hF := litHitWideCount minW v false cs
  let hT := litHitWideCount minW v true cs
  if Nat.ble hT hF then ((v, false), hF) else ((v, true), hT)

def selectMaxHitAux (minW : Nat) (cs : List Clause) : Nat → Literal × Nat
  | 0 => ((0, false), 0)
  | 1 => bestPolForVar minW 0 cs
  | v + 2 =>
    let prev := selectMaxHitAux minW cs (v + 1)
    let cur := bestPolForVar minW (v + 1) cs
    if Nat.ble cur.2 prev.2 then prev else cur

def selectMaxHitLiteral (nVars minW : Nat) (cs : List Clause) : Literal :=
  (selectMaxHitAux minW cs nVars).1

def nthRemap : List (Option (Nat × Clause)) → Nat → Option (Nat × Clause)
  | [], _ => none
  | entry :: _, 0 => entry
  | _ :: rest, k + 1 => nthRemap rest k

def takeLines : Nat → List (Clause × ResStep) → List (Clause × ResStep)
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeLines k xs

def restrictDAGStep (v : Nat) (val : Bool) (F : CNF)
    (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause)))
    (c : Clause) (step : ResStep) :
    List (Clause × ResStep) × Option (Nat × Clause) :=
  if hasLit v val c then
    (newLines, none)
  else
    match step with
    | .ax idx =>
      let (rIdx, rc) := findRestrictedAx v val F idx
      let myIdx := newLines.length
      (newLines ++ [(rc, .ax rIdx)], some (myIdx, rc))
    | .res pivot lIdx rIdx =>
      if pivot == v then
        let targetIdx := if val then rIdx else lIdx
        (newLines, nthRemap remap targetIdx)
      else
        match nthRemap remap lIdx, nthRemap remap rIdx with
        | some (lNew, dL), some (rNew, dR) =>
          if !(hasLit pivot true dL) then
            (newLines, some (lNew, dL))
          else if !(hasLit pivot false dR) then
            (newLines, some (rNew, dR))
          else
            let dRes := filterOutVar pivot dL ++ filterOutVar pivot dR
            let myIdx := newLines.length
            (newLines ++ [(dRes, .res pivot lNew rNew)], some (myIdx, dRes))
        | _, _ => (newLines, none)

def restrictDAGLoop (v : Nat) (val : Bool) (F : CNF)
    (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause)))
    (lastEntry : Option (Nat × Clause)) :
    List (Clause × ResStep) → List (Clause × ResStep) × Option (Nat × Clause)
  | [] => (newLines, lastEntry)
  | (c, step) :: rest =>
    let (newLines', entry) := restrictDAGStep v val F newLines remap c step
    restrictDAGLoop v val F newLines' (remap ++ [entry]) entry rest

/-- Subclause-forwarding DAG restriction compiler: drops every line satisfied by `x_v := val`,
    forwards parent indices whenever a pivot disappears, and truncates cleanly at `[]`. -/
def restrictDAG (v : Nat) (val : Bool) (F : CNF)
    (lines : List (Clause × ResStep)) : List (Clause × ResStep) :=
  let (newLines, lastEntry) := restrictDAGLoop v val F [] [] none lines
  match lastEntry with
  | some (botIdx, _) => takeLines (botIdx + 1) newLines
  | none => newLines

-- ============================================================================
-- PART IV: Indexed Graphs, Tseitin Equations, Complement Witnesses & Expanders
-- ============================================================================

structure IndexedGraph where
  numVerts : Nat
  numEdges : Nat
  endpointA : Nat → Nat
  endpointB : Nat → Nat
  endpointsValid : ∀ e, e < numEdges → endpointA e < numVerts ∧ endpointB e < numVerts

def edgeIncidenceParity (G : IndexedGraph) (v e : Nat) : Bool :=
  Bool.xor (v == G.endpointA e) (v == G.endpointB e)

def vertexParityAux (G : IndexedGraph) (v : Nat) (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | e + 1 =>
    let prev := vertexParityAux G v a e
    if edgeIncidenceParity G v e then Bool.xor prev (a e) else prev

def vertexParity (G : IndexedGraph) (v : Nat) (a : Nat → Bool) : Bool :=
  vertexParityAux G v a G.numEdges

def satisfiesVertex (G : IndexedGraph) (charge : Nat → Bool) (v : Nat) (a : Nat → Bool) : Bool :=
  vertexParity G v a == charge v

def satisfiesSubsetAux (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool)
    (a : Nat → Bool) : Nat → Bool
  | 0 => true
  | v + 1 =>
    (if U v then satisfiesVertex G charge v a else true) &&
    satisfiesSubsetAux G charge U a v

def satisfiesSubset (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool)
    (a : Nat → Bool) : Bool :=
  satisfiesSubsetAux G charge U a G.numVerts

def dropVert (U : Nat → Bool) (v : Nat) : Nat → Bool :=
  fun x => if x == v then false else U x

def unionSubset (U1 U2 : Nat → Bool) : Nat → Bool :=
  fun x => U1 x || U2 x

def singletonVert (v : Nat) : Nat → Bool :=
  fun x => x == v

def fullVertSet : Nat → Bool :=
  fun _ => true

def subsetSize : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | v + 1, U => (if U v then 1 else 0) + subsetSize v U

def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => nthBool bs i

def extendBitLists : List (List Bool) → List (List Bool)
  | [] => []
  | bs :: rest => (false :: bs) :: (true :: bs) :: extendBitLists rest

def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => extendBitLists (allBitLists k)

def entailsOnBitLists (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool)
    (C : Clause) : List (List Bool) → Bool
  | [] => true
  | ab :: rest =>
    ((!(satisfiesSubset G charge U (nthBool ab))) || evalClause C (nthBool ab)) &&
    entailsOnBitLists G charge U C rest

def subsetEntails (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool)
    (C : Clause) : Bool :=
  entailsOnBitLists G charge U C (allBitLists G.numEdges)

def isMinimalSupport (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool)
    (C : Clause) : Prop :=
  subsetEntails G charge U C = true ∧
  ∀ v, v < G.numVerts → U v = true → subsetEntails G charge (dropVert U v) C = false

def isBoundaryEdge (G : IndexedGraph) (U : Nat → Bool) (e : Nat) : Bool :=
  Bool.xor (U (G.endpointA e)) (U (G.endpointB e))

def countBoundaryEdgesBelow (G : IndexedGraph) (U : Nat → Bool) : Nat → Nat
  | 0 => 0
  | e + 1 => (if isBoundaryEdge G U e then 1 else 0) + countBoundaryEdgesBelow G U e

def boundarySize (G : IndexedGraph) (U : Nat → Bool) : Nat :=
  countBoundaryEdgesBelow G U G.numEdges

def findMinEntailingAux (G : IndexedGraph) (charge : Nat → Bool) (C : Clause) :
    List (List Bool) → Option (List Bool × Nat)
  | [] => none
  | ub :: rest =>
    let tailMin := findMinEntailingAux G charge C rest
    if subsetEntails G charge (nthBool ub) C then
      let sz := subsetSize G.numVerts (nthBool ub)
      match tailMin with
      | none => some (ub, sz)
      | some (bestUb, bestSz) =>
        if Nat.ble sz bestSz then some (ub, sz) else some (bestUb, bestSz)
    else
      tailMin

def muTseitin (G : IndexedGraph) (charge : Nat → Bool) (C : Clause) : Nat :=
  match findMinEntailingAux G charge C (allBitLists G.numVerts) with
  | some (_, sz) => sz
  | none => G.numVerts + 1

def incidentEdgesBelow (G : IndexedGraph) (v : Nat) : Nat → List Nat
  | 0 => []
  | e + 1 =>
    if edgeIncidenceParity G v e then
      incidentEdgesBelow G v e ++ [e]
    else
      incidentEdgesBelow G v e

def incidentEdges (G : IndexedGraph) (v : Nat) : List Nat :=
  incidentEdgesBelow G v G.numEdges

def xorBoolList : List Bool → Bool
  | [] => false
  | b :: bs => Bool.xor b (xorBoolList bs)

def forbidTupleClause : List Nat → List Bool → Clause
  | [], _ => []
  | _, [] => []
  | e :: es, b :: bs => (e, !b) :: forbidTupleClause es bs

def filterViolatingClauses (es : List Nat) (reqParity : Bool) : List (List Bool) → CNF
  | [] => []
  | bs :: rest =>
    if xorBoolList bs == reqParity then
      filterViolatingClauses es reqParity rest
    else
      forbidTupleClause es bs :: filterViolatingClauses es reqParity rest

def vertexTseitinClauses (G : IndexedGraph) (charge : Nat → Bool) (v : Nat) : CNF :=
  let es := incidentEdges G v
  filterViolatingClauses es (charge v) (allBitLists es.length)

def tseitinCNFAux (G : IndexedGraph) (charge : Nat → Bool) : Nat → CNF
  | 0 => []
  | v + 1 => tseitinCNFAux G charge v ++ vertexTseitinClauses G charge v

def tseitinCNF (G : IndexedGraph) (charge : Nat → Bool) : CNF :=
  tseitinCNFAux G charge G.numVerts

def totalChargeParityAux (charge : Nat → Bool) : Nat → Bool
  | 0 => false
  | v + 1 => Bool.xor (charge v) (totalChargeParityAux charge v)

def totalChargeParity (G : IndexedGraph) (charge : Nat → Bool) : Bool :=
  totalChargeParityAux charge G.numVerts

def edgeListAssign (es : List Nat) : Nat → Bool :=
  fun e => natInList e es

def checkComplementWitnessesAux (G : IndexedGraph) (charge : Nat → Bool)
    (wits : Nat → List Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    satisfiesSubset G charge (dropVert fullVertSet r) (edgeListAssign (wits r)) &&
    checkComplementWitnessesAux G charge wits r

/-- `O(|V| * |E|)` connectivity & proper-subset satisfiability certificate: for each vertex
    `r < G.numVerts`, `edgeListAssign (wits r)` satisfies `V(G) \ {r}`. -/
def allComplementWitnessesValid (G : IndexedGraph) (charge : Nat → Bool)
    (wits : Nat → List Nat) : Bool :=
  checkComplementWitnessesAux G charge wits G.numVerts

def checkBdryInInterval (G : IndexedGraph) (lo hi minBdry : Nat) :
    List (List Bool) → Bool
  | [] => true
  | ub :: rest =>
    let sz := subsetSize G.numVerts (nthBool ub)
    ((!(Nat.blt lo sz && Nat.ble sz hi)) ||
      Nat.ble minBdry (boundarySize G (nthBool ub))) &&
    checkBdryInInterval G lo hi minBdry rest

-- 1. Complete Graph `K_4` (4 vertices, 6 edges, 3-regular)
def k4EndpointA : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 0

def k4EndpointB : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3 | _ => 0

def elimLtZeroB {P : Nat → Prop} (e : Nat) (h : e < 0) : P e :=
  False.elim (Nat.not_lt_zero e h)

def elimLtSuccB {P : Nat → Prop} {k : Nat}
    (hRest : ∀ m, m < k → P m) (hTop : P k) : ∀ e, e < k + 1 → P e :=
  fun e he =>
    Or.elim (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he))
      (fun hEq => Eq.ndrec hTop (Eq.symm hEq))
      (fun hLt => hRest e hLt)

def k4Graph : IndexedGraph where
  numVerts := 4
  numEdges := 6
  endpointA := k4EndpointA
  endpointB := k4EndpointB
  endpointsValid := (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB elimLtZeroB (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩))

def oddZeroCharge : Nat → Bool
  | 0 => true
  | _ => false

def k4ComplementEdges : Nat → List Nat
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | _ => []

def k4OddTseitinCNF : CNF :=
  tseitinCNF k4Graph oddZeroCharge

-- 2. 3-Regular Petersen Cubic Expander `Pet_10` (10 vertices, 15 edges, degree 3)
def petersenEndpointA : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9
  | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 3 | 14 => 4
  | _ => 0

def petersenEndpointB : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 5 | 9 => 6
  | 10 => 5 | 11 => 6 | 12 => 7 | 13 => 8 | 14 => 9
  | _ => 0

def petersenGraph : IndexedGraph where
  numVerts := 10
  numEdges := 15
  endpointA := petersenEndpointA
  endpointB := petersenEndpointB
  endpointsValid := (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB elimLtZeroB (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩))

def petersenComplementEdges : Nat → List Nat
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [4, 3]
  | 4 => [4]
  | 5 => [10]
  | 6 => [0, 11]
  | 7 => [10, 5]
  | 8 => [10, 8]
  | 9 => [4, 14]
  | _ => []

def petersenOddTseitinCNF : CNF :=
  tseitinCNF petersenGraph oddZeroCharge

def petersenEvenCharge : Nat → Bool
  | 0 => true
  | 5 => true
  | _ => false

def petersenEvenWitnessAssign : Nat → Bool :=
  edgeListAssign [10]

-- 3. Complete Graph `K_6` (6 vertices, 15 edges, 5-regular)
def k6EndpointA : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0
  | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1
  | 9 => 2 | 10 => 2 | 11 => 2
  | 12 => 3 | 13 => 3
  | 14 => 4
  | _ => 0

def k6EndpointB : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
  | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5
  | 9 => 3 | 10 => 4 | 11 => 5
  | 12 => 4 | 13 => 5
  | 14 => 5
  | _ => 0

def k6Graph : IndexedGraph where
  numVerts := 6
  numEdges := 15
  endpointA := k6EndpointA
  endpointB := k6EndpointB
  endpointsValid := (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB elimLtZeroB (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩))

def k6ComplementEdges : Nat → List Nat
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [3]
  | 5 => [4]
  | _ => []

def k6OddTseitinCNF : CNF :=
  tseitinCNF k6Graph oddZeroCharge

def k6EvenCharge : Nat → Bool
  | 0 => true
  | 1 => true
  | _ => false

def k6EvenWitnessAssign : Nat → Bool :=
  edgeListAssign [0]

-- 4. Disconnected `K_3 ⊔ K_3` Falsifier (6 vertices, 6 edges, odd total charge)
def k3DisjointEndpointA : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 0

def k3DisjointEndpointB : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3 | _ => 0

def k3DisjointGraph : IndexedGraph where
  numVerts := 6
  numEdges := 6
  endpointA := k3DisjointEndpointA
  endpointB := k3DisjointEndpointB
  endpointsValid := (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB (elimLtSuccB elimLtZeroB (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩))

def k3FirstComponent : Nat → Bool
  | 0 => true | 1 => true | 2 => true | _ => false

def k3DisjointTreeRefutation : ResTree :=
  .node 2 []
    (.node 1 [(2, true)]
      (.node 0 [(2, true), (1, true)]
        (.leaf 0 [(0, true), (2, true)])
        (.leaf 2 [(0, false), (1, true)]))
      (.leaf 4 [(1, false), (2, true)]))
    (.node 1 [(2, false)]
      (.leaf 5 [(1, true), (2, false)])
      (.node 0 [(1, false), (2, false)]
        (.leaf 3 [(0, true), (1, false)])
        (.leaf 1 [(0, false), (2, false)])))

-- ============================================================================
-- PART V: Fourteen Exported Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (Subsuming Tree-Like Resolution Soundness & Refutation Exactness):
    Whenever `treeDerives F T C = true` and `evalCNF F a = true`, `evalClause C a = true`;
    in particular, if `treeDerives F T emptyClause = true`, then `T.conclusion = emptyClause`
    and `evalCNF F a = false` for every assignment `a`. -/
theorem tree_derives_sound_and_refutation_unsat
    (F : CNF) (T : ResTree) :
    (∀ (C : Clause) (a : Nat → Bool),
      treeDerives F T C = true → evalCNF F a = true → evalClause C a = true) ∧
    (treeDerives F T emptyClause = true →
      T.conclusion = emptyClause ∧ ∀ a : Nat → Bool, evalCNF F a = false) := by
  sorry

/-- Theorem 2 (Constructive Tree <-> DAG Refutation Width Equivalence):
    Every valid tree refutation `T` of `F` linearizes via `treeToLines T` into a valid
    chronological DAG refutation of identical width (`dagWidth (treeToLines T) = treeWidth T`),
    and every valid chronological DAG refutation `lines` unfolds into a valid tree refutation
    of `F` with `treeWidth ≤ dagWidth lines`. -/
theorem tree_and_dag_refutation_width_equivalence
    (F : CNF) :
    (∀ T : ResTree,
      validTree F T = true → T.conclusion = emptyClause →
      validRefutation F (treeToLines T) = true ∧ dagWidth (treeToLines T) = treeWidth T) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation F lines = true →
      ∃ T : ResTree,
        validTree F T = true ∧ T.conclusion = emptyClause ∧ treeWidth T ≤ dagWidth lines) := by
  sorry

/-- Theorem 3 (Subclause-Forwarding `restrictTree` Validity & Root-Pivot Branch Shrinkage):
    Restricting `T` under `x_v := val` preserves subsuming tree derivability over
    `restrictCNF v val F` without increasing leaf count or width; moreover, when the root
    of a tree refutation `T = .node v [] L R` resolves on `v`, restricting `v := false`
    and `v := true` yields refutations of `restrictCNF v false F` and `restrictCNF v true F`
    with `≤ treeLeaves L` and `≤ treeLeaves R` leaves (`treeLeaves L + treeLeaves R = treeLeaves T`). -/
theorem restrict_tree_preserves_derivation_and_shrinks_pivot
    (v : Nat) (F : CNF) :
    (∀ (val : Bool) (T : ResTree) (C C' : Clause),
      treeDerives F T C = true →
      restrictClause v val C = some C' →
      treeDerives (restrictCNF v val F) (restrictTree v val F T) C' = true ∧
      treeLeaves (restrictTree v val F T) ≤ treeLeaves T ∧
      treeWidth (restrictTree v val F T) ≤ treeWidth T) ∧
    (∀ (L R : ResTree),
      validTree F (.node v emptyClause L R) = true →
      let T0 := restrictTree v false F (.node v emptyClause L R)
      let T1 := restrictTree v true F (.node v emptyClause L R)
      validTree (restrictCNF v false F) T0 = true ∧ T0.conclusion = emptyClause ∧
      treeLeaves T0 ≤ treeLeaves L ∧
      validTree (restrictCNF v true F) T1 = true ∧ T1.conclusion = emptyClause ∧
      treeLeaves T1 ≤ treeLeaves R ∧
      treeLeaves L + treeLeaves R = treeLeaves (.node v emptyClause L R)) := by
  sorry

/-- Theorem 4 (Constructive Ben-Sasson–Wigderson 2001 Lemma 3.2 — Width Stitching):
    Given valid tree refutations `tSmall` of `restrictCNF v smallVal F` and `tLarge` of
    `restrictCNF v (!smallVal) F`, `stitchRefutations v smallVal F tSmall tLarge` is a valid
    tree refutation of `F` of width at most `max (initWidth F) (max (treeWidth tSmall + 1) (treeWidth tLarge))`. -/
theorem bsw_lemma_3_2_width_stitching
    (v : Nat) (smallVal : Bool) (F : CNF) (tSmall tLarge : ResTree)
    (hSmall : validTree (restrictCNF v smallVal F) tSmall = true)
    (hSmallBot : tSmall.conclusion = emptyClause)
    (hLarge : validTree (restrictCNF v (!smallVal) F) tLarge = true)
    (hLargeBot : tLarge.conclusion = emptyClause) :
    let T := stitchRefutations v smallVal F tSmall tLarge
    validTree F T = true ∧
    T.conclusion = emptyClause ∧
    treeWidth T ≤ Nat.max (initWidth F) (Nat.max (treeWidth tSmall + 1) (treeWidth tLarge)) := by
  sorry

/-- Theorem 5 (Constructive BSW Width-Compression Theorem — Zero `Nat-subtraction`):
    For any `m w0 : Nat`, CNF `F` with `initWidth F ≤ w0`, and valid tree refutation `T` of `F`:
    (a) if `treeLeaves T < 2 ^ (m + 1)`, `F` admits a valid tree refutation `T_opt` with
        `treeWidth T_opt < w0 + (m + 1)`;
    (b) strengthened `1 ≤ w0` base: if `1 ≤ w0` and `treeLeaves T < 2 ^ (m + 2)`, `F` admits a
        valid tree refutation `T_opt` with `treeWidth T_opt ≤ w0 + m`. -/
theorem bsw_tree_width_compression_of_small_size
    (m w0 : Nat) (F : CNF) (T : ResTree)
    (hInit : initWidth F ≤ w0)
    (hValid : validTree F T = true)
    (hBot : T.conclusion = emptyClause) :
    (treeLeaves T < 2 ^ (m + 1) →
      ∃ T_opt : ResTree,
        validTree F T_opt = true ∧ T_opt.conclusion = emptyClause ∧
        treeWidth T_opt < w0 + (m + 1)) ∧
    (1 ≤ w0 → treeLeaves T < 2 ^ (m + 2) →
      ∃ T_opt : ResTree,
        validTree F T_opt = true ∧ T_opt.conclusion = emptyClause ∧
        treeWidth T_opt ≤ w0 + m) := by
  sorry

/-- Theorem 6 (Exact `Nat-subtraction`-Free Ben-Sasson–Wigderson Tree Size-Width Theorem — BSW 2001, Thm 3.5):
    For any CNF `F` and `d wMin : Nat` with `initWidth F + d ≤ wMin`, if every valid DAG
    Resolution refutation `lines` of `F` requires width `wMin ≤ dagWidth lines`, then EVERY
    valid tree Resolution refutation `T` of `F` satisfies `2 ^ d ≤ treeLeaves T` (and when
    `1 ≤ initWidth F` and `1 ≤ d`, `2 ^ (d + 1) ≤ treeLeaves T`). -/
theorem bsw_tree_size_width_theorem
    (F : CNF) (d wMin : Nat)
    (hGap : initWidth F + d ≤ wMin)
    (hMinWidth : ∀ lines : List (Clause × ResStep),
      validRefutation F lines = true → wMin ≤ dagWidth lines)
    (T : ResTree)
    (hValid : validTree F T = true)
    (hBot : T.conclusion = emptyClause) :
    2 ^ d ≤ treeLeaves T ∧
    (1 ≤ initWidth F → 1 ≤ d → 2 ^ (d + 1) ≤ treeLeaves T) := by
  sorry

/-- Theorem 7 (Astra Subclause-Forwarding `restrictDAG` Compiler & Wide-Clause Elimination):
    For every valid DAG refutation `lines` of `F`, literal `(v, val)`, and width threshold `minW`,
    `lines' = restrictDAG v val F lines` is a valid exact DAG refutation of `restrictCNF v val F`
    with non-increasing width and length, eliminating at least `litHitWideCount minW v val (clausesOf lines)`
    wide clauses (`wideAfter + killed ≤ wideBefore`). -/
theorem restrict_dag_preserves_refutation_and_kills_satisfied_wide_clauses
    (v : Nat) (val : Bool) (minW : Nat) (F : CNF) (lines : List (Clause × ResStep))
    (hValid : validRefutation F lines = true) :
    let lines' := restrictDAG v val F lines
    validRefutation (restrictCNF v val F) lines' = true ∧
    dagWidth lines' ≤ dagWidth lines ∧
    lines'.length ≤ lines.length ∧
    countWideClauses minW (clausesOf lines') +
      litHitWideCount minW v val (clausesOf lines) ≤
      countWideClauses minW (clausesOf lines) := by
  sorry

/-- Theorem 8 (Deduplicated High-Degree Pigeonhole Incidence & Greedy DAG Restriction Step):
    `dedupClause` normalizes clauses to duplicate-free literal sets of identical width, and for
    any valid DAG refutation `lines` of `F` over `< nVars` variables (`1 ≤ nVars`) and threshold
    `minW`, greedy literal selection `(bestV, bestPol) = selectMaxHitLiteral nVars minW (clausesOf lines)`
    satisfies `bestV < nVars`, `wideCount * minW ≤ 2 * nVars * killed`, and restricting `lines`
    by `(bestV, bestPol)` produces a valid refutation whose wide-clause count drops by `≥ killed`. -/
theorem dag_greedy_high_degree_incidence_and_restriction_step
    (nVars minW : Nat) (F : CNF) (lines : List (Clause × ResStep))
    (hn : 1 ≤ nVars)
    (hValid : validRefutation F lines = true)
    (hVars : allClausesVarsBelow nVars (clausesOf lines) = true) :
    (∀ c : Clause, listNoDupLits (dedupClause c) = true ∧ width (dedupClause c) = width c) ∧
    let best := selectMaxHitLiteral nVars minW (clausesOf lines)
    let killed := litHitWideCount minW best.1 best.2 (clausesOf lines)
    let lines' := restrictDAG best.1 best.2 F lines
    best.1 < nVars ∧
    validRefutation (restrictCNF best.1 best.2 F) lines' = true ∧
    countWideClauses minW (clausesOf lines) * minW ≤ (2 * nVars) * killed ∧
    countWideClauses minW (clausesOf lines') + killed ≤
      countWideClauses minW (clausesOf lines) := by
  sorry

/-- Theorem 9 (Master Structural Connected Odd-Charge Tseitin Expansion-to-Width & Tree-Size Engine):
    For any `IndexedGraph G`, `charge` with `totalChargeParity G charge = true`, complement
    witnesses `wits` (`allComplementWitnessesValid G charge wits = true`), BSW interval `s`
    (`1 ≤ s`, `s + s < G.numVerts`), boundary expansion `minBdry` on `(s, 2s]`, and gap `d`
    with `initWidth (tseitinCNF G charge) + d ≤ minBdry`:
    `muTseitin G charge emptyClause = G.numVerts`, every DAG refutation has `minBdry ≤ dagWidth`,
    and every tree refutation `T` has `minBdry ≤ treeWidth T ∧ 2 ^ d ≤ treeLeaves T`. -/
theorem structural_connected_odd_tseitin_expansion_to_width_and_tree_size
    (G : IndexedGraph) (charge : Nat → Bool) (wits : Nat → List Nat)
    (s minBdry d : Nat)
    (hOdd : totalChargeParity G charge = true)
    (hConn : allComplementWitnessesValid G charge wits = true)
    (hs : 1 ≤ s)
    (hInterval : s + s < G.numVerts)
    (hExpand : checkBdryInInterval G s (s + s) minBdry (allBitLists G.numVerts) = true)
    (hGap : initWidth (tseitinCNF G charge) + d ≤ minBdry) :
    muTseitin G charge emptyClause = G.numVerts ∧
    (∃ lines : List (Clause × ResStep),
      validRefutation (tseitinCNF G charge) lines = true) ∧
    (∃ T : ResTree,
      validTree (tseitinCNF G charge) T = true ∧ T.conclusion = emptyClause) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation (tseitinCNF G charge) lines = true →
      minBdry ≤ dagWidth lines) ∧
    (∀ T : ResTree,
      validTree (tseitinCNF G charge) T = true → T.conclusion = emptyClause →
      minBdry ≤ treeWidth T ∧ 2 ^ d ≤ treeLeaves T) := by
  sorry

/-- Theorem 10 (Odd-Charge `K_4` Width `≥ 4` & Tree-Resolution Lower Bound):
    On 3-regular `K_4` (`initWidth = 3`, `|∂U| ≥ 4` on `1 < |U| ≤ 2`), `k4OddTseitinCNF` admits
    valid DAG and tree refutations (non-vacuity), every DAG refutation has `4 ≤ dagWidth`, and
    every tree refutation `T` has `4 ≤ treeWidth T` and `4 ≤ treeLeaves T`
    (`2 ^ 1 ≤ treeLeaves T` and `2 ^ 2 ≤ treeLeaves T`). -/
theorem k4_odd_tseitin_width_ge_4_and_tree_lower_bound :
    initWidth k4OddTseitinCNF = 3 ∧
    checkBdryInInterval k4Graph 1 2 4 (allBitLists 4) = true ∧
    (∃ lines : List (Clause × ResStep),
      validRefutation k4OddTseitinCNF lines = true) ∧
    (∃ T : ResTree,
      validTree k4OddTseitinCNF T = true ∧ T.conclusion = emptyClause) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation k4OddTseitinCNF lines = true → 4 ≤ dagWidth lines) ∧
    (∀ T : ResTree,
      validTree k4OddTseitinCNF T = true → T.conclusion = emptyClause →
      4 ≤ treeWidth T ∧ 2 ^ 1 ≤ treeLeaves T ∧ 4 ≤ treeLeaves T) := by
  sorry

/-- Theorem 11 (3-Regular Petersen Cubic Expander `Pet_10` Strict Width Growth `5 > 4 > 3` & Tree Bound):
    On 3-regular Petersen graph (`10` vertices, `15` edges, constant input width `initWidth = 3`),
    `petersenOddTseitinCNF` admits valid DAG and tree refutations (non-vacuity), and every vertex
    subset in `2 < |U| ≤ 4` has cut expansion `|∂U| ≥ 5`, forcing `5 ≤ dagWidth` (`d = 2` above
    `initWidth = 3`) and `2 ^ 2 ≤ treeLeaves T` (`8 ≤ treeLeaves T` sharpened) for every tree
    refutation `T`. -/
theorem petersen_cubic_expander_width_ge_5_and_tree_lower_bound :
    initWidth petersenOddTseitinCNF = 3 ∧
    checkBdryInInterval petersenGraph 2 4 5 (allBitLists 10) = true ∧
    muTseitin petersenGraph oddZeroCharge emptyClause = 10 ∧
    (∃ lines : List (Clause × ResStep),
      validRefutation petersenOddTseitinCNF lines = true) ∧
    (∃ T : ResTree,
      validTree petersenOddTseitinCNF T = true ∧ T.conclusion = emptyClause) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation petersenOddTseitinCNF lines = true → 5 ≤ dagWidth lines) ∧
    (∀ T : ResTree,
      validTree petersenOddTseitinCNF T = true → T.conclusion = emptyClause →
      5 ≤ treeWidth T ∧ 2 ^ 2 ≤ treeLeaves T ∧ 8 ≤ treeLeaves T) := by
  sorry

/-- Theorem 12 (High-Expansion Odd-Charge `K_6` Cut Expansion `≥ 8` & Exponential Tree Bound `≥ 2^3`):
    On 5-regular `K_6` (`6` vertices, `15` edges, `initWidth = 5`), `k6OddTseitinCNF` admits valid
    DAG and tree refutations (non-vacuity), and every vertex subset in `2 < |U| ≤ 4` satisfies
    `|∂U| ≥ 8`, forcing `8 ≤ dagWidth` (`d = 3`) and `2 ^ 3 ≤ treeLeaves T` (`8 ≤ treeLeaves T`
    and `16 ≤ treeLeaves T` sharpened) for every tree refutation `T`. -/
theorem k6_odd_tseitin_cut_expansion_8_and_tree_size_ge_8 :
    initWidth k6OddTseitinCNF = 5 ∧
    checkBdryInInterval k6Graph 2 4 8 (allBitLists 6) = true ∧
    muTseitin k6Graph oddZeroCharge emptyClause = 6 ∧
    (∃ lines : List (Clause × ResStep),
      validRefutation k6OddTseitinCNF lines = true) ∧
    (∃ T : ResTree,
      validTree k6OddTseitinCNF T = true ∧ T.conclusion = emptyClause) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation k6OddTseitinCNF lines = true → 8 ≤ dagWidth lines) ∧
    (∀ T : ResTree,
      validTree k6OddTseitinCNF T = true → T.conclusion = emptyClause →
      8 ≤ treeWidth T ∧ 2 ^ 3 ≤ treeLeaves T ∧ 16 ≤ treeLeaves T) := by
  sorry

/-- Theorem 13 (Disconnected-Graph Boundary Falsifier on `K_3 ⊔ K_3`):
    On 6-vertex disconnected `K_3 ⊔ K_3` with odd total charge, `|U| = 3` (`2 < |U| ≤ 4`) has
    `boundarySize = 0` (`checkBdryInInterval ... 2 4 1 = false`), `muTseitin = 3 < 6`, and the
    explicit 6-leaf tree `k3DisjointTreeRefutation` refutes `tseitinCNF` in `treeWidth = 2 = initWidth`. -/
theorem falsifier_disconnected_k3_disjoint_collapses_expansion_and_tree_bound :
    k3DisjointGraph.numVerts = 6 ∧
    totalChargeParity k3DisjointGraph oddZeroCharge = true ∧
    boundarySize k3DisjointGraph k3FirstComponent = 0 ∧
    checkBdryInInterval k3DisjointGraph 2 4 1 (allBitLists 6) = false ∧
    muTseitin k3DisjointGraph oddZeroCharge emptyClause = 3 ∧
    validTree (tseitinCNF k3DisjointGraph oddZeroCharge) k3DisjointTreeRefutation = true ∧
    k3DisjointTreeRefutation.conclusion = emptyClause ∧
    treeWidth k3DisjointTreeRefutation = 2 ∧
    treeLeaves k3DisjointTreeRefutation = 6 := by
  sorry

/-- Theorem 14 (Even-Charge Satisfiability Falsifier on `K_6` & `Petersen_10`):
    Flipping a second vertex charge to even total parity makes both `K_6` and `Petersen_10`
    Tseitin CNFs satisfiable (`evalCNF = true`), blocking every candidate DAG or tree refutation. -/
theorem falsifier_even_charge_k6_and_petersen_satisfiable_no_refutation :
    totalChargeParity k6Graph k6EvenCharge = false ∧
    evalCNF (tseitinCNF k6Graph k6EvenCharge) k6EvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF k6Graph k6EvenCharge) T emptyClause = false) ∧
    totalChargeParity petersenGraph petersenEvenCharge = false ∧
    evalCNF (tseitinCNF petersenGraph petersenEvenCharge) petersenEvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF petersenGraph petersenEvenCharge) T emptyClause = false) := by
  sorry

end BSWSizeWidthAndTrees
