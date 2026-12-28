/-
  Solution.lean — Worker 20B (`w20b_formal_bsw_size_width_and_trees`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Proofs.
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
-- SECTION A: Foundational Helpers, `clauseVars`, `width`, and Subsumption
-- ============================================================================

private theorem beq_iff_eq_nat (x y : Nat) : (x == y) = true ↔ x = y :=
  beq_iff_eq

private theorem beq_false_iff_ne_nat (x y : Nat) : (x == y) = false ↔ x ≠ y :=
  beq_eq_false_iff_ne

private theorem beq_iff_eq_bool (x y : Bool) : (x == y) = true ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem nat_ble_iff_le : ∀ (a b : Nat), Nat.ble a b = true ↔ a ≤ b
  | 0, _ => Iff.intro (fun _ => Nat.zero_le _) (fun _ => rfl)
  | _ + 1, 0 => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | a + 1, b + 1 =>
    Iff.intro
      (fun h => Nat.succ_le_succ ((nat_ble_iff_le a b).1 h))
      (fun h => (nat_ble_iff_le a b).2 (Nat.le_of_succ_le_succ h))

private theorem nat_blt_iff_lt (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  nat_ble_iff_le (a + 1) b

private theorem nat_le_or_gt : ∀ (a b : Nat), a ≤ b ∨ b < a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_lt_succ _)
  | a + 1, b + 1 =>
    match nat_le_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_lt_succ h)

private theorem nat_beq_succ_succ : ∀ (a b : Nat), (a + 1 == b + 1) = (a == b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => nat_beq_succ_succ a b

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  cases h1 : (a == b) with
  | true =>
    have hEq : a = b := (beq_iff_eq_nat a b).1 h1
    rw [hEq, beq_self_eq_true]
  | false =>
    have hNe : a ≠ b := (beq_false_iff_ne_nat a b).1 h1
    exact ((beq_false_iff_ne_nat b a).2 (Ne.symm hNe)).symm

private def eraseFirstNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseFirstNat x ys

private theorem eraseFirstNat_len_succ (x : Nat) :
    ∀ (ys : List Nat), natInList x ys = true → (eraseFirstNat x ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [natInList, Bool.or_eq_true] at h
    dsimp only [eraseFirstNat]
    cases hxy : (x == y) with
    | true =>
      simp only [↓reduceIte, List.length_cons]
    | false =>
      cases h with
      | inl hEq => rw [hxy] at hEq; nomatch hEq
      | inr hTl =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [eraseFirstNat_len_succ x ys hTl]

private theorem natInList_eraseFirstNat (z x : Nat) (hzx : z ≠ x) :
    ∀ (ys : List Nat), natInList z ys = true → natInList z (eraseFirstNat x ys) = true
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [natInList, Bool.or_eq_true] at h
    dsimp only [eraseFirstNat]
    cases hxy : (x == y) with
    | true =>
      simp only [↓reduceIte]
      have hEqXY : x = y := (beq_iff_eq_nat x y).1 hxy
      cases h with
      | inl hzy =>
        have hEqZY : z = y := (beq_iff_eq_nat z y).1 hzy
        exact False.elim (hzx (hEqZY.trans hEqXY.symm))
      | inr hTl => exact hTl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natInList, Bool.or_eq_true]
      cases h with
      | inl hzy => exact Or.inl hzy
      | inr hTl => exact Or.inr (natInList_eraseFirstNat z x hzx ys hTl)

private theorem noDup_subset_length_le :
    ∀ (xs ys : List Nat),
      listNoDup xs = true →
      (∀ u, natInList u xs = true → natInList u ys = true) →
      xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hNoDup, hSub => by
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
    have hxInYs : natInList x ys = true := by
      apply hSub x
      simp [natInList]
    have hSubRest : ∀ u, natInList u xs = true → natInList u (eraseFirstNat x ys) = true := by
      intro u huInXs
      have huxNe : u ≠ x := by
        intro hEq
        rw [hEq, hNoDup.1] at huInXs
        nomatch huInXs
      have huInYs : natInList u ys = true := by
        apply hSub u
        simp only [natInList, huInXs, Bool.or_true]
      exact natInList_eraseFirstNat u x huxNe ys huInYs
    have hIH := noDup_subset_length_le xs (eraseFirstNat x ys) hNoDup.2 hSubRest
    have hSucc := Nat.add_le_add_right hIH 1
    rw [eraseFirstNat_len_succ x ys hxInYs] at hSucc
    exact hSucc

private theorem varInClause_cons (v : Nat) (b : Bool) (rest : Clause) (u : Nat) :
    varInClause u ((v, b) :: rest) = ((u == v) || varInClause u rest) := by
  simp only [varInClause, hasLit, nat_beq_comm v u]
  cases (u == v) <;> cases b <;> cases hasLit u true rest <;> cases hasLit u false rest <;> rfl

private theorem natInList_clauseVars :
    ∀ (c : Clause) (u : Nat), natInList u (clauseVars c) = varInClause u c
  | [], _ => rfl
  | (v, b) :: rest, u => by
    rw [varInClause_cons]
    dsimp only [clauseVars]
    cases hIn : natInList v (clauseVars rest) with
    | true =>
      simp only [↓reduceIte, natInList_clauseVars rest u]
      have hvIn : varInClause v rest = true := by
        rw [← natInList_clauseVars rest v]; exact hIn
      cases huv : (u == v) with
      | false => rfl
      | true =>
        have hEq : u = v := (beq_iff_eq_nat u v).1 huv
        rw [hEq, hvIn]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natInList, natInList_clauseVars rest u]

private theorem listNoDup_clauseVars :
    ∀ (c : Clause), listNoDup (clauseVars c) = true
  | [] => rfl
  | (v, _) :: rest => by
    dsimp only [clauseVars]
    cases hIn : natInList v (clauseVars rest) with
    | true =>
      simp only [↓reduceIte]
      exact listNoDup_clauseVars rest
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, listNoDup, hIn, Bool.not_false, Bool.true_and]
      exact listNoDup_clauseVars rest

private theorem width_le_of_var_imp (c1 c2 : Clause)
    (hImp : ∀ u, varInClause u c1 = true → varInClause u c2 = true) :
    width c1 ≤ width c2 := by
  apply noDup_subset_length_le (clauseVars c1) (clauseVars c2) (listNoDup_clauseVars c1)
  intro u hu
  rw [natInList_clauseVars] at hu ⊢
  exact hImp u hu

private theorem width_eq_of_var_eq (c1 c2 : Clause)
    (hEq : ∀ u, varInClause u c1 = varInClause u c2) :
    width c1 = width c2 :=
  Nat.le_antisymm
    (width_le_of_var_imp c1 c2 (fun u h => by rw [← hEq u]; exact h))
    (width_le_of_var_imp c2 c1 (fun u h => by rw [hEq u]; exact h))

private theorem hasLit_append (u : Nat) (pol : Bool) :
    ∀ (c1 c2 : Clause), hasLit u pol (c1 ++ c2) = (hasLit u pol c1 || hasLit u pol c2)
  | [], _ => rfl
  | (w, b) :: rest, c2 => by
    simp only [List.cons_append, hasLit, hasLit_append u pol rest c2, Bool.or_assoc]

private theorem varInClause_append (u : Nat) (c1 c2 : Clause) :
    varInClause u (c1 ++ c2) = (varInClause u c1 || varInClause u c2) := by
  simp only [varInClause, hasLit_append]
  cases hasLit u true c1 <;> cases hasLit u true c2 <;>
    cases hasLit u false c1 <;> cases hasLit u false c2 <;> rfl

private theorem clauseSubsumes_hasLit :
    ∀ (d c : Clause) (v : Nat) (pol : Bool),
      clauseSubsumes d c = true → hasLit v pol d = true → hasLit v pol c = true
  | [], _, _, _, _, hHas => nomatch hHas
  | (u, b) :: rest, c, v, pol, hSub, hHas => by
    simp only [clauseSubsumes, Bool.and_eq_true] at hSub
    simp only [hasLit, Bool.or_eq_true, Bool.and_eq_true] at hHas
    cases hHas with
    | inl hHead =>
      have hu : u = v := (beq_iff_eq_nat u v).1 hHead.1
      have hb : b = pol := (beq_iff_eq_bool b pol).1 hHead.2
      rw [← hu, ← hb]
      exact hSub.1
    | inr hTl =>
      exact clauseSubsumes_hasLit rest c v pol hSub.2 hTl

private theorem clauseSubsumes_of_forall :
    ∀ (d c : Clause),
      (∀ v pol, hasLit v pol d = true → hasLit v pol c = true) →
      clauseSubsumes d c = true
  | [], _, _ => rfl
  | (u, b) :: rest, c, hAll => by
    simp only [clauseSubsumes, Bool.and_eq_true]
    have hHead : hasLit u b ((u, b) :: rest) = true := by simp [hasLit]
    refine ⟨hAll u b hHead, clauseSubsumes_of_forall rest c ?_⟩
    intro v pol hTl
    apply hAll v pol
    simp only [hasLit, hTl, Bool.or_true]

private theorem clauseSubsumes_refl (c : Clause) : clauseSubsumes c c = true :=
  clauseSubsumes_of_forall c c (fun _ _ h => h)

private theorem clauseSubsumes_trans (c1 c2 c3 : Clause)
    (h12 : clauseSubsumes c1 c2 = true)
    (h23 : clauseSubsumes c2 c3 = true) :
    clauseSubsumes c1 c3 = true :=
  clauseSubsumes_of_forall c1 c3 (fun v pol h1 =>
    clauseSubsumes_hasLit c2 c3 v pol h23 (clauseSubsumes_hasLit c1 c2 v pol h12 h1))

private theorem clauseSubsumes_width_le (d c : Clause) (hSub : clauseSubsumes d c = true) :
    width d ≤ width c := by
  apply width_le_of_var_imp d c
  intro u hu
  simp only [varInClause, Bool.or_eq_true] at hu ⊢
  cases hu with
  | inl ht => exact Or.inl (clauseSubsumes_hasLit d c u true hSub ht)
  | inr hf => exact Or.inr (clauseSubsumes_hasLit d c u false hSub hf)

private theorem hasLit_filterOutVar_iff (v u : Nat) (pol : Bool) :
    ∀ (c : Clause),
      hasLit u pol (filterOutVar v c) = true ↔ (u ≠ v ∧ hasLit u pol c = true)
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h.2)
  | (w, b) :: rest => by
    dsimp only [filterOutVar]
    cases hwv : (w == v) with
    | true =>
      have hEqWV : w = v := (beq_iff_eq_nat w v).1 hwv
      simp only [↓reduceIte, hasLit_filterOutVar_iff v u pol rest]
      constructor
      · intro ⟨hNe, hTl⟩
        refine ⟨hNe, ?_⟩
        simp only [hasLit, hTl, Bool.or_true]
      · intro ⟨hNe, hCons⟩
        refine ⟨hNe, ?_⟩
        simp only [hasLit, Bool.or_eq_true, Bool.and_eq_true] at hCons
        cases hCons with
        | inl hHead =>
          have hEqWU : w = u := (beq_iff_eq_nat w u).1 hHead.1
          exact False.elim (hNe (hEqWU.symm.trans hEqWV))
        | inr hTl => exact hTl
    | false =>
      have hNeWV : w ≠ v := (beq_false_iff_ne_nat w v).1 hwv
      simp only [Bool.false_eq_true, ↓reduceIte, hasLit, Bool.or_eq_true, Bool.and_eq_true,
        hasLit_filterOutVar_iff v u pol rest]
      constructor
      · intro h
        cases h with
        | inl hHead =>
          have hEqWU : w = u := (beq_iff_eq_nat w u).1 hHead.1
          exact ⟨fun hEqUV => hNeWV (hEqWU.trans hEqUV), Or.inl hHead⟩
        | inr hTl =>
          exact ⟨hTl.1, Or.inr hTl.2⟩
      · intro ⟨hNe, hOr⟩
        cases hOr with
        | inl hHead => exact Or.inl hHead
        | inr hTl => exact Or.inr ⟨hNe, hTl⟩

private theorem varInClause_filterOutVar_false (v : Nat) (c : Clause) :
    varInClause v (filterOutVar v c) = false := by
  cases h : varInClause v (filterOutVar v c) with
  | false => rfl
  | true =>
    simp only [varInClause, Bool.or_eq_true] at h
    cases h with
    | inl ht => exact False.elim (((hasLit_filterOutVar_iff v v true c).1 ht).1 rfl)
    | inr hf => exact False.elim (((hasLit_filterOutVar_iff v v false c).1 hf).1 rfl)

private theorem filterOutVar_noop (v : Nat) :
    ∀ (c : Clause), varInClause v c = false → filterOutVar v c = c
  | [], _ => rfl
  | (u, b) :: rest, hNo => by
    rw [varInClause_cons, Bool.or_eq_false_iff] at hNo
    rw [nat_beq_comm] at hNo
    simp only [filterOutVar, hNo.1, Bool.false_eq_true, ↓reduceIte]
    rw [filterOutVar_noop v rest hNo.2]

private theorem width_filterOutVar_le (v : Nat) (c : Clause) :
    width (filterOutVar v c) ≤ width c := by
  apply width_le_of_var_imp
  intro u hu
  simp only [varInClause, Bool.or_eq_true] at hu ⊢
  cases hu with
  | inl ht => exact Or.inl (((hasLit_filterOutVar_iff v u true c).1 ht).2)
  | inr hf => exact Or.inr (((hasLit_filterOutVar_iff v u false c).1 hf).2)

private theorem clauseSubsumes_filterOutVar (v : Nat) (d c : Clause)
    (hSub : clauseSubsumes d c = true) :
    clauseSubsumes (filterOutVar v d) (filterOutVar v c) = true := by
  apply clauseSubsumes_of_forall
  intro u pol hIn
  obtain ⟨hNe, hInD⟩ := (hasLit_filterOutVar_iff v u pol d).1 hIn
  exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNe, clauseSubsumes_hasLit d c u pol hSub hInD⟩

private theorem width_append_single_le (c : Clause) (v : Nat) (b : Bool) :
    width (c ++ [(v, b)]) ≤ width c + 1 := by
  have hLe : (clauseVars (c ++ [(v, b)])).length ≤ (v :: clauseVars c).length := by
    apply noDup_subset_length_le (clauseVars (c ++ [(v, b)])) (v :: clauseVars c)
      (listNoDup_clauseVars (c ++ [(v, b)]))
    intro u hu
    rw [natInList_clauseVars, varInClause_append, Bool.or_eq_true] at hu
    simp only [natInList, natInList_clauseVars, Bool.or_eq_true]
    cases hu with
    | inl hC => exact Or.inr hC
    | inr hSingle =>
      rw [varInClause_cons] at hSingle
      simp only [varInClause, hasLit, Bool.or_false] at hSingle
      exact Or.inl hSingle
  exact hLe

private theorem initWidth_mem_le :
    ∀ (F : CNF) (c : Clause), c ∈ F → width c ≤ initWidth F
  | [], _, h => nomatch h
  | hd :: tl, c, h => by
    simp only [initWidth]
    cases h with
    | head => exact Nat.le_max_left (width hd) (initWidth tl)
    | tail _ hTl =>
      exact Nat.le_trans (initWidth_mem_le tl c hTl) (Nat.le_max_right (width hd) (initWidth tl))

private theorem initWidth_restrictCNF_le (v : Nat) (val : Bool) :
    ∀ (F : CNF), initWidth (restrictCNF v val F) ≤ initWidth F
  | [] => Nat.le_refl 0
  | c :: cs => by
    simp only [restrictCNF, restrictClause, initWidth]
    cases hasLit v val c with
    | true =>
      simp only [↓reduceIte]
      exact Nat.le_trans (initWidth_restrictCNF_le v val cs)
        (Nat.le_max_right (width c) (initWidth cs))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, initWidth, Nat.max_le]
      exact ⟨Nat.le_trans (width_filterOutVar_le v c) (Nat.le_max_left _ _),
        Nat.le_trans (initWidth_restrictCNF_le v val cs) (Nat.le_max_right _ _)⟩

private def belowVarList (c : Clause) : Nat → List Nat
  | 0 => []
  | k + 1 => if varInClause k c then k :: belowVarList c k else belowVarList c k

private theorem belowVarList_length (c : Clause) :
    ∀ (k : Nat), (belowVarList c k).length = countVarsBelow k c
  | 0 => rfl
  | k + 1 => by
    simp only [belowVarList, countVarsBelow]
    cases varInClause k c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact belowVarList_length c k
    | true =>
      simp only [↓reduceIte, List.length_cons, belowVarList_length c k, Nat.add_comm]

private theorem natInList_belowVarList (c : Clause) :
    ∀ (k u : Nat),
      natInList u (belowVarList c k) = true ↔ (u < k ∧ varInClause u c = true)
  | 0, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)
  | k + 1, u => by
    dsimp only [belowVarList]
    cases hVarK : varInClause k c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natInList_belowVarList c k u]
      constructor
      · intro ⟨hLt, hIn⟩
        exact ⟨Nat.lt_succ_of_lt hLt, hIn⟩
      · intro ⟨hLtSucc, hIn⟩
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLtSucc) with
        | inl hEq => rw [hEq, hVarK] at hIn; nomatch hIn
        | inr hLt => exact ⟨hLt, hIn⟩
    | true =>
      simp only [↓reduceIte, natInList, Bool.or_eq_true, natInList_belowVarList c k u]
      constructor
      · intro h
        cases h with
        | inl hEqB =>
          have hEq : u = k := (beq_iff_eq_nat u k).1 hEqB
          rw [hEq]
          exact ⟨Nat.lt_succ_self k, hVarK⟩
        | inr hPrev =>
          exact ⟨Nat.lt_succ_of_lt hPrev.1, hPrev.2⟩
      · intro ⟨hLtSucc, hIn⟩
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLtSucc) with
        | inl hEq => exact Or.inl ((beq_iff_eq_nat u k).2 hEq)
        | inr hLt => exact Or.inr ⟨hLt, hIn⟩

private theorem listNoDup_belowVarList (c : Clause) :
    ∀ (k : Nat), listNoDup (belowVarList c k) = true
  | 0 => rfl
  | k + 1 => by
    dsimp only [belowVarList]
    cases varInClause k c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact listNoDup_belowVarList c k
    | true =>
      simp only [↓reduceIte, listNoDup, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, listNoDup_belowVarList c k⟩
      cases hIn : natInList k (belowVarList c k) with
      | false => rfl
      | true =>
        have hLt := ((natInList_belowVarList c k k).1 hIn).1
        exact False.elim (Nat.lt_irrefl k hLt)

private theorem countVarsBelow_le_width (k : Nat) (c : Clause) :
    countVarsBelow k c ≤ width c := by
  rw [← belowVarList_length c k]
  apply noDup_subset_length_le (belowVarList c k) (clauseVars c) (listNoDup_belowVarList c k)
  intro u hu
  rw [natInList_clauseVars]
  exact ((natInList_belowVarList c k u).1 hu).2

private theorem varInClause_lt_of_clauseVarsBelow (nVars : Nat) :
    ∀ (c : Clause) (u : Nat),
      clauseVarsBelow nVars c = true → varInClause u c = true → u < nVars
  | [], _, _, h => nomatch h
  | (v, b) :: rest, u, hBelow, hIn => by
    simp only [clauseVarsBelow, Bool.and_eq_true] at hBelow
    rw [varInClause_cons, Bool.or_eq_true] at hIn
    cases hIn with
    | inl hEqB =>
      rw [(beq_iff_eq_nat u v).1 hEqB]
      exact (nat_blt_iff_lt v nVars).1 hBelow.1
    | inr hTl =>
      exact varInClause_lt_of_clauseVarsBelow nVars rest u hBelow.2 hTl

private theorem width_eq_countVarsBelow (nVars : Nat) (c : Clause)
    (hBelow : clauseVarsBelow nVars c = true) :
    width c = countVarsBelow nVars c := by
  apply Nat.le_antisymm _ (countVarsBelow_le_width nVars c)
  rw [← belowVarList_length c nVars]
  apply noDup_subset_length_le (clauseVars c) (belowVarList c nVars) (listNoDup_clauseVars c)
  intro u hu
  rw [natInList_clauseVars] at hu
  exact (natInList_belowVarList c nVars u).2
    ⟨varInClause_lt_of_clauseVarsBelow nVars c u hBelow hu, hu⟩

-- ============================================================================
-- SECTION B: Soundness of `ResTree` & DAGs (Theorem 1) & Width Equivalence (Theorem 2)
-- ============================================================================

private theorem nthClause_mem : ∀ (cs : List Clause) (idx : Nat) (c : Clause),
    nthClause cs idx = some c → c ∈ cs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by
    injection h with hEq
    rw [← hEq]
    exact List.Mem.head _
  | _ :: tl, k + 1, c, h =>
    List.Mem.tail _ (nthClause_mem tl k c h)

private theorem evalCNF_mem : ∀ (F : CNF) (a : Nat → Bool) (c : Clause),
    evalCNF F a = true → c ∈ F → evalClause c a = true
  | [], _, _, _, hMem => nomatch hMem
  | _ :: tl, a, c, hSat, hMem => by
    simp only [evalCNF, Bool.and_eq_true] at hSat
    cases hMem with
    | head => exact hSat.1
    | tail _ hTail => exact evalCNF_mem tl a c hSat.2 hTail

private theorem hasLit_eval_true : ∀ (c : Clause) (v : Nat) (pol : Bool) (a : Nat → Bool),
    hasLit v pol c = true → a v = pol → evalClause c a = true
  | [], _, _, _, hHas, _ => nomatch hHas
  | (u, b) :: rest, v, pol, a, hHas, hVal => by
    simp only [hasLit, Bool.or_eq_true, Bool.and_eq_true] at hHas
    simp only [evalClause, evalLiteral, Bool.or_eq_true]
    cases hHas with
    | inl hHead =>
      have hu : u = v := (beq_iff_eq_nat u v).1 hHead.1
      have hb : b = pol := (beq_iff_eq_bool b pol).1 hHead.2
      left
      rw [hu, hb, hVal]
      exact (beq_iff_eq_bool pol pol).2 rfl
    | inr hRest =>
      right
      exact hasLit_eval_true rest v pol a hRest hVal

private theorem subsetLitsExcept_eval :
    ∀ (src dst : Clause) (p : Nat) (pol : Bool) (a : Nat → Bool),
      subsetLitsExcept p pol src dst = true →
      evalClause src a = true →
      a p ≠ pol →
      evalClause dst a = true
  | [], _, _, _, _, _, hEval, _ => nomatch hEval
  | (v, b) :: rest, dst, p, pol, a, hSub, hEval, hNe => by
    simp only [subsetLitsExcept, Bool.and_eq_true, Bool.or_eq_true] at hSub
    simp only [evalClause, evalLiteral, Bool.or_eq_true] at hEval
    cases hEval with
    | inl hHead =>
      have hvb : a v = b := (beq_iff_eq_bool (a v) b).1 hHead
      cases hSub.1 with
      | inl hSkip =>
        have hv : v = p := (beq_iff_eq_nat v p).1 hSkip.1
        have hb : b = pol := (beq_iff_eq_bool b pol).1 hSkip.2
        rw [hv, hb] at hvb
        exact False.elim (hNe hvb)
      | inr hInDst =>
        exact hasLit_eval_true dst v b a hInDst hvb
    | inr hTail =>
      exact subsetLitsExcept_eval rest dst p pol a hSub.2 hTail hNe

private theorem isResolvent_sound (pivot : Nat) (cL cR c : Clause) (a : Nat → Bool)
    (hRes : isResolvent pivot cL cR c = true)
    (hL : evalClause cL a = true)
    (hR : evalClause cR a = true) :
    evalClause c a = true := by
  simp only [isResolvent, Bool.and_eq_true] at hRes
  cases hPiv : a pivot with
  | false =>
    apply subsetLitsExcept_eval cL c pivot true a hRes.1.1.2 hL
    rw [hPiv]; decide
  | true =>
    apply subsetLitsExcept_eval cR c pivot false a hRes.1.2 hR
    rw [hPiv]; decide

private theorem validTree_sound (F : CNF) (a : Nat → Bool) (hSat : evalCNF F a = true) :
    ∀ (T : ResTree), validTree F T = true → evalClause T.conclusion a = true
  | .leaf idx c, hVal => by
    simp only [validTree] at hVal
    cases hNth : nthClause F idx with
    | none => rw [hNth] at hVal; nomatch hVal
    | some axC =>
      rw [hNth] at hVal
      have hcEq : c = axC := beq_iff_eq.1 hVal
      dsimp only [ResTree.conclusion]
      rw [hcEq]
      exact evalCNF_mem F a axC hSat (nthClause_mem F idx axC hNth)
  | .node pivot c left right, hVal => by
    simp only [validTree, Bool.and_eq_true] at hVal
    exact isResolvent_sound pivot left.conclusion right.conclusion c a hVal.2
      (validTree_sound F a hSat left hVal.1.1)
      (validTree_sound F a hSat right hVal.1.2)

private theorem clauseSubsumes_eval :
    ∀ (d c : Clause) (a : Nat → Bool),
      clauseSubsumes d c = true → evalClause d a = true → evalClause c a = true
  | [], _, _, _, hEval => nomatch hEval
  | (v, b) :: rest, c, a, hSub, hEval => by
    simp only [clauseSubsumes, Bool.and_eq_true] at hSub
    simp only [evalClause, evalLiteral, Bool.or_eq_true] at hEval
    cases hEval with
    | inl hHead =>
      exact hasLit_eval_true c v b a hSub.1 ((beq_iff_eq_bool (a v) b).1 hHead)
    | inr hTl =>
      exact clauseSubsumes_eval rest c a hSub.2 hTl

private theorem clauseSubsumes_empty_eq :
    ∀ (d : Clause), clauseSubsumes d emptyClause = true → d = emptyClause
  | [], _ => rfl
  | _ :: _, h => nomatch h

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
  have hSound : ∀ (C : Clause) (a : Nat → Bool),
      treeDerives F T C = true → evalCNF F a = true → evalClause C a = true := by
    intro C a hDer hSat
    simp only [treeDerives, Bool.and_eq_true] at hDer
    exact clauseSubsumes_eval T.conclusion C a hDer.2 (validTree_sound F a hSat T hDer.1)
  refine ⟨hSound, ?_⟩
  intro hDerBot
  simp only [treeDerives, Bool.and_eq_true] at hDerBot
  refine ⟨clauseSubsumes_empty_eq T.conclusion hDerBot.2, ?_⟩
  intro a
  cases hSat : evalCNF F a with
  | false => rfl
  | true =>
    have hBot : evalClause emptyClause a = true :=
      hSound emptyClause a (by simp [treeDerives, hDerBot.1, hDerBot.2]) hSat
    nomatch hBot

-- Helpers for Theorem 2 (`treeToLines` and `buildTreesFromLines`):

private theorem clausesOf_length : ∀ (xs : List (Clause × ResStep)),
    (clausesOf xs).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (clausesOf_length rest)

private theorem clausesOf_append : ∀ (xs ys : List (Clause × ResStep)),
    clausesOf (xs ++ ys) = clausesOf xs ++ clausesOf ys
  | [], _ => rfl
  | (c, _) :: rest, ys => congrArg (List.cons c) (clausesOf_append rest ys)

private theorem nthClause_append_left : ∀ (xs ys : List Clause) (i : Nat) (c : Clause),
    nthClause xs i = some c → nthClause (xs ++ ys) i = some c
  | [], _, _, _, h => nomatch h
  | _ :: _, _, 0, _, h => h
  | _ :: rest, ys, k + 1, c, h => nthClause_append_left rest ys k c h

private theorem nthClause_append_exact : ∀ (xs ys : List Clause) (c : Clause),
    nthClause (xs ++ (c :: ys)) xs.length = some c
  | [], _, _ => rfl
  | _ :: rest, ys, c => nthClause_append_exact rest ys c

private theorem validLinesAux_append (F : CNF) :
    ∀ (xs ys : List (Clause × ResStep)) (derived : List Clause),
      validLinesAux F derived (xs ++ ys) =
        (validLinesAux F derived xs && validLinesAux F (derived ++ clausesOf xs) ys)
  | [], ys, derived => by simp [validLinesAux, clausesOf]
  | (c, step) :: rest, ys, derived => by
    simp only [List.cons_append, validLinesAux, clausesOf,
      validLinesAux_append F rest ys (derived ++ [c]), Bool.and_assoc]
    have hAssoc : (derived ++ [c]) ++ clausesOf rest = derived ++ (c :: clausesOf rest) := by
      rw [List.append_assoc]; rfl
    rw [hAssoc]

private theorem dagWidth_append :
    ∀ (xs ys : List (Clause × ResStep)),
      dagWidth (xs ++ ys) = Nat.max (dagWidth xs) (dagWidth ys)
  | [], ys => by simp [dagWidth]
  | (c, _) :: rest, ys => by
    simp only [List.cons_append, dagWidth, dagWidth_append rest ys, Nat.max_assoc]

private theorem endsWithEmpty_append_right :
    ∀ (xs ys : List (Clause × ResStep)),
      ys ≠ [] → endsWithEmpty (xs ++ ys) = endsWithEmpty ys
  | [], _, _ => rfl
  | [_], _ :: _, _ => rfl
  | _ :: x2 :: xs, ys, hNe => endsWithEmpty_append_right (x2 :: xs) ys hNe

private theorem treeToLinesAux_correct (F : CNF) :
    ∀ (T : ResTree) (derived : List Clause),
      validTree F T = true →
      let res := treeToLinesAux T derived.length
      validLinesAux F derived res.1 = true ∧
      dagWidth res.1 = treeWidth T ∧
      nthClause (derived ++ clausesOf res.1) res.2 = some T.conclusion ∧
      (∀ idx c, nthClause derived idx = some c →
        nthClause (derived ++ clausesOf res.1) idx = some c) ∧
      (T.conclusion = emptyClause → endsWithEmpty res.1 = true)
  | .leaf idx c, derived, hVal => by
    simp only [treeToLinesAux, validTree] at hVal ⊢
    have hStep : validStep F derived c (.ax idx) = true := by
      dsimp only [validStep]; exact hVal
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [validLinesAux, hStep, Bool.and_self]
    · simp only [dagWidth, treeWidth, Nat.max_zero]
    · dsimp only [clausesOf, ResTree.conclusion]
      exact nthClause_append_exact derived [] c
    · intro i d hOld
      exact nthClause_append_left derived [c] i d hOld
    · intro hcBot
      dsimp only [ResTree.conclusion] at hcBot
      simp only [endsWithEmpty, hcBot, emptyClause, beq_self_eq_true]
  | .node pivot c left right, derived, hVal => by
    simp only [validTree, Bool.and_eq_true] at hVal
    obtain ⟨hLVal, hLW, hLNth, hLPres, _⟩ :=
      treeToLinesAux_correct F left derived hVal.1.1
    let lRes := treeToLinesAux left derived.length
    let derived1 := derived ++ clausesOf lRes.1
    have hLen1 : derived1.length = derived.length + lRes.1.length := by
      simp only [derived1, List.length_append, clausesOf_length]
    obtain ⟨hRVal, hRW, hRNth, hRPres, _⟩ :=
      treeToLinesAux_correct F right derived1 hVal.1.2
    rw [hLen1] at hRVal hRW hRNth hRPres
    let rRes := treeToLinesAux right (derived.length + lRes.1.length)
    let derived2 := derived1 ++ clausesOf rRes.1
    have hLNth2 : nthClause derived2 lRes.2 = some left.conclusion :=
      hRPres lRes.2 left.conclusion hLNth
    have hLen2 : derived2.length = (derived.length + lRes.1.length) + rRes.1.length := by
      simp only [derived2, List.length_append, hLen1, clausesOf_length]
    have hStep : validStep F derived2 c (.res pivot lRes.2 rRes.2) = true := by
      dsimp only [validStep]
      rw [hLNth2, hRNth]
      exact hVal.2
    have hAssocClauses :
        derived ++ clausesOf ((lRes.1 ++ rRes.1) ++ [(c, .res pivot lRes.2 rRes.2)]) =
        derived2 ++ [c] := by
      simp only [derived2, derived1, clausesOf_append, clausesOf, List.append_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [treeToLinesAux]
      rw [validLinesAux_append, validLinesAux_append]
      have hMid : derived ++ clausesOf (lRes.1 ++ rRes.1) = derived2 := by
        simp only [derived2, derived1, clausesOf_append, List.append_assoc]
      rw [hMid]
      have hL1 : validLinesAux F derived1 rRes.1 = true := hRVal
      have hTail : validLinesAux F derived2 [(c, .res pivot lRes.2 rRes.2)] = true := by
        simp only [validLinesAux, hStep, Bool.and_self]
      rw [hLVal, hL1, hTail]
      rfl
    · dsimp only [treeToLinesAux]
      rw [dagWidth_append, dagWidth_append, hLW, hRW]
      simp only [dagWidth, treeWidth, Nat.max_zero]
      exact Nat.max_comm ((treeWidth left).max (treeWidth right)) (width c)
    · dsimp only [treeToLinesAux, ResTree.conclusion]
      rw [hAssocClauses, ← hLen2]
      exact nthClause_append_exact derived2 [] c
    · intro i d hOld
      dsimp only [treeToLinesAux]
      rw [hAssocClauses]
      exact nthClause_append_left derived2 [c] i d
        (hRPres i d (hLPres i d hOld))
    · intro hcBot
      dsimp only [ResTree.conclusion] at hcBot
      dsimp only [treeToLinesAux]
      rw [endsWithEmpty_append_right (lRes.1 ++ rRes.1) [(c, .res pivot lRes.2 rRes.2)]
        (by intro h; nomatch h)]
      simp only [endsWithEmpty, hcBot, emptyClause, beq_self_eq_true]

private theorem nthTree_append_left : ∀ (xs ys : List ResTree) (i : Nat) (t : ResTree),
    nthTree xs i = some t → nthTree (xs ++ ys) i = some t
  | [], _, _, _, h => nomatch h
  | _ :: _, _, 0, _, h => h
  | _ :: rest, ys, k + 1, t, h => nthTree_append_left rest ys k t h

private theorem nthTree_append_exact : ∀ (xs ys : List ResTree) (t : ResTree),
    nthTree (xs ++ (t :: ys)) xs.length = some t
  | [], _, _ => rfl
  | _ :: rest, ys, t => nthTree_append_exact rest ys t

private theorem nthClause_lt_length :
    ∀ (cs : List Clause) (idx : Nat) (c : Clause),
      nthClause cs idx = some c → idx < cs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: tl, k + 1, c, h => Nat.succ_lt_succ (nthClause_lt_length tl k c h)

private theorem nthClause_append_inv_singleton :
    ∀ (cs : List Clause) (cNew : Clause) (idx : Nat) (d : Clause),
      nthClause (cs ++ [cNew]) idx = some d →
      (idx = cs.length ∧ d = cNew) ∨ nthClause cs idx = some d
  | [], cNew, 0, d, h => by
    dsimp only [List.nil_append, nthClause] at h
    injection h with hEq
    exact Or.inl ⟨rfl, hEq.symm⟩
  | [], _, _ + 1, _, h => nomatch h
  | _ :: _, _, 0, _, h => Or.inr h
  | _ :: tl, cNew, k + 1, d, h => by
    cases nthClause_append_inv_singleton tl cNew k d h with
    | inl hLast =>
      exact Or.inl ⟨congrArg Nat.succ hLast.1, hLast.2⟩
    | inr hPrev =>
      exact Or.inr hPrev

private theorem dag_unfold_to_tree (F : CNF) (B : Nat) :
    ∀ (remaining : List (Clause × ResStep)) (derived : List Clause) (built : List ResTree),
      built.length = derived.length →
      (∀ idx c, nthClause derived idx = some c →
        ∃ t, nthTree built idx = some t ∧
             validTree F t = true ∧ t.conclusion = c ∧ treeWidth t ≤ B) →
      dagWidth remaining ≤ B →
      validLinesAux F derived remaining = true →
      endsWithEmpty remaining = true →
      ∃ T : ResTree,
        validTree F T = true ∧ T.conclusion = emptyClause ∧ treeWidth T ≤ B
  | [], _, _, _, _, _, _, hEnd => nomatch hEnd
  | (c, step) :: rest, derived, built, hLen, hInv, hWRem, hLines, hEnd => by
    simp only [validLinesAux, Bool.and_eq_true] at hLines
    simp only [dagWidth, Nat.max_le] at hWRem
    have hBuildOne :
        ∃ tNew : ResTree,
          validTree F tNew = true ∧ tNew.conclusion = c ∧ treeWidth tNew ≤ B := by
      cases step with
      | ax idx =>
        refine ⟨.leaf idx c, ?_, rfl, hWRem.1⟩
        dsimp only [validStep] at hLines
        dsimp only [validTree]
        exact hLines.1
      | res pivot lIdx rIdx =>
        dsimp only [validStep] at hLines
        have hStep := hLines.1
        cases hL : nthClause derived lIdx with
        | none => rw [hL] at hStep; nomatch hStep
        | some cL =>
          rw [hL] at hStep
          cases hR : nthClause derived rIdx with
          | none => rw [hR] at hStep; nomatch hStep
          | some cR =>
            rw [hR] at hStep
            obtain ⟨tL, _, hLVal, hLConc, hLW⟩ := hInv lIdx cL hL
            obtain ⟨tR, _, hRVal, hRConc, hRW⟩ := hInv rIdx cR hR
            refine ⟨.node pivot c tL tR, ?_, rfl, ?_⟩
            · simp only [validTree, hLVal, hRVal, hLConc, hRConc, hStep, Bool.and_self]
            · dsimp only [treeWidth]
              exact Nat.max_le.2 ⟨hWRem.1, Nat.max_le.2 ⟨hLW, hRW⟩⟩
    obtain ⟨tNew, htVal, htConc, htW⟩ := hBuildOne
    cases rest with
    | nil =>
      dsimp only [endsWithEmpty] at hEnd
      have hcBot : c = emptyClause := beq_iff_eq.1 hEnd
      rw [hcBot] at htConc
      exact ⟨tNew, htVal, htConc, htW⟩
    | cons hd2 tl2 =>
      dsimp only [endsWithEmpty] at hEnd
      let built1 := built ++ [tNew]
      let derived1 := derived ++ [c]
      have hLen1 : built1.length = derived1.length := by
        simp only [built1, derived1, List.length_append, List.length_cons, List.length_nil, hLen]
      have hInv1 : ∀ idx d, nthClause derived1 idx = some d →
          ∃ t, nthTree built1 idx = some t ∧
               validTree F t = true ∧ t.conclusion = d ∧ treeWidth t ≤ B := by
        intro idx d hNth1
        cases nthClause_append_inv_singleton derived c idx d hNth1 with
        | inl hEqNew =>
          refine ⟨tNew, ?_, htVal, htConc.trans hEqNew.2.symm, htW⟩
          rw [hEqNew.1, ← hLen]
          exact nthTree_append_exact built [] tNew
        | inr hOld =>
          obtain ⟨tOld, htNth, htOldVal, htOldConc, htOldW⟩ := hInv idx d hOld
          exact ⟨tOld, nthTree_append_left built [tNew] idx tOld htNth,
            htOldVal, htOldConc, htOldW⟩
      exact dag_unfold_to_tree F B (hd2 :: tl2) derived1 built1
        hLen1 hInv1 hWRem.2 hLines.2 hEnd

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
  constructor
  · intro T hVal hBot
    obtain ⟨hLines, hW, _, _, hEnd⟩ := treeToLinesAux_correct F T [] hVal
    dsimp only [List.length_nil] at hLines hW hEnd
    dsimp only [treeToLines, validRefutation]
    rw [hLines, hEnd hBot]
    exact ⟨rfl, hW⟩
  · intro lines hValid
    simp only [validRefutation, Bool.and_eq_true] at hValid
    exact dag_unfold_to_tree F (dagWidth lines) lines [] []
      rfl (fun _ _ h => nomatch h) (Nat.le_refl _) hValid.1 hValid.2

-- ============================================================================
-- SECTION C: `restrictTree` (Theorem 3) & BSW 2001 Lemma 3.2 (Theorem 4)
-- ============================================================================

private theorem findRestrictedAxOpt_correct (v : Nat) (val : Bool) :
    ∀ (F : CNF) (idx : Nat) (c : Clause),
      nthClause F idx = some c →
      hasLit v val c = false →
      ∃ rIdx,
        findRestrictedAxOpt v val F idx = some (rIdx, filterOutVar v c) ∧
        nthClause (restrictCNF v val F) rIdx = some (filterOutVar v c)
  | [], _, _, h, _ => nomatch h
  | hd :: _, 0, c, hNth, hNo => by
    dsimp only [nthClause] at hNth
    injection hNth with hEq
    subst hEq
    dsimp only [findRestrictedAxOpt, restrictCNF]
    simp only [restrictClause, hNo, Bool.false_eq_true, ↓reduceIte]
    exact ⟨0, rfl, rfl⟩
  | hd :: tl, k + 1, c, hNth, hNo => by
    dsimp only [nthClause] at hNth
    obtain ⟨rIdx, hOpt, hRNth⟩ := findRestrictedAxOpt_correct v val tl k c hNth hNo
    dsimp only [findRestrictedAxOpt, restrictCNF]
    rw [hOpt]
    cases hHd : restrictClause v val hd with
    | none =>
      exact ⟨rIdx, rfl, hRNth⟩
    | some _ =>
      exact ⟨rIdx + 1, rfl, hRNth⟩

private theorem findParentAxOpt_correct (v : Nat) (val : Bool) :
    ∀ (F : CNF) (rIdx : Nat) (rc : Clause),
      nthClause (restrictCNF v val F) rIdx = some rc →
      ∃ origIdx origC,
        findParentAxOpt v val F rIdx = some (origIdx, origC) ∧
        nthClause F origIdx = some origC ∧
        hasLit v val origC = false ∧
        filterOutVar v origC = rc
  | [], _, _, h => nomatch h
  | hd :: tl, rIdx, rc, hRNth => by
    dsimp only [restrictCNF] at hRNth
    dsimp only [findParentAxOpt]
    cases hHd : restrictClause v val hd with
    | none =>
      rw [hHd] at hRNth
      dsimp only
      obtain ⟨oIdx, oC, hOpt, hNth, hNo, hFilt⟩ :=
        findParentAxOpt_correct v val tl rIdx rc hRNth
      rw [hOpt]
      exact ⟨oIdx + 1, oC, rfl, hNth, hNo, hFilt⟩
    | some hdR =>
      rw [hHd] at hRNth
      dsimp only
      have hHdInfo : hasLit v val hd = false ∧ filterOutVar v hd = hdR := by
        dsimp only [restrictClause] at hHd
        cases hHas : hasLit v val hd with
        | true => rw [hHas] at hHd; nomatch hHd
        | false =>
          rw [hHas] at hHd
          injection hHd with hEq
          exact ⟨rfl, hEq⟩
      cases rIdx with
      | zero =>
        dsimp only [nthClause] at hRNth
        injection hRNth with hEqRc
        exact ⟨0, hd, rfl, rfl, hHdInfo.1, hHdInfo.2.trans hEqRc⟩
      | succ k =>
        dsimp only [nthClause] at hRNth
        dsimp only
        obtain ⟨oIdx, oC, hOpt, hNth, hNo, hFilt⟩ :=
          findParentAxOpt_correct v val tl k rc hRNth
        rw [hOpt]
        exact ⟨oIdx + 1, oC, rfl, hNth, hNo, hFilt⟩

private theorem subsetLitsExcept_imp (p : Nat) (pol : Bool) :
    ∀ (src dst : Clause) (u : Nat) (b : Bool),
      subsetLitsExcept p pol src dst = true →
      hasLit u b src = true →
      (u = p ∧ b = pol) ∨ hasLit u b dst = true
  | [], _, _, _, _, hHas => nomatch hHas
  | (w, wb) :: rest, dst, u, b, hSub, hHas => by
    simp only [subsetLitsExcept, Bool.and_eq_true, Bool.or_eq_true] at hSub
    simp only [hasLit, Bool.or_eq_true, Bool.and_eq_true] at hHas
    cases hHas with
    | inl hHead =>
      have hw : w = u := (beq_iff_eq_nat w u).1 hHead.1
      have hwb : wb = b := (beq_iff_eq_bool wb b).1 hHead.2
      cases hSub.1 with
      | inl hSkip =>
        have hwp : w = p := (beq_iff_eq_nat w p).1 hSkip.1
        have hwbp : wb = pol := (beq_iff_eq_bool wb pol).1 hSkip.2
        exact Or.inl ⟨hw.symm.trans hwp, hwb.symm.trans hwbp⟩
      | inr hInDst =>
        rw [hw, hwb] at hInDst
        exact Or.inr hInDst
    | inr hTl =>
      exact subsetLitsExcept_imp p pol rest dst u b hSub.2 hTl

private theorem subsetOfResolvent_imp (p : Nat) (cL cR : Clause) :
    ∀ (c : Clause) (u : Nat) (b : Bool),
      subsetOfResolvent p cL cR c = true →
      hasLit u b c = true →
      u ≠ p ∧ (hasLit u b cL = true ∨ hasLit u b cR = true)
  | [], _, _, _, hHas => nomatch hHas
  | (w, wb) :: rest, u, b, hSub, hHas => by
    simp only [subsetOfResolvent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hSub
    simp only [hasLit, Bool.or_eq_true, Bool.and_eq_true] at hHas
    cases hHas with
    | inl hHead =>
      have hw : w = u := (beq_iff_eq_nat w u).1 hHead.1
      have hwb : wb = b := (beq_iff_eq_bool wb b).1 hHead.2
      have hwNeP : w ≠ p := (beq_false_iff_ne_nat w p).1 hSub.1.1
      rw [hw] at hwNeP
      rw [hw, hwb] at hSub
      exact ⟨hwNeP, hSub.1.2⟩
    | inr hTl =>
      exact subsetOfResolvent_imp p cL cR rest u b hSub.2 hTl

private theorem isResolvent_no_opp_left (p : Nat) (cL cR c : Clause)
    (hRes : isResolvent p cL cR c = true) :
    hasLit p false cL = false := by
  simp only [isResolvent, Bool.and_eq_true] at hRes
  cases h : hasLit p false cL with
  | false => rfl
  | true =>
    cases subsetLitsExcept_imp p true cL c p false hRes.1.1.2 h with
    | inl hEq => nomatch hEq.2
    | inr hInC =>
      have hNe := (subsetOfResolvent_imp p cL cR c p false hRes.2 hInC).1
      exact False.elim (hNe rfl)

private theorem isResolvent_no_opp_right (p : Nat) (cL cR c : Clause)
    (hRes : isResolvent p cL cR c = true) :
    hasLit p true cR = false := by
  simp only [isResolvent, Bool.and_eq_true] at hRes
  cases h : hasLit p true cR with
  | false => rfl
  | true =>
    cases subsetLitsExcept_imp p false cR c p true hRes.1.2 h with
    | inl hEq => nomatch hEq.2
    | inr hInC =>
      have hNe := (subsetOfResolvent_imp p cL cR c p true hRes.2 hInC).1
      exact False.elim (hNe rfl)

private theorem subsetLitsExcept_of_forall (p : Nat) (pol : Bool) (dst : Clause) :
    ∀ (src : Clause),
      (∀ u b, hasLit u b src = true → (u = p ∧ b = pol) ∨ hasLit u b dst = true) →
      subsetLitsExcept p pol src dst = true
  | [], _ => rfl
  | (w, wb) :: rest, hAll => by
    simp only [subsetLitsExcept, Bool.and_eq_true, Bool.or_eq_true]
    have hHeadHas : hasLit w wb ((w, wb) :: rest) = true := by simp [hasLit]
    refine ⟨?_, subsetLitsExcept_of_forall p pol dst rest ?_⟩
    · cases hAll w wb hHeadHas with
      | inl hEq =>
        exact Or.inl ⟨(beq_iff_eq_nat w p).2 hEq.1, (beq_iff_eq_bool wb pol).2 hEq.2⟩
      | inr hInDst =>
        exact Or.inr hInDst
    · intro u b hTl
      apply hAll u b
      simp only [hasLit, hTl, Bool.or_true]

private theorem subsetOfResolvent_of_forall (p : Nat) (cL cR : Clause) :
    ∀ (dst : Clause),
      (∀ u b, hasLit u b dst = true → u ≠ p ∧ (hasLit u b cL = true ∨ hasLit u b cR = true)) →
      subsetOfResolvent p cL cR dst = true
  | [], _ => rfl
  | (w, wb) :: rest, hAll => by
    simp only [subsetOfResolvent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    have hHeadHas : hasLit w wb ((w, wb) :: rest) = true := by simp [hasLit]
    obtain ⟨hNe, hOr⟩ := hAll w wb hHeadHas
    refine ⟨⟨(beq_false_iff_ne_nat w p).2 hNe, hOr⟩,
      subsetOfResolvent_of_forall p cL cR rest ?_⟩
    intro u b hTl
    apply hAll u b
    simp only [hasLit, hTl, Bool.or_true]

private theorem isResolvent_construct (p : Nat) (dL dR : Clause)
    (hLPos : hasLit p true dL = true)
    (hLNeg : hasLit p false dL = false)
    (hRNeg : hasLit p false dR = true)
    (hRPos : hasLit p true dR = false) :
    isResolvent p dL dR (filterOutVar p dL ++ filterOutVar p dR) = true := by
  let resC := filterOutVar p dL ++ filterOutVar p dR
  change isResolvent p dL dR resC = true
  simp only [isResolvent, Bool.and_eq_true, hLPos, hRNeg, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply subsetLitsExcept_of_forall p true resC dL
    intro u b hInL
    cases hup : (u == p) with
    | true =>
      have hEq : u = p := (beq_iff_eq_nat u p).1 hup
      subst hEq
      cases b with
      | true => exact Or.inl ⟨rfl, rfl⟩
      | false => rw [hLNeg] at hInL; nomatch hInL
    | false =>
      have hNe : u ≠ p := (beq_false_iff_ne_nat u p).1 hup
      right
      simp only [resC, hasLit_append, Bool.or_eq_true]
      exact Or.inl ((hasLit_filterOutVar_iff p u b dL).2 ⟨hNe, hInL⟩)
  · apply subsetLitsExcept_of_forall p false resC dR
    intro u b hInR
    cases hup : (u == p) with
    | true =>
      have hEq : u = p := (beq_iff_eq_nat u p).1 hup
      subst hEq
      cases b with
      | false => exact Or.inl ⟨rfl, rfl⟩
      | true => rw [hRPos] at hInR; nomatch hInR
    | false =>
      have hNe : u ≠ p := (beq_false_iff_ne_nat u p).1 hup
      right
      simp only [resC, hasLit_append, Bool.or_eq_true]
      exact Or.inr ((hasLit_filterOutVar_iff p u b dR).2 ⟨hNe, hInR⟩)
  · apply subsetOfResolvent_of_forall p dL dR resC
    intro u b hInRes
    simp only [resC, hasLit_append, Bool.or_eq_true] at hInRes
    cases hInRes with
    | inl hInFL =>
      obtain ⟨hNe, hInL⟩ := (hasLit_filterOutVar_iff p u b dL).1 hInFL
      exact ⟨hNe, Or.inl hInL⟩
    | inr hInFR =>
      obtain ⟨hNe, hInR⟩ := (hasLit_filterOutVar_iff p u b dR).1 hInFR
      exact ⟨hNe, Or.inr hInR⟩

private theorem restrictTree_main (v : Nat) (val : Bool) (F : CNF) :
    ∀ (T : ResTree) (C : Clause),
      validTree F T = true →
      clauseSubsumes T.conclusion C = true →
      hasLit v val C = false →
      let T' := restrictTree v val F T
      validTree (restrictCNF v val F) T' = true ∧
      clauseSubsumes T'.conclusion (filterOutVar v C) = true ∧
      treeLeaves T' ≤ treeLeaves T ∧
      treeWidth T' ≤ treeWidth T
  | .leaf idx c, C, hVal, hSub, hNoC => by
    dsimp only [validTree, ResTree.conclusion] at hVal hSub
    cases hNth : nthClause F idx with
    | none => rw [hNth] at hVal; nomatch hVal
    | some axC =>
      rw [hNth] at hVal
      have hcEq : c = axC := beq_iff_eq.1 hVal
      have hNoAx : hasLit v val axC = false := by
        cases hHas : hasLit v val axC with
        | false => rfl
        | true =>
          rw [← hcEq] at hHas
          have hInC := clauseSubsumes_hasLit c C v val hSub hHas
          rw [hNoC] at hInC; nomatch hInC
      obtain ⟨rIdx, hOpt, hRNth⟩ := findRestrictedAxOpt_correct v val F idx axC hNth hNoAx
      dsimp only [restrictTree, findRestrictedAx]
      rw [hOpt]
      refine ⟨?_, ?_, Nat.le_refl 1, ?_⟩
      · simp only [validTree, hRNth, beq_self_eq_true]
      · dsimp only [ResTree.conclusion]
        rw [← hcEq]
        exact clauseSubsumes_filterOutVar v c C hSub
      · simp only [treeWidth, ← hcEq]
        exact width_filterOutVar_le v c
  | .node pivot c left right, C, hVal, hSub, hNoC => by
    simp only [validTree, Bool.and_eq_true] at hVal
    dsimp only [ResTree.conclusion] at hSub
    have hNoConc : hasLit v val c = false := by
      cases hHas : hasLit v val c with
      | false => rfl
      | true =>
        have hInC := clauseSubsumes_hasLit c C v val hSub hHas
        rw [hNoC] at hInC; nomatch hInC
    have hRes := hVal.2
    simp only [isResolvent, Bool.and_eq_true] at hRes
    dsimp only [restrictTree]
    cases hpv : (pivot == v) with
    | true =>
      have hEqPV : pivot = v := (beq_iff_eq_nat pivot v).1 hpv
      subst hEqPV
      simp only [↓reduceIte]
      cases val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Every literal in `left.conclusion` except `(pivot, true)` is in `c ⊆ C`
        have hNoL : hasLit pivot false left.conclusion = false :=
          isResolvent_no_opp_left pivot left.conclusion right.conclusion c hVal.2
        have hSubL : clauseSubsumes (filterOutVar pivot left.conclusion) (filterOutVar pivot C) = true := by
          apply clauseSubsumes_of_forall
          intro u pol hInFL
          obtain ⟨hNe, hInL⟩ := (hasLit_filterOutVar_iff pivot u pol left.conclusion).1 hInFL
          cases subsetLitsExcept_imp pivot true left.conclusion c u pol hRes.1.1.2 hInL with
          | inl hEq => exact False.elim (hNe hEq.1)
          | inr hInConc =>
            exact (hasLit_filterOutVar_iff pivot u pol C).2
              ⟨hNe, clauseSubsumes_hasLit c C u pol hSub hInConc⟩
        obtain ⟨hV', hS', hLeaves', hW'⟩ :=
          restrictTree_main pivot false F left left.conclusion
            hVal.1.1 (clauseSubsumes_refl _) hNoL
        refine ⟨hV', clauseSubsumes_trans _ _ _ hS' hSubL,
          Nat.le_trans hLeaves' (Nat.le_add_right _ _),
          Nat.le_trans hW' (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))⟩
      | true =>
        simp only [↓reduceIte]
        have hNoR : hasLit pivot true right.conclusion = false :=
          isResolvent_no_opp_right pivot left.conclusion right.conclusion c hVal.2
        have hSubR : clauseSubsumes (filterOutVar pivot right.conclusion) (filterOutVar pivot C) = true := by
          apply clauseSubsumes_of_forall
          intro u pol hInFR
          obtain ⟨hNe, hInR⟩ := (hasLit_filterOutVar_iff pivot u pol right.conclusion).1 hInFR
          cases subsetLitsExcept_imp pivot false right.conclusion c u pol hRes.1.2 hInR with
          | inl hEq => exact False.elim (hNe hEq.1)
          | inr hInConc =>
            exact (hasLit_filterOutVar_iff pivot u pol C).2
              ⟨hNe, clauseSubsumes_hasLit c C u pol hSub hInConc⟩
        obtain ⟨hV', hS', hLeaves', hW'⟩ :=
          restrictTree_main pivot true F right right.conclusion
            hVal.1.2 (clauseSubsumes_refl _) hNoR
        refine ⟨hV', clauseSubsumes_trans _ _ _ hS' hSubR,
          Nat.le_trans hLeaves' (Nat.le_add_left _ _),
          Nat.le_trans hW' (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
    | false =>
      have hNePV : pivot ≠ v := (beq_false_iff_ne_nat pivot v).1 hpv
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNoL : hasLit v val left.conclusion = false := by
        cases hHas : hasLit v val left.conclusion with
        | false => rfl
        | true =>
          cases subsetLitsExcept_imp pivot true left.conclusion c v val hRes.1.1.2 hHas with
          | inl hEq => exact False.elim (hNePV hEq.1.symm)
          | inr hInConc => rw [hNoConc] at hInConc; nomatch hInConc
      have hNoR : hasLit v val right.conclusion = false := by
        cases hHas : hasLit v val right.conclusion with
        | false => rfl
        | true =>
          cases subsetLitsExcept_imp pivot false right.conclusion c v val hRes.1.2 hHas with
          | inl hEq => exact False.elim (hNePV hEq.1.symm)
          | inr hInConc => rw [hNoConc] at hInConc; nomatch hInConc
      obtain ⟨hVL, hSL, hLeavesL, hWL⟩ :=
        restrictTree_main v val F left left.conclusion hVal.1.1 (clauseSubsumes_refl _) hNoL
      obtain ⟨hVR, hSR, hLeavesR, hWR⟩ :=
        restrictTree_main v val F right right.conclusion hVal.1.2 (clauseSubsumes_refl _) hNoR
      let lSub := restrictTree v val F left
      let rSub := restrictTree v val F right
      cases hLPiv : hasLit pivot true lSub.conclusion with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hFwdSub : clauseSubsumes lSub.conclusion (filterOutVar v C) = true := by
          apply clauseSubsumes_of_forall
          intro u pol hInLSub
          have hInFL := clauseSubsumes_hasLit _ _ u pol hSL hInLSub
          obtain ⟨hNeUV, hInOrigL⟩ := (hasLit_filterOutVar_iff v u pol left.conclusion).1 hInFL
          cases subsetLitsExcept_imp pivot true left.conclusion c u pol hRes.1.1.2 hInOrigL with
          | inl hEq =>
            rw [hEq.1, hEq.2, hLPiv] at hInLSub; nomatch hInLSub
          | inr hInConc =>
            exact (hasLit_filterOutVar_iff v u pol C).2
              ⟨hNeUV, clauseSubsumes_hasLit c C u pol hSub hInConc⟩
        exact ⟨hVL, hFwdSub,
          Nat.le_trans hLeavesL (Nat.le_add_right _ _),
          Nat.le_trans hWL (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hRPiv : hasLit pivot false rSub.conclusion with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hFwdSub : clauseSubsumes rSub.conclusion (filterOutVar v C) = true := by
            apply clauseSubsumes_of_forall
            intro u pol hInRSub
            have hInFR := clauseSubsumes_hasLit _ _ u pol hSR hInRSub
            obtain ⟨hNeUV, hInOrigR⟩ := (hasLit_filterOutVar_iff v u pol right.conclusion).1 hInFR
            cases subsetLitsExcept_imp pivot false right.conclusion c u pol hRes.1.2 hInOrigR with
            | inl hEq =>
              rw [hEq.1, hEq.2, hRPiv] at hInRSub; nomatch hInRSub
            | inr hInConc =>
              exact (hasLit_filterOutVar_iff v u pol C).2
                ⟨hNeUV, clauseSubsumes_hasLit c C u pol hSub hInConc⟩
          exact ⟨hVR, hFwdSub,
            Nat.le_trans hLeavesR (Nat.le_add_left _ _),
            Nat.le_trans hWR (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hLNoOpp : hasLit pivot false lSub.conclusion = false := by
            cases h : hasLit pivot false lSub.conclusion with
            | false => rfl
            | true =>
              have hInFL := clauseSubsumes_hasLit _ _ pivot false hSL h
              have hInOrigL := ((hasLit_filterOutVar_iff v pivot false left.conclusion).1 hInFL).2
              rw [isResolvent_no_opp_left pivot left.conclusion right.conclusion c hVal.2] at hInOrigL
              nomatch hInOrigL
          have hRNoOpp : hasLit pivot true rSub.conclusion = false := by
            cases h : hasLit pivot true rSub.conclusion with
            | false => rfl
            | true =>
              have hInFR := clauseSubsumes_hasLit _ _ pivot true hSR h
              have hInOrigR := ((hasLit_filterOutVar_iff v pivot true right.conclusion).1 hInFR).2
              rw [isResolvent_no_opp_right pivot left.conclusion right.conclusion c hVal.2] at hInOrigR
              nomatch hInOrigR
          let resC := filterOutVar pivot lSub.conclusion ++ filterOutVar pivot rSub.conclusion
          have hResNew : isResolvent pivot lSub.conclusion rSub.conclusion resC = true :=
            isResolvent_construct pivot lSub.conclusion rSub.conclusion
              hLPiv hLNoOpp hRPiv hRNoOpp
          have hSubResToFiltConc : clauseSubsumes resC (filterOutVar v c) = true := by
            apply clauseSubsumes_of_forall
            intro u pol hInResC
            simp only [resC, hasLit_append, Bool.or_eq_true] at hInResC
            cases hInResC with
            | inl hInFLSub =>
              obtain ⟨hNeUP, hInLSub⟩ :=
                (hasLit_filterOutVar_iff pivot u pol lSub.conclusion).1 hInFLSub
              have hInFL := clauseSubsumes_hasLit _ _ u pol hSL hInLSub
              obtain ⟨hNeUV, hInOrigL⟩ :=
                (hasLit_filterOutVar_iff v u pol left.conclusion).1 hInFL
              cases subsetLitsExcept_imp pivot true left.conclusion c u pol hRes.1.1.2 hInOrigL with
              | inl hEq => exact False.elim (hNeUP hEq.1)
              | inr hInConc =>
                exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInConc⟩
            | inr hInFRSub =>
              obtain ⟨hNeUP, hInRSub⟩ :=
                (hasLit_filterOutVar_iff pivot u pol rSub.conclusion).1 hInFRSub
              have hInFR := clauseSubsumes_hasLit _ _ u pol hSR hInRSub
              obtain ⟨hNeUV, hInOrigR⟩ :=
                (hasLit_filterOutVar_iff v u pol right.conclusion).1 hInFR
              cases subsetLitsExcept_imp pivot false right.conclusion c u pol hRes.1.2 hInOrigR with
              | inl hEq => exact False.elim (hNeUP hEq.1)
              | inr hInConc =>
                exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInConc⟩
          have hSubResToFiltC : clauseSubsumes resC (filterOutVar v C) = true :=
            clauseSubsumes_trans resC (filterOutVar v c) (filterOutVar v C)
              hSubResToFiltConc (clauseSubsumes_filterOutVar v c C hSub)
          have hWRes : width resC ≤ width c :=
            Nat.le_trans (clauseSubsumes_width_le resC (filterOutVar v c) hSubResToFiltConc)
              (width_filterOutVar_le v c)
          refine ⟨?_, hSubResToFiltC, Nat.add_le_add hLeavesL hLeavesR, ?_⟩
          · dsimp only [validTree]
            rw [hVL, hVR, hResNew]
            rfl
          · dsimp only [treeWidth]
            exact Nat.max_le.2
              ⟨Nat.le_trans hWRes (Nat.le_max_left _ _),
               Nat.max_le.2
                 ⟨Nat.le_trans hWL (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
                  Nat.le_trans hWR (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩

/-- Theorem 3 (Subclause-Forwarding `restrictTree` Validity & Root-Pivot Branch Shrinkage): -/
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
  constructor
  · intro val T C C' hDer hRest
    simp only [treeDerives, Bool.and_eq_true] at hDer
    dsimp only [restrictClause] at hRest
    cases hNoC : hasLit v val C with
    | true => rw [hNoC] at hRest; nomatch hRest
    | false =>
      rw [hNoC] at hRest
      injection hRest with hEqC'
      rw [← hEqC']
      obtain ⟨hV, hS, hL, hW⟩ := restrictTree_main v val F T C hDer.1 hDer.2 hNoC
      exact ⟨by simp [treeDerives, hV, hS], hL, hW⟩
  · intro L R hValNode
    simp only [validTree, Bool.and_eq_true] at hValNode
    have hRes := hValNode.2
    have hNoLF : hasLit v false L.conclusion = false :=
      isResolvent_no_opp_left v L.conclusion R.conclusion emptyClause hRes
    have hNoRT : hasLit v true R.conclusion = false :=
      isResolvent_no_opp_right v L.conclusion R.conclusion emptyClause hRes
    simp only [isResolvent, Bool.and_eq_true] at hRes
    have hSubL : clauseSubsumes L.conclusion [(v, true)] = true := by
      apply clauseSubsumes_of_forall
      intro u pol hInL
      cases subsetLitsExcept_imp v true L.conclusion emptyClause u pol hRes.1.1.2 hInL with
      | inl hEq =>
        rw [hEq.1, hEq.2]
        simp [hasLit]
      | inr hInBot => nomatch hInBot
    have hSubR : clauseSubsumes R.conclusion [(v, false)] = true := by
      apply clauseSubsumes_of_forall
      intro u pol hInR
      cases subsetLitsExcept_imp v false R.conclusion emptyClause u pol hRes.1.2 hInR with
      | inl hEq =>
        rw [hEq.1, hEq.2]
        simp [hasLit]
      | inr hInBot => nomatch hInBot
    have hNoUnitT : hasLit v false [(v, true)] = false := by simp [hasLit]
    have hNoUnitF : hasLit v true [(v, false)] = false := by simp [hasLit]
    obtain ⟨hVL', hSL', hLeavesL', _⟩ :=
      restrictTree_main v false F L [(v, true)] hValNode.1.1 hSubL hNoUnitT
    obtain ⟨hVR', hSR', hLeavesR', _⟩ :=
      restrictTree_main v true F R [(v, false)] hValNode.1.2 hSubR hNoUnitF
    have hFiltT : filterOutVar v [(v, true)] = emptyClause := by
      simp [filterOutVar, emptyClause]
    have hFiltF : filterOutVar v [(v, false)] = emptyClause := by
      simp [filterOutVar, emptyClause]
    rw [hFiltT] at hSL'
    rw [hFiltF] at hSR'
    have hRootF : restrictTree v false F (.node v emptyClause L R) =
        restrictTree v false F L := by
      simp [restrictTree]
    have hRootT : restrictTree v true F (.node v emptyClause L R) =
        restrictTree v true F R := by
      simp [restrictTree]
    dsimp only
    rw [hRootF, hRootT]
    exact ⟨hVL', clauseSubsumes_empty_eq _ hSL', hLeavesL',
      hVR', clauseSubsumes_empty_eq _ hSR', hLeavesR', rfl⟩

-- BSW Lemma 3.2 helpers (`liftTree` & `plugUnitTree`):

private theorem validTree_restrict_no_var (v : Nat) (val : Bool) (F : CNF) :
    ∀ (t : ResTree),
      validTree (restrictCNF v val F) t = true →
      varInClause v t.conclusion = false
  | .leaf rIdx rc, hVal => by
    dsimp only [validTree, ResTree.conclusion] at hVal ⊢
    cases hNth : nthClause (restrictCNF v val F) rIdx with
    | none => rw [hNth] at hVal; nomatch hVal
    | some axR =>
      rw [hNth] at hVal
      have hEq : rc = axR := beq_iff_eq.1 hVal
      obtain ⟨_, origC, _, _, _, hFilt⟩ := findParentAxOpt_correct v val F rIdx axR hNth
      rw [hEq, ← hFilt]
      exact varInClause_filterOutVar_false v origC
  | .node pivot c left right, hVal => by
    simp only [validTree, Bool.and_eq_true] at hVal
    have hNoL := validTree_restrict_no_var v val F left hVal.1.1
    have hNoR := validTree_restrict_no_var v val F right hVal.1.2
    have hSubRes : subsetOfResolvent pivot left.conclusion right.conclusion c = true := by
      have hR := hVal.2
      simp only [isResolvent, Bool.and_eq_true] at hR
      exact hR.2
    dsimp only [ResTree.conclusion]
    cases hVar : varInClause v c with
    | false => rfl
    | true =>
      simp only [varInClause, Bool.or_eq_true] at hVar
      cases hVar with
      | inl ht =>
        obtain ⟨_, hPar⟩ := subsetOfResolvent_imp pivot left.conclusion right.conclusion
          c v true hSubRes ht
        cases hPar with
        | inl hInL =>
          simp only [varInClause, hInL, Bool.true_or] at hNoL; nomatch hNoL
        | inr hInR =>
          simp only [varInClause, hInR, Bool.true_or] at hNoR; nomatch hNoR
      | inr hf =>
        obtain ⟨_, hPar⟩ := subsetOfResolvent_imp pivot left.conclusion right.conclusion
          c v false hSubRes hf
        cases hPar with
        | inl hInL =>
          simp only [varInClause, hInL, Bool.or_true] at hNoL; nomatch hNoL
        | inr hInR =>
          simp only [varInClause, hInR, Bool.or_true] at hNoR; nomatch hNoR

private theorem liftTree_main (v : Nat) (val : Bool) (F : CNF) :
    ∀ (t : ResTree),
      validTree (restrictCNF v val F) t = true →
      let L := liftTree v val F t
      validTree F L = true ∧
      clauseSubsumes L.conclusion (t.conclusion ++ [(v, !val)]) = true ∧
      treeWidth L ≤ treeWidth t + 1
  | .leaf rIdx rc, hVal => by
    dsimp only [validTree] at hVal
    cases hNth : nthClause (restrictCNF v val F) rIdx with
    | none => rw [hNth] at hVal; nomatch hVal
    | some axR =>
      rw [hNth] at hVal
      have hEqRc : rc = axR := beq_iff_eq.1 hVal
      obtain ⟨origIdx, origC, hOpt, hOrigNth, hNoVal, hFilt⟩ :=
        findParentAxOpt_correct v val F rIdx axR hNth
      dsimp only [liftTree, findParentAx]
      rw [hOpt]
      have hSub : clauseSubsumes origC (rc ++ [(v, !val)]) = true := by
        apply clauseSubsumes_of_forall
        intro u pol hInOrig
        simp only [hasLit_append, Bool.or_eq_true]
        cases huv : (u == v) with
        | true =>
          have hEqUV : u = v := (beq_iff_eq_nat u v).1 huv
          subst hEqUV
          have hPolEq : pol = !val := by
            cases val <;> cases pol <;>
              first | rfl | (rw [hNoVal] at hInOrig; nomatch hInOrig)
          subst hPolEq
          right
          simp [hasLit]
        | false =>
          have hNe : u ≠ v := (beq_false_iff_ne_nat u v).1 huv
          left
          rw [hEqRc, ← hFilt]
          exact (hasLit_filterOutVar_iff v u pol origC).2 ⟨hNe, hInOrig⟩
      refine ⟨?_, hSub, ?_⟩
      · simp only [validTree, hOrigNth, beq_self_eq_true]
      · dsimp only [treeWidth]
        exact Nat.le_trans (clauseSubsumes_width_le origC (rc ++ [(v, !val)]) hSub)
          (width_append_single_le rc v (!val))
  | .node pivot c0 left right, hVal => by
    simp only [validTree, Bool.and_eq_true] at hVal
    obtain ⟨hVL, hSL, hWL⟩ := liftTree_main v val F left hVal.1.1
    obtain ⟨hVR, hSR, hWR⟩ := liftTree_main v val F right hVal.1.2
    have hNoVarL : varInClause v left.conclusion = false :=
      validTree_restrict_no_var v val F left hVal.1.1
    have hRes0 := hVal.2
    simp only [isResolvent, Bool.and_eq_true] at hRes0
    have hNePV : pivot ≠ v := by
      intro hEq
      subst hEq
      have hPos := hRes0.1.1.1.1
      simp only [varInClause, hPos, Bool.true_or] at hNoVarL
      nomatch hNoVarL
    let lLift := liftTree v val F left
    let rLift := liftTree v val F right
    dsimp only [liftTree]
    have hWLMax : treeWidth lLift ≤ treeWidth (.node pivot c0 left right) + 1 := by
      dsimp only [treeWidth]
      exact Nat.le_trans hWL (Nat.add_le_add_right
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) 1)
    have hWRMax : treeWidth rLift ≤ treeWidth (.node pivot c0 left right) + 1 := by
      dsimp only [treeWidth]
      exact Nat.le_trans hWR (Nat.add_le_add_right
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) 1)
    cases hLPiv : hasLit pivot true lLift.conclusion with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hSubFwd : clauseSubsumes lLift.conclusion (c0 ++ [(v, !val)]) = true := by
        apply clauseSubsumes_of_forall
        intro u pol hInLL
        have hInApp := clauseSubsumes_hasLit _ _ u pol hSL hInLL
        simp only [hasLit_append, Bool.or_eq_true] at hInApp ⊢
        cases hInApp with
        | inr hUnit => exact Or.inr hUnit
        | inl hInL0 =>
          cases subsetLitsExcept_imp pivot true left.conclusion c0 u pol hRes0.1.1.2 hInL0 with
          | inl hEq => rw [hEq.1, hEq.2, hLPiv] at hInLL; nomatch hInLL
          | inr hInC0 => exact Or.inl hInC0
      exact ⟨hVL, hSubFwd, hWLMax⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hRPiv : hasLit pivot false rLift.conclusion with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hSubFwd : clauseSubsumes rLift.conclusion (c0 ++ [(v, !val)]) = true := by
          apply clauseSubsumes_of_forall
          intro u pol hInRL
          have hInApp := clauseSubsumes_hasLit _ _ u pol hSR hInRL
          simp only [hasLit_append, Bool.or_eq_true] at hInApp ⊢
          cases hInApp with
          | inr hUnit => exact Or.inr hUnit
          | inl hInR0 =>
            cases subsetLitsExcept_imp pivot false right.conclusion c0 u pol hRes0.1.2 hInR0 with
            | inl hEq => rw [hEq.1, hEq.2, hRPiv] at hInRL; nomatch hInRL
            | inr hInC0 => exact Or.inl hInC0
        exact ⟨hVR, hSubFwd, hWRMax⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hLNoOpp : hasLit pivot false lLift.conclusion = false := by
          cases h : hasLit pivot false lLift.conclusion with
          | false => rfl
          | true =>
            have hInApp := clauseSubsumes_hasLit _ _ pivot false hSL h
            simp only [hasLit_append, Bool.or_eq_true] at hInApp
            cases hInApp with
            | inl hInL0 =>
              rw [isResolvent_no_opp_left pivot left.conclusion right.conclusion c0 hVal.2] at hInL0
              nomatch hInL0
            | inr hUnit =>
              simp only [hasLit, Bool.or_false, Bool.and_eq_true] at hUnit
              exact False.elim (hNePV ((beq_iff_eq_nat v pivot).1 hUnit.1).symm)
        have hRNoOpp : hasLit pivot true rLift.conclusion = false := by
          cases h : hasLit pivot true rLift.conclusion with
          | false => rfl
          | true =>
            have hInApp := clauseSubsumes_hasLit _ _ pivot true hSR h
            simp only [hasLit_append, Bool.or_eq_true] at hInApp
            cases hInApp with
            | inl hInR0 =>
              rw [isResolvent_no_opp_right pivot left.conclusion right.conclusion c0 hVal.2] at hInR0
              nomatch hInR0
            | inr hUnit =>
              simp only [hasLit, Bool.or_false, Bool.and_eq_true] at hUnit
              exact False.elim (hNePV ((beq_iff_eq_nat v pivot).1 hUnit.1).symm)
        let resC := filterOutVar pivot lLift.conclusion ++ filterOutVar pivot rLift.conclusion
        have hResNew : isResolvent pivot lLift.conclusion rLift.conclusion resC = true :=
          isResolvent_construct pivot lLift.conclusion rLift.conclusion
            hLPiv hLNoOpp hRPiv hRNoOpp
        have hSubRes : clauseSubsumes resC (c0 ++ [(v, !val)]) = true := by
          apply clauseSubsumes_of_forall
          intro u pol hInRes
          simp only [resC, hasLit_append, Bool.or_eq_true] at hInRes ⊢
          cases hInRes with
          | inl hInFLL =>
            obtain ⟨hNeUP, hInLL⟩ :=
              (hasLit_filterOutVar_iff pivot u pol lLift.conclusion).1 hInFLL
            have hInApp := clauseSubsumes_hasLit _ _ u pol hSL hInLL
            simp only [hasLit_append, Bool.or_eq_true] at hInApp
            cases hInApp with
            | inr hUnit => exact Or.inr hUnit
            | inl hInL0 =>
              cases subsetLitsExcept_imp pivot true left.conclusion c0 u pol hRes0.1.1.2 hInL0 with
              | inl hEq => exact False.elim (hNeUP hEq.1)
              | inr hInC0 => exact Or.inl hInC0
          | inr hInFRL =>
            obtain ⟨hNeUP, hInRL⟩ :=
              (hasLit_filterOutVar_iff pivot u pol rLift.conclusion).1 hInFRL
            have hInApp := clauseSubsumes_hasLit _ _ u pol hSR hInRL
            simp only [hasLit_append, Bool.or_eq_true] at hInApp
            cases hInApp with
            | inr hUnit => exact Or.inr hUnit
            | inl hInR0 =>
              cases subsetLitsExcept_imp pivot false right.conclusion c0 u pol hRes0.1.2 hInR0 with
              | inl hEq => exact False.elim (hNeUP hEq.1)
              | inr hInC0 => exact Or.inl hInC0
        have hWRes : width resC ≤ treeWidth (.node pivot c0 left right) + 1 := by
          have h1 : width resC ≤ width c0 + 1 :=
            Nat.le_trans (clauseSubsumes_width_le resC (c0 ++ [(v, !val)]) hSubRes)
              (width_append_single_le c0 v (!val))
          dsimp only [treeWidth]
          exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
        refine ⟨?_, hSubRes, ?_⟩
        · dsimp only [validTree]
          rw [hVL, hVR, hResNew]
          rfl
        · dsimp only [treeWidth]
          exact Nat.max_le.2 ⟨hWRes, Nat.max_le.2 ⟨hWLMax, hWRMax⟩⟩

private theorem plugUnitTree_main (v : Nat) (unitPol : Bool) (F : CNF) (unitTree : ResTree)
    (hUnitVal : validTree F unitTree = true)
    (hUnitSub : clauseSubsumes unitTree.conclusion [(v, unitPol)] = true)
    (hUnitHas : hasLit v unitPol unitTree.conclusion = true) :
    ∀ (t : ResTree),
      validTree (restrictCNF v unitPol F) t = true →
      let P := plugUnitTree v unitPol F unitTree t
      validTree F P = true ∧
      P.conclusion = t.conclusion ∧
      treeWidth P ≤ Nat.max (initWidth F) (Nat.max (treeWidth unitTree) (treeWidth t))
  | .leaf rIdx d1, hVal => by
    dsimp only [validTree] at hVal
    cases hNth : nthClause (restrictCNF v unitPol F) rIdx with
    | none => rw [hNth] at hVal; nomatch hVal
    | some axR =>
      rw [hNth] at hVal
      have hd1Eq : d1 = axR := beq_iff_eq.1 hVal
      obtain ⟨origIdx, origC, hOpt, hOrigNth, hNoUnit, hFilt⟩ :=
        findParentAxOpt_correct v unitPol F rIdx axR hNth
      have hFindEq : findParentAx v unitPol F rIdx = (origIdx, origC) := by
        dsimp only [findParentAx]; rw [hOpt]
      dsimp only [plugUnitTree]
      rw [hFindEq]
      dsimp only
      have hWOrigInit : width origC ≤ initWidth F :=
        initWidth_mem_le F origC (nthClause_mem F origIdx origC hOrigNth)
      cases hHasOpp : hasLit v (!unitPol) origC with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hNoVarV : varInClause v origC = false := by
          dsimp only [varInClause]
          cases unitPol with
          | true =>
            have hOpp : hasLit v false origC = false := hHasOpp
            rw [hNoUnit, hOpp]; rfl
          | false =>
            have hOpp : hasLit v true origC = false := hHasOpp
            rw [hNoUnit, hOpp]; rfl
        have hOrigEqD1 : origC = d1 := by
          rw [hd1Eq, ← hFilt, filterOutVar_noop v origC hNoVarV]
        refine ⟨?_, hOrigEqD1, ?_⟩
        · simp only [validTree, hOrigNth, beq_self_eq_true]
        · dsimp only [treeWidth]
          rw [hOrigEqD1]
          exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hSubUnitD1 : subsetLitsExcept v unitPol unitTree.conclusion d1 = true := by
          apply subsetLitsExcept_of_forall
          intro u b hInU
          have hInSing := clauseSubsumes_hasLit _ _ u b hUnitSub hInU
          simp only [hasLit, Bool.or_false, Bool.and_eq_true] at hInSing
          exact Or.inl ⟨((beq_iff_eq_nat v u).1 hInSing.1).symm,
            ((beq_iff_eq_bool unitPol b).1 hInSing.2).symm⟩
        have hSubOrigD1 : subsetLitsExcept v (!unitPol) origC d1 = true := by
          apply subsetLitsExcept_of_forall
          intro u b hInO
          cases huv : (u == v) with
          | true =>
            have hEqUV : u = v := (beq_iff_eq_nat u v).1 huv
            subst hEqUV
            have hbEq : b = !unitPol := by
              cases unitPol <;> cases b <;>
                first | rfl | (rw [hNoUnit] at hInO; nomatch hInO)
            exact Or.inl ⟨rfl, hbEq⟩
          | false =>
            have hNe : u ≠ v := (beq_false_iff_ne_nat u v).1 huv
            right
            rw [hd1Eq, ← hFilt]
            exact (hasLit_filterOutVar_iff v u b origC).2 ⟨hNe, hInO⟩
        cases unitPol with
        | true =>
          simp only [↓reduceIte]
          have hRes : isResolvent v unitTree.conclusion origC d1 = true := by
            simp only [isResolvent, Bool.and_eq_true]
            refine ⟨⟨⟨⟨hUnitHas, hHasOpp⟩, hSubUnitD1⟩, hSubOrigD1⟩, ?_⟩
            apply subsetOfResolvent_of_forall
            intro u b hInD1
            rw [hd1Eq, ← hFilt] at hInD1
            obtain ⟨hNe, hInO⟩ := (hasLit_filterOutVar_iff v u b origC).1 hInD1
            exact ⟨hNe, Or.inr hInO⟩
          refine ⟨?_, rfl, ?_⟩
          · have hLeafVal : validTree F (.leaf origIdx origC) = true := by
              simp [validTree, hOrigNth]
            change (validTree F unitTree && validTree F (.leaf origIdx origC) &&
              isResolvent v unitTree.conclusion origC d1) = true
            rw [hUnitVal, hLeafVal, hRes]
            rfl
          · dsimp only [treeWidth]
            exact Nat.max_le.2
              ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
               Nat.max_le.2
                 ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                  Nat.le_trans hWOrigInit (Nat.le_max_left _ _)⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hRes : isResolvent v origC unitTree.conclusion d1 = true := by
            simp only [isResolvent, Bool.and_eq_true]
            refine ⟨⟨⟨⟨hHasOpp, hUnitHas⟩, hSubOrigD1⟩, hSubUnitD1⟩, ?_⟩
            apply subsetOfResolvent_of_forall
            intro u b hInD1
            rw [hd1Eq, ← hFilt] at hInD1
            obtain ⟨hNe, hInO⟩ := (hasLit_filterOutVar_iff v u b origC).1 hInD1
            exact ⟨hNe, Or.inl hInO⟩
          refine ⟨?_, rfl, ?_⟩
          · have hLeafVal : validTree F (.leaf origIdx origC) = true := by
              simp [validTree, hOrigNth]
            change (validTree F (.leaf origIdx origC) && validTree F unitTree &&
              isResolvent v origC unitTree.conclusion d1) = true
            rw [hLeafVal, hUnitVal, hRes]
            rfl
          · dsimp only [treeWidth]
            exact Nat.max_le.2
              ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
               Nat.max_le.2
                 ⟨Nat.le_trans hWOrigInit (Nat.le_max_left _ _),
                  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩⟩
  | .node pivot c left right, hVal => by
    simp only [validTree, Bool.and_eq_true] at hVal
    obtain ⟨hVL, hCL, hWL⟩ := plugUnitTree_main v unitPol F unitTree
      hUnitVal hUnitSub hUnitHas left hVal.1.1
    obtain ⟨hVR, hCR, hWR⟩ := plugUnitTree_main v unitPol F unitTree
      hUnitVal hUnitSub hUnitHas right hVal.1.2
    dsimp only [plugUnitTree]
    refine ⟨?_, rfl, ?_⟩
    · simp only [validTree, hVL, hVR, hCL, hCR, hVal.2, Bool.and_self]
    · have hMonoBound : ∀ (wSub : Nat),
          wSub ≤ treeWidth (.node pivot c left right) →
          Nat.max (initWidth F) (Nat.max (treeWidth unitTree) wSub) ≤
          Nat.max (initWidth F) (Nat.max (treeWidth unitTree) (treeWidth (.node pivot c left right))) := by
        intro wSub hwSub
        apply Nat.max_le.2
        refine ⟨Nat.le_max_left _ _, ?_⟩
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        apply Nat.max_le.2
        exact ⟨Nat.le_max_left _ _, Nat.le_trans hwSub (Nat.le_max_right _ _)⟩
      have hWL' := Nat.le_trans hWL (hMonoBound (treeWidth left)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      have hWR' := Nat.le_trans hWR (hMonoBound (treeWidth right)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      have hWC' : width c ≤
          Nat.max (initWidth F) (Nat.max (treeWidth unitTree) (treeWidth (.node pivot c left right))) :=
        Nat.le_trans (Nat.le_max_left (width c) _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      dsimp only [treeWidth]
      exact Nat.max_le.2 ⟨hWC', Nat.max_le.2 ⟨hWL', hWR'⟩⟩

/-- Theorem 4 (Constructive Ben-Sasson–Wigderson 2001 Lemma 3.2 — Width Stitching): -/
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
  obtain ⟨hLiftVal, hLiftSub, hLiftW⟩ := liftTree_main v smallVal F tSmall hSmall
  rw [hSmallBot] at hLiftSub
  dsimp only [emptyClause, List.nil_append] at hLiftSub
  let lifted := liftTree v smallVal F tSmall
  let unitPol := !smallVal
  dsimp only [stitchRefutations]
  cases hUnitHas : hasLit v unitPol lifted.conclusion with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hLiftedEmpty : lifted.conclusion = emptyClause := by
      cases hC : lifted.conclusion with
      | nil => rfl
      | cons lit tl =>
        obtain ⟨u, b⟩ := lit
        have hHeadIn : hasLit u b lifted.conclusion = true := by
          rw [hC]; simp [hasLit]
        have hInSing := clauseSubsumes_hasLit _ _ u b hLiftSub hHeadIn
        simp only [hasLit, Bool.or_false, Bool.and_eq_true] at hInSing
        have huEq : u = v := ((beq_iff_eq_nat v u).1 hInSing.1).symm
        have hbEq : b = unitPol := ((beq_iff_eq_bool (!smallVal) b).1 hInSing.2).symm
        rw [huEq, hbEq, hUnitHas] at hHeadIn
        nomatch hHeadIn
    refine ⟨hLiftVal, hLiftedEmpty, ?_⟩
    exact Nat.le_trans hLiftW
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hPVal, hPConc, hPW⟩ := plugUnitTree_main v unitPol F lifted
      hLiftVal hLiftSub hUnitHas tLarge hLarge
    rw [hLargeBot] at hPConc
    refine ⟨hPVal, hPConc, ?_⟩
    apply Nat.le_trans hPW
    apply Nat.max_le.2
    refine ⟨Nat.le_max_left _ _, ?_⟩
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    apply Nat.max_le.2
    exact ⟨Nat.le_trans hLiftW (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

-- ============================================================================
-- SECTION D: BSW Width Compression (Theorem 5) & Tree Size-Width Theorem (Theorem 6)
-- ============================================================================

private theorem treeLeaves_pos : ∀ (T : ResTree), 1 ≤ treeLeaves T
  | .leaf _ _ => Nat.le_refl 1
  | .node _ _ left _ =>
    Nat.le_trans (treeLeaves_pos left) (Nat.le_add_right _ _)

private theorem tree_leaf_of_leaves_lt_two :
    ∀ (T : ResTree), treeLeaves T < 2 → ∃ idx c, T = .leaf idx c
  | .leaf idx c, _ => ⟨idx, c, rfl⟩
  | .node _ _ left right, hLt => by
    dsimp only [treeLeaves] at hLt
    have hGe2 : 2 ≤ treeLeaves left + treeLeaves right :=
      Nat.add_le_add (treeLeaves_pos left) (treeLeaves_pos right)
    exact False.elim (Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt hGe2 hLt))

private theorem pow2_succ_eq_add : ∀ (k : Nat), 2 ^ (k + 1) = 2 ^ k + 2 ^ k
  | k => by
    rw [Nat.pow_succ, Nat.mul_two]

private theorem width_emptyClause : width emptyClause = 0 := rfl

private theorem bsw_compress_part_a :
    ∀ (m fuel : Nat) (F : CNF) (T : ResTree) (w0 : Nat),
      initWidth F ≤ w0 →
      validTree F T = true →
      T.conclusion = emptyClause →
      treeLeaves T ≤ fuel →
      treeLeaves T < 2 ^ (m + 1) →
      ∃ T_opt : ResTree,
        validTree F T_opt = true ∧
        T_opt.conclusion = emptyClause ∧
        treeWidth T_opt < w0 + (m + 1)
  | 0, _, F, T, w0, _, hVal, hBot, _, hLt => by
    have hLt2 : treeLeaves T < 2 := hLt
    obtain ⟨idx, c, hEq⟩ := tree_leaf_of_leaves_lt_two T hLt2
    subst hEq
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    refine ⟨.leaf idx emptyClause, hVal, rfl, ?_⟩
    dsimp only [treeWidth]
    rw [width_emptyClause]
    exact Nat.zero_lt_succ w0
  | m' + 1, 0, _, T, _, _, _, _, hFuel, _ =>
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (treeLeaves_pos T) hFuel))
  | m' + 1, fuel' + 1, F, .leaf idx c, w0, _, hVal, hBot, _, _ => by
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    refine ⟨.leaf idx emptyClause, hVal, rfl, ?_⟩
    dsimp only [treeWidth]
    rw [width_emptyClause]
    exact Nat.zero_lt_succ (w0 + (m' + 1))
  | m' + 1, fuel' + 1, F, .node v c L R, w0, hInit, hVal, hBot, hFuel, hLt => by
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    obtain ⟨hT0Val, hT0Bot, hT0Leaves, hT1Val, hT1Bot, hT1Leaves, _⟩ :=
      (restrict_tree_preserves_derivation_and_shrinks_pivot v F).2 L R hVal
    let T0 := restrictTree v false F (.node v emptyClause L R)
    let T1 := restrictTree v true F (.node v emptyClause L R)
    dsimp only [treeLeaves] at hFuel hLt
    have hLPos := treeLeaves_pos L
    have hRPos := treeLeaves_pos R
    have hLFuel : treeLeaves L ≤ fuel' :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hRPos _) hFuel)
    have hRFuel : treeLeaves R ≤ fuel' :=
      Nat.le_of_succ_le_succ
        (Nat.le_trans (by
          change treeLeaves R + 1 ≤ treeLeaves L + treeLeaves R
          rw [Nat.add_comm (treeLeaves R) 1]
          exact Nat.add_le_add_right hLPos (treeLeaves R)) hFuel)
    have hLLtBig : treeLeaves T0 < 2 ^ (m' + 2) :=
      Nat.lt_of_le_of_lt hT0Leaves (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLt)
    have hRLtBig : treeLeaves T1 < 2 ^ (m' + 2) :=
      Nat.lt_of_le_of_lt hT1Leaves (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hLt)
    have hInit0 : initWidth (restrictCNF v false F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v false F) hInit
    have hInit1 : initWidth (restrictCNF v true F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v true F) hInit
    -- At least one child has `< 2 ^ (m' + 1)` leaves:
    have hHalf : treeLeaves L < 2 ^ (m' + 1) ∨ treeLeaves R < 2 ^ (m' + 1) := by
      cases nat_le_or_gt (2 ^ (m' + 1)) (treeLeaves L) with
      | inr hLLt => exact Or.inl hLLt
      | inl hLGe =>
        cases nat_le_or_gt (2 ^ (m' + 1)) (treeLeaves R) with
        | inr hRLt => exact Or.inr hRLt
        | inl hRGe =>
          have hSumGe : 2 ^ (m' + 2) ≤ treeLeaves L + treeLeaves R := by
            rw [pow2_succ_eq_add (m' + 1)]
            exact Nat.add_le_add hLGe hRGe
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hSumGe hLt))
    cases hHalf with
    | inl hLSmall =>
      have hT0Small : treeLeaves T0 < 2 ^ (m' + 1) := Nat.lt_of_le_of_lt hT0Leaves hLSmall
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_part_a m' (treeLeaves T0) (restrictCNF v false F) T0 w0
          hInit0 hT0Val hT0Bot (Nat.le_refl _) hT0Small
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_part_a (m' + 1) fuel' (restrictCNF v true F) T1 w0
          hInit1 hT1Val hT1Bot (Nat.le_trans hT1Leaves hRFuel) hRLtBig
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v false F c0 c1 hc0Val hc0Bot hc1Val hc1Bot
      refine ⟨stitchRefutations v false F c0 c1, hSVal, hSBot, ?_⟩
      apply Nat.lt_of_le_of_lt hSW
      have hBound1 : initWidth F < w0 + (m' + 2) :=
        Nat.lt_of_le_of_lt hInit (Nat.lt_add_of_pos_right (Nat.zero_lt_succ (m' + 1)))
      have hBound2 : treeWidth c0 + 1 < w0 + (m' + 2) := Nat.succ_lt_succ hc0W
      have hMax2 : Nat.max (treeWidth c0 + 1) (treeWidth c1) < w0 + (m' + 2) :=
        Nat.max_lt.2 ⟨hBound2, hc1W⟩
      exact Nat.max_lt.2 ⟨hBound1, hMax2⟩
    | inr hRSmall =>
      have hT1Small : treeLeaves T1 < 2 ^ (m' + 1) := Nat.lt_of_le_of_lt hT1Leaves hRSmall
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_part_a m' (treeLeaves T1) (restrictCNF v true F) T1 w0
          hInit1 hT1Val hT1Bot (Nat.le_refl _) hT1Small
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_part_a (m' + 1) fuel' (restrictCNF v false F) T0 w0
          hInit0 hT0Val hT0Bot (Nat.le_trans hT0Leaves hLFuel) hLLtBig
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v true F c1 c0 hc1Val hc1Bot hc0Val hc0Bot
      refine ⟨stitchRefutations v true F c1 c0, hSVal, hSBot, ?_⟩
      apply Nat.lt_of_le_of_lt hSW
      have hBound1 : initWidth F < w0 + (m' + 2) :=
        Nat.lt_of_le_of_lt hInit (Nat.lt_add_of_pos_right (Nat.zero_lt_succ (m' + 1)))
      have hBound2 : treeWidth c1 + 1 < w0 + (m' + 2) := Nat.succ_lt_succ hc1W
      exact Nat.max_lt.2 ⟨hBound1, Nat.max_lt.2 ⟨hBound2, hc0W⟩⟩

private theorem bsw_compress_le1 (F : CNF) (T : ResTree)
    (hVal : validTree F T = true)
    (hBot : T.conclusion = emptyClause)
    (hLe1 : treeLeaves T ≤ 1) :
    ∃ T_opt : ResTree,
      validTree F T_opt = true ∧ T_opt.conclusion = emptyClause ∧ treeWidth T_opt = 0 := by
  obtain ⟨idx, c, hEq⟩ := tree_leaf_of_leaves_lt_two T (Nat.lt_succ_of_le hLe1)
  subst hEq
  dsimp only [ResTree.conclusion] at hBot
  subst hBot
  exact ⟨.leaf idx emptyClause, hVal, rfl, rfl⟩

private theorem bsw_compress_le2 (F : CNF) (T : ResTree) (w0 : Nat)
    (hw0 : 1 ≤ w0)
    (hInit : initWidth F ≤ w0)
    (hVal : validTree F T = true)
    (hBot : T.conclusion = emptyClause)
    (hLe2 : treeLeaves T ≤ 2) :
    ∃ T_opt : ResTree,
      validTree F T_opt = true ∧ T_opt.conclusion = emptyClause ∧ treeWidth T_opt ≤ w0 := by
  cases T with
  | leaf idx c =>
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    exact ⟨.leaf idx emptyClause, hVal, rfl, Nat.zero_le w0⟩
  | node v c L R =>
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    dsimp only [treeLeaves] at hLe2
    have hLPos := treeLeaves_pos L
    have hRPos := treeLeaves_pos R
    have hLLe1 : treeLeaves L ≤ 1 :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hRPos _) hLe2)
    have hRLe1 : treeLeaves R ≤ 1 :=
      Nat.le_of_succ_le_succ
        (Nat.le_trans (by
          change treeLeaves R + 1 ≤ treeLeaves L + treeLeaves R
          rw [Nat.add_comm (treeLeaves R) 1]
          exact Nat.add_le_add_right hLPos (treeLeaves R)) hLe2)
    obtain ⟨hT0Val, hT0Bot, hT0Leaves, hT1Val, hT1Bot, hT1Leaves, _⟩ :=
      (restrict_tree_preserves_derivation_and_shrinks_pivot v F).2 L R hVal
    obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
      bsw_compress_le1 (restrictCNF v false F) _ hT0Val hT0Bot (Nat.le_trans hT0Leaves hLLe1)
    obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
      bsw_compress_le1 (restrictCNF v true F) _ hT1Val hT1Bot (Nat.le_trans hT1Leaves hRLe1)
    obtain ⟨hSVal, hSBot, hSW⟩ :=
      bsw_lemma_3_2_width_stitching v false F c0 c1 hc0Val hc0Bot hc1Val hc1Bot
    refine ⟨stitchRefutations v false F c0 c1, hSVal, hSBot, ?_⟩
    apply Nat.le_trans hSW
    rw [hc0W, hc1W]
    exact Nat.max_le.2 ⟨hInit, Nat.max_le.2 ⟨hw0, Nat.zero_le w0⟩⟩

private theorem bsw_compress_le3 (F : CNF) (T : ResTree) (w0 : Nat)
    (hw0 : 1 ≤ w0)
    (hInit : initWidth F ≤ w0)
    (hVal : validTree F T = true)
    (hBot : T.conclusion = emptyClause)
    (hLe3 : treeLeaves T ≤ 3) :
    ∃ T_opt : ResTree,
      validTree F T_opt = true ∧ T_opt.conclusion = emptyClause ∧ treeWidth T_opt ≤ w0 := by
  cases T with
  | leaf idx c =>
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    exact ⟨.leaf idx emptyClause, hVal, rfl, Nat.zero_le w0⟩
  | node v c L R =>
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    dsimp only [treeLeaves] at hLe3
    have hLPos := treeLeaves_pos L
    have hRPos := treeLeaves_pos R
    have hLLe2 : treeLeaves L ≤ 2 :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hRPos _) hLe3)
    have hRLe2 : treeLeaves R ≤ 2 :=
      Nat.le_of_succ_le_succ
        (Nat.le_trans (by
          change treeLeaves R + 1 ≤ treeLeaves L + treeLeaves R
          rw [Nat.add_comm (treeLeaves R) 1]
          exact Nat.add_le_add_right hLPos (treeLeaves R)) hLe3)
    obtain ⟨hT0Val, hT0Bot, hT0Leaves, hT1Val, hT1Bot, hT1Leaves, _⟩ :=
      (restrict_tree_preserves_derivation_and_shrinks_pivot v F).2 L R hVal
    have hInit0 : initWidth (restrictCNF v false F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v false F) hInit
    have hInit1 : initWidth (restrictCNF v true F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v true F) hInit
    -- Cannot have both `2 ≤ treeLeaves L` and `2 ≤ treeLeaves R` since `2 + 2 = 4 > 3`:
    cases nat_le_or_gt (treeLeaves L) 1 with
    | inl hLLe1 =>
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_le1 (restrictCNF v false F) _ hT0Val hT0Bot (Nat.le_trans hT0Leaves hLLe1)
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_le2 (restrictCNF v true F) _ w0 hw0 hInit1 hT1Val hT1Bot
          (Nat.le_trans hT1Leaves hRLe2)
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v false F c0 c1 hc0Val hc0Bot hc1Val hc1Bot
      refine ⟨stitchRefutations v false F c0 c1, hSVal, hSBot, ?_⟩
      apply Nat.le_trans hSW
      rw [hc0W]
      exact Nat.max_le.2 ⟨hInit, Nat.max_le.2 ⟨hw0, hc1W⟩⟩
    | inr hLGt1 =>
      have hLGe2 : 2 ≤ treeLeaves L := hLGt1
      have hRLe1 : treeLeaves R ≤ 1 := by
        cases nat_le_or_gt (treeLeaves R) 1 with
        | inl h => exact h
        | inr hRGt1 =>
          have hGe4 : 4 ≤ treeLeaves L + treeLeaves R := Nat.add_le_add hLGe2 hRGt1
          exact False.elim (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hLe3 (by decide : 3 < 4)) hGe4)
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_le1 (restrictCNF v true F) _ hT1Val hT1Bot (Nat.le_trans hT1Leaves hRLe1)
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_le2 (restrictCNF v false F) _ w0 hw0 hInit0 hT0Val hT0Bot
          (Nat.le_trans hT0Leaves hLLe2)
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v true F c1 c0 hc1Val hc1Bot hc0Val hc0Bot
      refine ⟨stitchRefutations v true F c1 c0, hSVal, hSBot, ?_⟩
      apply Nat.le_trans hSW
      rw [hc1W]
      exact Nat.max_le.2 ⟨hInit, Nat.max_le.2 ⟨hw0, hc0W⟩⟩

private theorem bsw_compress_part_b :
    ∀ (m fuel : Nat) (F : CNF) (T : ResTree) (w0 : Nat),
      1 ≤ w0 →
      initWidth F ≤ w0 →
      validTree F T = true →
      T.conclusion = emptyClause →
      treeLeaves T ≤ fuel →
      treeLeaves T < 2 ^ (m + 2) →
      ∃ T_opt : ResTree,
        validTree F T_opt = true ∧
        T_opt.conclusion = emptyClause ∧
        treeWidth T_opt ≤ w0 + m
  | 0, _, F, T, w0, hw0, hInit, hVal, hBot, _, hLt => by
    have hLe3 : treeLeaves T ≤ 3 := Nat.le_of_lt_succ hLt
    exact bsw_compress_le3 F T w0 hw0 hInit hVal hBot hLe3
  | m' + 1, 0, _, T, _, _, _, _, _, hFuel, _ =>
    False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (treeLeaves_pos T) hFuel))
  | m' + 1, fuel' + 1, F, .leaf idx c, w0, _, _, hVal, hBot, _, _ => by
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    exact ⟨.leaf idx emptyClause, hVal, rfl, Nat.zero_le (w0 + (m' + 1))⟩
  | m' + 1, fuel' + 1, F, .node v c L R, w0, hw0, hInit, hVal, hBot, hFuel, hLt => by
    dsimp only [ResTree.conclusion] at hBot
    subst hBot
    obtain ⟨hT0Val, hT0Bot, hT0Leaves, hT1Val, hT1Bot, hT1Leaves, _⟩ :=
      (restrict_tree_preserves_derivation_and_shrinks_pivot v F).2 L R hVal
    let T0 := restrictTree v false F (.node v emptyClause L R)
    let T1 := restrictTree v true F (.node v emptyClause L R)
    dsimp only [treeLeaves] at hFuel hLt
    have hLPos := treeLeaves_pos L
    have hRPos := treeLeaves_pos R
    have hLFuel : treeLeaves L ≤ fuel' :=
      Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left hRPos _) hFuel)
    have hRFuel : treeLeaves R ≤ fuel' :=
      Nat.le_of_succ_le_succ
        (Nat.le_trans (by
          change treeLeaves R + 1 ≤ treeLeaves L + treeLeaves R
          rw [Nat.add_comm (treeLeaves R) 1]
          exact Nat.add_le_add_right hLPos (treeLeaves R)) hFuel)
    have hLLtBig : treeLeaves T0 < 2 ^ (m' + 3) :=
      Nat.lt_of_le_of_lt hT0Leaves (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLt)
    have hRLtBig : treeLeaves T1 < 2 ^ (m' + 3) :=
      Nat.lt_of_le_of_lt hT1Leaves (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hLt)
    have hInit0 : initWidth (restrictCNF v false F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v false F) hInit
    have hInit1 : initWidth (restrictCNF v true F) ≤ w0 :=
      Nat.le_trans (initWidth_restrictCNF_le v true F) hInit
    have hHalf : treeLeaves L < 2 ^ (m' + 2) ∨ treeLeaves R < 2 ^ (m' + 2) := by
      cases nat_le_or_gt (2 ^ (m' + 2)) (treeLeaves L) with
      | inr hLLt => exact Or.inl hLLt
      | inl hLGe =>
        cases nat_le_or_gt (2 ^ (m' + 2)) (treeLeaves R) with
        | inr hRLt => exact Or.inr hRLt
        | inl hRGe =>
          have hSumGe : 2 ^ (m' + 3) ≤ treeLeaves L + treeLeaves R := by
            rw [pow2_succ_eq_add (m' + 2)]
            exact Nat.add_le_add hLGe hRGe
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hSumGe hLt))
    cases hHalf with
    | inl hLSmall =>
      have hT0Small : treeLeaves T0 < 2 ^ (m' + 2) := Nat.lt_of_le_of_lt hT0Leaves hLSmall
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_part_b m' (treeLeaves T0) (restrictCNF v false F) T0 w0
          hw0 hInit0 hT0Val hT0Bot (Nat.le_refl _) hT0Small
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_part_b (m' + 1) fuel' (restrictCNF v true F) T1 w0
          hw0 hInit1 hT1Val hT1Bot (Nat.le_trans hT1Leaves hRFuel) hRLtBig
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v false F c0 c1 hc0Val hc0Bot hc1Val hc1Bot
      refine ⟨stitchRefutations v false F c0 c1, hSVal, hSBot, ?_⟩
      apply Nat.le_trans hSW
      exact Nat.max_le.2
        ⟨Nat.le_trans hInit (Nat.le_add_right w0 (m' + 1)),
         Nat.max_le.2 ⟨Nat.succ_le_succ hc0W, hc1W⟩⟩
    | inr hRSmall =>
      have hT1Small : treeLeaves T1 < 2 ^ (m' + 2) := Nat.lt_of_le_of_lt hT1Leaves hRSmall
      obtain ⟨c1, hc1Val, hc1Bot, hc1W⟩ :=
        bsw_compress_part_b m' (treeLeaves T1) (restrictCNF v true F) T1 w0
          hw0 hInit1 hT1Val hT1Bot (Nat.le_refl _) hT1Small
      obtain ⟨c0, hc0Val, hc0Bot, hc0W⟩ :=
        bsw_compress_part_b (m' + 1) fuel' (restrictCNF v false F) T0 w0
          hw0 hInit0 hT0Val hT0Bot (Nat.le_trans hT0Leaves hLFuel) hLLtBig
      obtain ⟨hSVal, hSBot, hSW⟩ :=
        bsw_lemma_3_2_width_stitching v true F c1 c0 hc1Val hc1Bot hc0Val hc0Bot
      refine ⟨stitchRefutations v true F c1 c0, hSVal, hSBot, ?_⟩
      apply Nat.le_trans hSW
      exact Nat.max_le.2
        ⟨Nat.le_trans hInit (Nat.le_add_right w0 (m' + 1)),
         Nat.max_le.2 ⟨Nat.succ_le_succ hc1W, hc0W⟩⟩

/-- Theorem 5 (Constructive BSW Width-Compression Theorem): -/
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
        treeWidth T_opt ≤ w0 + m) :=
  ⟨fun hLt => bsw_compress_part_a m (treeLeaves T) F T w0 hInit hValid hBot (Nat.le_refl _) hLt,
   fun hw0 hLt => bsw_compress_part_b m (treeLeaves T) F T w0 hw0 hInit hValid hBot (Nat.le_refl _) hLt⟩

/-- Theorem 6 (Exact Ben-Sasson–Wigderson Tree Size-Width Theorem — BSW 2001, Thm 3.5): -/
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
  have hTreeLower : ∀ T' : ResTree,
      validTree F T' = true → T'.conclusion = emptyClause → wMin ≤ treeWidth T' := by
    intro T' hV' hB'
    obtain ⟨hRef, hWEq⟩ := (tree_and_dag_refutation_width_equivalence F).1 T' hV' hB'
    rw [← hWEq]
    exact hMinWidth (treeToLines T') hRef
  constructor
  · cases d with
    | zero => exact treeLeaves_pos T
    | succ m =>
      cases nat_le_or_gt (2 ^ (m + 1)) (treeLeaves T) with
      | inl hGe => exact hGe
      | inr hLt =>
        obtain ⟨T_opt, hOptV, hOptB, hOptW⟩ :=
          (bsw_tree_width_compression_of_small_size m (initWidth F) F T
            (Nat.le_refl _) hValid hBot).1 hLt
        have hGeWMin : wMin ≤ treeWidth T_opt := hTreeLower T_opt hOptV hOptB
        have hContra : wMin < wMin :=
          Nat.lt_of_le_of_lt hGeWMin (Nat.lt_of_lt_of_le hOptW hGap)
        exact False.elim (Nat.lt_irrefl wMin hContra)
  · intro hInitPos hdPos
    cases d with
    | zero => nomatch hdPos
    | succ m =>
      cases nat_le_or_gt (2 ^ (m + 2)) (treeLeaves T) with
      | inl hGe => exact hGe
      | inr hLt =>
        obtain ⟨T_opt, hOptV, hOptB, hOptW⟩ :=
          (bsw_tree_width_compression_of_small_size m (initWidth F) F T
            (Nat.le_refl _) hValid hBot).2 hInitPos hLt
        have hGeWMin : wMin ≤ treeWidth T_opt := hTreeLower T_opt hOptV hOptB
        have hLtGap : treeWidth T_opt < initWidth F + (m + 1) :=
          Nat.lt_succ_of_le hOptW
        have hContra : wMin < wMin :=
          Nat.lt_of_le_of_lt hGeWMin (Nat.lt_of_lt_of_le hLtGap hGap)
        exact False.elim (Nat.lt_irrefl wMin hContra)

-- ============================================================================
-- SECTION E: `restrictDAG` Compiler & Greedy High-Degree Incidence (Theorems 7 & 8)
-- ============================================================================

private theorem hasLit_dedupClause (v : Nat) (pol : Bool) :
    ∀ (c : Clause), hasLit v pol (dedupClause c) = hasLit v pol c
  | [] => rfl
  | (u, b) :: rest => by
    dsimp only [dedupClause]
    cases hDup : hasLit u b (dedupClause rest) with
    | true =>
      simp only [↓reduceIte, hasLit, hasLit_dedupClause v pol rest]
      have hInRest : hasLit u b rest = true := by
        rw [← hasLit_dedupClause u b rest]; exact hDup
      cases huv : ((u == v) && (b == pol)) with
      | false => simp only [Bool.false_or]
      | true =>
        simp only [Bool.and_eq_true] at huv
        have hu : u = v := (beq_iff_eq_nat u v).1 huv.1
        have hb : b = pol := (beq_iff_eq_bool b pol).1 huv.2
        rw [← hu, ← hb, hInRest]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hasLit, hasLit_dedupClause v pol rest]

private theorem listNoDupLits_dedupClause :
    ∀ (c : Clause), listNoDupLits (dedupClause c) = true
  | [] => rfl
  | (u, b) :: rest => by
    dsimp only [dedupClause]
    cases hDup : hasLit u b (dedupClause rest) with
    | true =>
      simp only [↓reduceIte]
      exact listNoDupLits_dedupClause rest
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, listNoDupLits, hDup, Bool.not_false, Bool.true_and]
      exact listNoDupLits_dedupClause rest

private theorem width_dedupClause (c : Clause) :
    width (dedupClause c) = width c := by
  apply width_eq_of_var_eq
  intro u
  simp only [varInClause, hasLit_dedupClause]

private theorem takeLines_validLinesAux (F : CNF) :
    ∀ (k : Nat) (xs : List (Clause × ResStep)) (derived : List Clause),
      validLinesAux F derived xs = true →
      validLinesAux F derived (takeLines k xs) = true
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | k + 1, (c, step) :: rest, derived, hVal => by
    simp only [validLinesAux, Bool.and_eq_true] at hVal
    simp only [takeLines, validLinesAux, hVal.1, Bool.true_and]
    exact takeLines_validLinesAux F k rest (derived ++ [c]) hVal.2

private theorem takeLines_endsWithEmpty :
    ∀ (xs : List (Clause × ResStep)) (idx : Nat),
      nthClause (clausesOf xs) idx = some emptyClause →
      endsWithEmpty (takeLines (idx + 1) xs) = true
  | [], _, h => nomatch h
  | (c, step) :: _, 0, h => by
    dsimp only [clausesOf, nthClause] at h
    injection h with hEq
    simp only [takeLines, endsWithEmpty, hEq, emptyClause, beq_self_eq_true]
  | (c, step) :: rest, k + 1, h => by
    dsimp only [clausesOf, nthClause] at h
    have hIH := takeLines_endsWithEmpty rest k h
    dsimp only [takeLines]
    cases hRest : takeLines (k + 1) rest with
    | nil => rw [hRest] at hIH; nomatch hIH
    | cons hd2 tl2 =>
      rw [hRest] at hIH
      exact hIH

private theorem takeLines_dagWidth_le :
    ∀ (k : Nat) (xs : List (Clause × ResStep)),
      dagWidth (takeLines k xs) ≤ dagWidth xs
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, (c, _) :: rest => by
    simp only [takeLines, dagWidth, Nat.max_le]
    exact ⟨Nat.le_max_left _ _,
      Nat.le_trans (takeLines_dagWidth_le k rest) (Nat.le_max_right _ _)⟩

private theorem takeLines_length_le :
    ∀ (k : Nat) (xs : List (Clause × ResStep)),
      (takeLines k xs).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, _ :: rest => Nat.succ_le_succ (takeLines_length_le k rest)

private theorem countWideClauses_append (minW : Nat) :
    ∀ (xs ys : List Clause),
      countWideClauses minW (xs ++ ys) = countWideClauses minW xs + countWideClauses minW ys
  | [], _ => by simp [countWideClauses]
  | c :: cs, ys => by
    simp only [List.cons_append, countWideClauses, countWideClauses_append minW cs ys, Nat.add_assoc]

private theorem takeLines_countWide_le (minW : Nat) :
    ∀ (k : Nat) (xs : List (Clause × ResStep)),
      countWideClauses minW (clausesOf (takeLines k xs)) ≤ countWideClauses minW (clausesOf xs)
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, (c, _) :: rest => by
    simp only [takeLines, clausesOf, countWideClauses]
    exact Nat.add_le_add_left (takeLines_countWide_le minW k rest) _

private theorem nthRemap_append_left :
    ∀ (rs ys : List (Option (Nat × Clause))) (i : Nat),
      i < rs.length → nthRemap (rs ++ ys) i = nthRemap rs i
  | [], _, _, hi => nomatch hi
  | _ :: _, _, 0, _ => rfl
  | _ :: tl, ys, k + 1, hi =>
    nthRemap_append_left tl ys k (Nat.lt_of_succ_lt_succ hi)

private theorem nthRemap_append_exact :
    ∀ (rs : List (Option (Nat × Clause))) (e : Option (Nat × Clause)),
      nthRemap (rs ++ [e]) rs.length = e
  | [], _ => rfl
  | _ :: tl, e => nthRemap_append_exact tl e

private def RemapInv (v : Nat) (val : Bool)
    (origDerived : List Clause)
    (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause))) : Prop :=
  origDerived.length = remap.length ∧
  ∀ idx cj, nthClause origDerived idx = some cj →
    hasLit v val cj = false →
    ∃ jNew dj,
      nthRemap remap idx = some (jNew, dj) ∧
      nthClause (clausesOf newLines) jNew = some dj ∧
      clauseSubsumes dj (filterOutVar v cj) = true

private theorem remapInv_preserve_no_emit (v : Nat) (val : Bool)
    (origDerived : List Clause) (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause))) (c : Clause) (entry : Option (Nat × Clause))
    (hInv : RemapInv v val origDerived newLines remap)
    (hEntry : hasLit v val c = false →
      ∃ myIdx d, entry = some (myIdx, d) ∧
        nthClause (clausesOf newLines) myIdx = some d ∧
        clauseSubsumes d (filterOutVar v c) = true) :
    RemapInv v val (origDerived ++ [c]) newLines (remap ++ [entry]) := by
  refine ⟨by simp [List.length_append, hInv.1], ?_⟩
  intro idx cj hNth hNo
  cases nthClause_append_inv_singleton origDerived c idx cj hNth with
  | inl hLast =>
    rw [hLast.1, hInv.1, nthRemap_append_exact]
    rw [← hLast.2] at hEntry
    obtain ⟨myIdx, d, hE, hN, hS⟩ := hEntry hNo
    rw [hE]
    exact ⟨myIdx, d, rfl, hN, hS⟩
  | inr hOld =>
    have hLt : idx < remap.length := by
      rw [← hInv.1]; exact nthClause_lt_length origDerived idx cj hOld
    rw [nthRemap_append_left remap [entry] idx hLt]
    exact hInv.2 idx cj hOld hNo

private theorem remapInv_preserve_emit (v : Nat) (val : Bool)
    (origDerived : List Clause) (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause))) (c d : Clause) (newStep : ResStep)
    (hInv : RemapInv v val origDerived newLines remap)
    (hSub : clauseSubsumes d (filterOutVar v c) = true) :
    RemapInv v val (origDerived ++ [c]) (newLines ++ [(d, newStep)])
      (remap ++ [some (newLines.length, d)]) := by
  refine ⟨by simp [List.length_append, hInv.1], ?_⟩
  intro idx cj hNth hNo
  cases nthClause_append_inv_singleton origDerived c idx cj hNth with
  | inl hLast =>
    rw [hLast.1, hInv.1, nthRemap_append_exact, clausesOf_append]
    have hClLen : (clausesOf newLines).length = newLines.length := clausesOf_length newLines
    refine ⟨newLines.length, d, rfl, ?_, ?_⟩
    · rw [← hClLen]
      exact nthClause_append_exact (clausesOf newLines) [] d
    · rw [hLast.2]
      exact hSub
  | inr hOld =>
    have hLt : idx < remap.length := by
      rw [← hInv.1]; exact nthClause_lt_length origDerived idx cj hOld
    rw [nthRemap_append_left remap [some (newLines.length, d)] idx hLt, clausesOf_append]
    obtain ⟨jNew, dj, hR, hN, hS⟩ := hInv.2 idx cj hOld hNo
    exact ⟨jNew, dj, hR, nthClause_append_left (clausesOf newLines) [d] jNew dj hN, hS⟩

private theorem ble_width_mono (minW : Nat) (d c : Clause) (hLe : width d ≤ width c) :
    (if Nat.ble minW (width d) then 1 else 0) ≤ (if Nat.ble minW (width c) then 1 else 0) := by
  cases hD : Nat.ble minW (width d) with
  | false => exact Nat.zero_le _
  | true =>
    have hMinLeC : minW ≤ width c := Nat.le_trans ((nat_ble_iff_le _ _).1 hD) hLe
    rw [(nat_ble_iff_le _ _).2 hMinLeC]
    exact Nat.le_refl 1

private theorem restrictDAGStep_correct (v : Nat) (val : Bool) (minW : Nat) (F : CNF)
    (origDerived : List Clause) (newLines : List (Clause × ResStep))
    (remap : List (Option (Nat × Clause))) (c : Clause) (step : ResStep)
    (hInv : RemapInv v val origDerived newLines remap)
    (hNewVal : validLinesAux (restrictCNF v val F) [] newLines = true)
    (hStep : validStep F origDerived c step = true) :
    let res := restrictDAGStep v val F newLines remap c step
    validLinesAux (restrictCNF v val F) [] res.1 = true ∧
    RemapInv v val (origDerived ++ [c]) res.1 (remap ++ [res.2]) ∧
    (hasLit v val c = false →
      ∃ myIdx d, res.2 = some (myIdx, d) ∧
        nthClause (clausesOf res.1) myIdx = some d ∧
        clauseSubsumes d (filterOutVar v c) = true) ∧
    (∀ bIdx dPrev, nthClause (clausesOf newLines) bIdx = some dPrev →
      nthClause (clausesOf res.1) bIdx = some dPrev) ∧
    dagWidth res.1 ≤ Nat.max (dagWidth newLines) (width c) ∧
    res.1.length ≤ newLines.length + 1 ∧
    countWideClauses minW (clausesOf res.1) +
      (if Nat.ble minW (width c) && hasLit v val (dedupClause c) then 1 else 0) ≤
      countWideClauses minW (clausesOf newLines) +
      (if Nat.ble minW (width c) then 1 else 0) := by
  dsimp only [restrictDAGStep]
  cases hSatC : hasLit v val c with
  | true =>
    simp only [↓reduceIte]
    have hDedupTrue : hasLit v val (dedupClause c) = true := by
      rw [hasLit_dedupClause]; exact hSatC
    refine ⟨hNewVal,
      remapInv_preserve_no_emit v val origDerived newLines remap c none hInv
        (fun hF => by rw [hSatC] at hF; nomatch hF),
      (fun hF => Bool.noConfusion hF),
      fun _ _ h => h,
      Nat.le_max_left _ _,
      Nat.le_add_right _ 1,
      ?_⟩
    rw [hDedupTrue, Bool.and_true]
    exact Nat.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hDedupFalse : hasLit v val (dedupClause c) = false := by
      rw [hasLit_dedupClause]; exact hSatC
    cases step with
    | ax idx =>
      dsimp only [validStep] at hStep
      cases hNth : nthClause F idx with
      | none => rw [hNth] at hStep; nomatch hStep
      | some axC =>
        rw [hNth] at hStep
        have hcEq : c = axC := beq_iff_eq.1 hStep
        have hNoAx : hasLit v val axC = false := by rw [← hcEq]; exact hSatC
        obtain ⟨rIdx, hOpt, hRNth⟩ := findRestrictedAxOpt_correct v val F idx axC hNth hNoAx
        have hFindEq : findRestrictedAx v val F idx = (rIdx, filterOutVar v axC) := by
          dsimp only [findRestrictedAx]; rw [hOpt]
        dsimp only
        rw [hFindEq]
        dsimp only
        let rc := filterOutVar v axC
        have hStepNew : validStep (restrictCNF v val F) (clausesOf newLines) rc (.ax rIdx) = true := by
          simp [validStep, hRNth, rc]
        have hNewVal' : validLinesAux (restrictCNF v val F) [] (newLines ++ [(rc, .ax rIdx)]) = true := by
          rw [validLinesAux_append, List.nil_append]
          simp only [hNewVal, validLinesAux, hStepNew, Bool.and_self]
        have hSubRc : clauseSubsumes rc (filterOutVar v c) = true := by
          rw [hcEq]; exact clauseSubsumes_refl rc
        have hInv' := remapInv_preserve_emit v val origDerived newLines remap c rc (.ax rIdx)
          hInv hSubRc
        have hEntryNth : nthClause (clausesOf (newLines ++ [(rc, .ax rIdx)])) newLines.length = some rc := by
          rw [clausesOf_append, ← clausesOf_length newLines]
          exact nthClause_append_exact (clausesOf newLines) [] rc
        have hWRc : width rc ≤ width c := by
          rw [hcEq]; exact width_filterOutVar_le v axC
        refine ⟨hNewVal', hInv',
          fun _ => ⟨newLines.length, rc, rfl, hEntryNth, hSubRc⟩,
          fun bIdx dPrev hP => by
            rw [clausesOf_append]
            exact nthClause_append_left (clausesOf newLines) [rc] bIdx dPrev hP,
          ?_, ?_, ?_⟩
        · rw [dagWidth_append]
          simp only [dagWidth, Nat.max_zero]
          exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans hWRc (Nat.le_max_right _ _)⟩
        · simp [List.length_append]
        · rw [hDedupFalse, Bool.and_false, clausesOf_append, countWideClauses_append]
          dsimp only [clausesOf, countWideClauses]
          simp only [Nat.add_zero]
          exact Nat.add_le_add_left (ble_width_mono minW rc c hWRc) _
    | res pivot lIdx rIdx =>
      dsimp only [validStep] at hStep
      cases hLNth : nthClause origDerived lIdx with
      | none => rw [hLNth] at hStep; nomatch hStep
      | some cL =>
        rw [hLNth] at hStep
        cases hRNth : nthClause origDerived rIdx with
        | none => rw [hRNth] at hStep; nomatch hStep
        | some cR =>
          rw [hRNth] at hStep
          have hRes := hStep
          simp only [isResolvent, Bool.and_eq_true] at hRes
          dsimp only
          cases hpv : (pivot == v) with
          | true =>
            have hEqPV : pivot = v := (beq_iff_eq_nat pivot v).1 hpv
            subst hEqPV
            simp only [↓reduceIte]
            cases val with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hNoL : hasLit pivot false cL = false :=
                isResolvent_no_opp_left pivot cL cR c hStep
              obtain ⟨lNew, dL, hRemL, hNthDL, hSubDL⟩ := hInv.2 lIdx cL hLNth hNoL
              have hSubFL : clauseSubsumes (filterOutVar pivot cL) (filterOutVar pivot c) = true := by
                apply clauseSubsumes_of_forall
                intro u pol hInFL
                obtain ⟨hNe, hInCL⟩ := (hasLit_filterOutVar_iff pivot u pol cL).1 hInFL
                cases subsetLitsExcept_imp pivot true cL c u pol hRes.1.1.2 hInCL with
                | inl hEq => exact False.elim (hNe hEq.1)
                | inr hInC => exact (hasLit_filterOutVar_iff pivot u pol c).2 ⟨hNe, hInC⟩
              have hSubDLC : clauseSubsumes dL (filterOutVar pivot c) = true :=
                clauseSubsumes_trans dL (filterOutVar pivot cL) (filterOutVar pivot c) hSubDL hSubFL
              rw [hRemL]
              refine ⟨hNewVal,
                remapInv_preserve_no_emit pivot false origDerived newLines remap c (some (lNew, dL))
                  hInv (fun _ => ⟨lNew, dL, rfl, hNthDL, hSubDLC⟩),
                fun _ => ⟨lNew, dL, rfl, hNthDL, hSubDLC⟩,
                fun _ _ h => h,
                Nat.le_max_left _ _,
                Nat.le_add_right _ 1,
                ?_⟩
              rw [hDedupFalse, Bool.and_false]
              simp [Nat.le_add_right]
            | true =>
              simp only [↓reduceIte]
              have hNoR : hasLit pivot true cR = false :=
                isResolvent_no_opp_right pivot cL cR c hStep
              obtain ⟨rNew, dR, hRemR, hNthDR, hSubDR⟩ := hInv.2 rIdx cR hRNth hNoR
              have hSubFR : clauseSubsumes (filterOutVar pivot cR) (filterOutVar pivot c) = true := by
                apply clauseSubsumes_of_forall
                intro u pol hInFR
                obtain ⟨hNe, hInCR⟩ := (hasLit_filterOutVar_iff pivot u pol cR).1 hInFR
                cases subsetLitsExcept_imp pivot false cR c u pol hRes.1.2 hInCR with
                | inl hEq => exact False.elim (hNe hEq.1)
                | inr hInC => exact (hasLit_filterOutVar_iff pivot u pol c).2 ⟨hNe, hInC⟩
              have hSubDRC : clauseSubsumes dR (filterOutVar pivot c) = true :=
                clauseSubsumes_trans dR (filterOutVar pivot cR) (filterOutVar pivot c) hSubDR hSubFR
              rw [hRemR]
              refine ⟨hNewVal,
                remapInv_preserve_no_emit pivot true origDerived newLines remap c (some (rNew, dR))
                  hInv (fun _ => ⟨rNew, dR, rfl, hNthDR, hSubDRC⟩),
                fun _ => ⟨rNew, dR, rfl, hNthDR, hSubDRC⟩,
                fun _ _ h => h,
                Nat.le_max_left _ _,
                Nat.le_add_right _ 1,
                ?_⟩
              rw [hDedupFalse, Bool.and_false]
              simp [Nat.le_add_right]
          | false =>
            have hNePV : pivot ≠ v := (beq_false_iff_ne_nat pivot v).1 hpv
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hNoL : hasLit v val cL = false := by
              cases hHas : hasLit v val cL with
              | false => rfl
              | true =>
                cases subsetLitsExcept_imp pivot true cL c v val hRes.1.1.2 hHas with
                | inl hEq => exact False.elim (hNePV hEq.1.symm)
                | inr hInC => rw [hSatC] at hInC; nomatch hInC
            have hNoR : hasLit v val cR = false := by
              cases hHas : hasLit v val cR with
              | false => rfl
              | true =>
                cases subsetLitsExcept_imp pivot false cR c v val hRes.1.2 hHas with
                | inl hEq => exact False.elim (hNePV hEq.1.symm)
                | inr hInC => rw [hSatC] at hInC; nomatch hInC
            obtain ⟨lNew, dL, hRemL, hNthDL, hSubDL⟩ := hInv.2 lIdx cL hLNth hNoL
            obtain ⟨rNew, dR, hRemR, hNthDR, hSubDR⟩ := hInv.2 rIdx cR hRNth hNoR
            rw [hRemL, hRemR]
            dsimp only
            cases hLPiv : hasLit pivot true dL with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hSubDLC : clauseSubsumes dL (filterOutVar v c) = true := by
                apply clauseSubsumes_of_forall
                intro u pol hInDL
                have hInFL := clauseSubsumes_hasLit _ _ u pol hSubDL hInDL
                obtain ⟨hNeUV, hInCL⟩ := (hasLit_filterOutVar_iff v u pol cL).1 hInFL
                cases subsetLitsExcept_imp pivot true cL c u pol hRes.1.1.2 hInCL with
                | inl hEq => rw [hEq.1, hEq.2, hLPiv] at hInDL; nomatch hInDL
                | inr hInC => exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInC⟩
              refine ⟨hNewVal,
                remapInv_preserve_no_emit v val origDerived newLines remap c (some (lNew, dL))
                  hInv (fun _ => ⟨lNew, dL, rfl, hNthDL, hSubDLC⟩),
                fun _ => ⟨lNew, dL, rfl, hNthDL, hSubDLC⟩,
                fun _ _ h => h,
                Nat.le_max_left _ _,
                Nat.le_add_right _ 1,
                ?_⟩
              rw [hDedupFalse, Bool.and_false]
              simp [Nat.le_add_right]
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hRPiv : hasLit pivot false dR with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                have hSubDRC : clauseSubsumes dR (filterOutVar v c) = true := by
                  apply clauseSubsumes_of_forall
                  intro u pol hInDR
                  have hInFR := clauseSubsumes_hasLit _ _ u pol hSubDR hInDR
                  obtain ⟨hNeUV, hInCR⟩ := (hasLit_filterOutVar_iff v u pol cR).1 hInFR
                  cases subsetLitsExcept_imp pivot false cR c u pol hRes.1.2 hInCR with
                  | inl hEq => rw [hEq.1, hEq.2, hRPiv] at hInDR; nomatch hInDR
                  | inr hInC => exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInC⟩
                refine ⟨hNewVal,
                  remapInv_preserve_no_emit v val origDerived newLines remap c (some (rNew, dR))
                    hInv (fun _ => ⟨rNew, dR, rfl, hNthDR, hSubDRC⟩),
                  fun _ => ⟨rNew, dR, rfl, hNthDR, hSubDRC⟩,
                  fun _ _ h => h,
                  Nat.le_max_left _ _,
                  Nat.le_add_right _ 1,
                  ?_⟩
                rw [hDedupFalse, Bool.and_false]
                simp [Nat.le_add_right]
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hLNoOpp : hasLit pivot false dL = false := by
                  cases h : hasLit pivot false dL with
                  | false => rfl
                  | true =>
                    have hInFL := clauseSubsumes_hasLit _ _ pivot false hSubDL h
                    have hInCL := ((hasLit_filterOutVar_iff v pivot false cL).1 hInFL).2
                    rw [isResolvent_no_opp_left pivot cL cR c hStep] at hInCL
                    nomatch hInCL
                have hRNoOpp : hasLit pivot true dR = false := by
                  cases h : hasLit pivot true dR with
                  | false => rfl
                  | true =>
                    have hInFR := clauseSubsumes_hasLit _ _ pivot true hSubDR h
                    have hInCR := ((hasLit_filterOutVar_iff v pivot true cR).1 hInFR).2
                    rw [isResolvent_no_opp_right pivot cL cR c hStep] at hInCR
                    nomatch hInCR
                let dRes := filterOutVar pivot dL ++ filterOutVar pivot dR
                have hResNew : isResolvent pivot dL dR dRes = true :=
                  isResolvent_construct pivot dL dR hLPiv hLNoOpp hRPiv hRNoOpp
                have hStepNew :
                    validStep (restrictCNF v val F) (clausesOf newLines) dRes
                      (.res pivot lNew rNew) = true := by
                  simp [validStep, hNthDL, hNthDR, hResNew]
                have hNewVal' :
                    validLinesAux (restrictCNF v val F) []
                      (newLines ++ [(dRes, .res pivot lNew rNew)]) = true := by
                  rw [validLinesAux_append, List.nil_append]
                  simp only [hNewVal, validLinesAux, hStepNew, Bool.and_self]
                have hSubRes : clauseSubsumes dRes (filterOutVar v c) = true := by
                  apply clauseSubsumes_of_forall
                  intro u pol hInDRes
                  simp only [dRes, hasLit_append, Bool.or_eq_true] at hInDRes
                  cases hInDRes with
                  | inl hInFDL =>
                    obtain ⟨hNeUP, hInDL⟩ := (hasLit_filterOutVar_iff pivot u pol dL).1 hInFDL
                    have hInFL := clauseSubsumes_hasLit _ _ u pol hSubDL hInDL
                    obtain ⟨hNeUV, hInCL⟩ := (hasLit_filterOutVar_iff v u pol cL).1 hInFL
                    cases subsetLitsExcept_imp pivot true cL c u pol hRes.1.1.2 hInCL with
                    | inl hEq => exact False.elim (hNeUP hEq.1)
                    | inr hInC => exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInC⟩
                  | inr hInFDR =>
                    obtain ⟨hNeUP, hInDR⟩ := (hasLit_filterOutVar_iff pivot u pol dR).1 hInFDR
                    have hInFR := clauseSubsumes_hasLit _ _ u pol hSubDR hInDR
                    obtain ⟨hNeUV, hInCR⟩ := (hasLit_filterOutVar_iff v u pol cR).1 hInFR
                    cases subsetLitsExcept_imp pivot false cR c u pol hRes.1.2 hInCR with
                    | inl hEq => exact False.elim (hNeUP hEq.1)
                    | inr hInC => exact (hasLit_filterOutVar_iff v u pol c).2 ⟨hNeUV, hInC⟩
                have hInv' := remapInv_preserve_emit v val origDerived newLines remap
                  c dRes (.res pivot lNew rNew) hInv hSubRes
                have hEntryNth :
                    nthClause (clausesOf (newLines ++ [(dRes, .res pivot lNew rNew)]))
                      newLines.length = some dRes := by
                  rw [clausesOf_append, ← clausesOf_length newLines]
                  exact nthClause_append_exact (clausesOf newLines) [] dRes
                have hWDRes : width dRes ≤ width c :=
                  Nat.le_trans (clauseSubsumes_width_le dRes (filterOutVar v c) hSubRes)
                    (width_filterOutVar_le v c)
                refine ⟨hNewVal', hInv',
                  fun _ => ⟨newLines.length, dRes, rfl, hEntryNth, hSubRes⟩,
                  fun bIdx dPrev hP => by
                    rw [clausesOf_append]
                    exact nthClause_append_left (clausesOf newLines) [dRes] bIdx dPrev hP,
                  ?_, ?_, ?_⟩
                · rw [dagWidth_append]
                  simp only [dagWidth, Nat.max_zero]
                  exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans hWDRes (Nat.le_max_right _ _)⟩
                · simp [List.length_append]
                · rw [hDedupFalse, Bool.and_false, clausesOf_append, countWideClauses_append]
                  dsimp only [clausesOf, countWideClauses]
                  simp only [Nat.add_zero]
                  exact Nat.add_le_add_left (ble_width_mono minW dRes c hWDRes) _

private theorem restrictDAGLoop_correct (v : Nat) (val : Bool) (minW : Nat) (F : CNF) :
    ∀ (remaining : List (Clause × ResStep))
      (origDerived : List Clause)
      (newLines : List (Clause × ResStep))
      (remap : List (Option (Nat × Clause)))
      (lastEntry : Option (Nat × Clause)),
      RemapInv v val origDerived newLines remap →
      validLinesAux (restrictCNF v val F) [] newLines = true →
      validLinesAux F origDerived remaining = true →
      endsWithEmpty remaining = true →
      let out := restrictDAGLoop v val F newLines remap lastEntry remaining
      validLinesAux (restrictCNF v val F) [] out.1 = true ∧
      (∃ botIdx, out.2 = some (botIdx, emptyClause) ∧
        nthClause (clausesOf out.1) botIdx = some emptyClause) ∧
      dagWidth out.1 ≤ Nat.max (dagWidth newLines) (dagWidth remaining) ∧
      out.1.length ≤ newLines.length + remaining.length ∧
      countWideClauses minW (clausesOf out.1) +
        litHitWideCount minW v val (clausesOf remaining) ≤
        countWideClauses minW (clausesOf newLines) +
        countWideClauses minW (clausesOf remaining)
  | [], _, _, _, _, _, _, _, hEnd => nomatch hEnd
  | (c, step) :: rest, origDerived, newLines, remap, _, hInv, hNewVal, hRemVal, hEnd => by
    simp only [validLinesAux, Bool.and_eq_true] at hRemVal
    obtain ⟨hVal1, hInv1, hEntry1, _, hW1, hLen1, hWide1⟩ :=
      restrictDAGStep_correct v val minW F origDerived newLines remap c step
        hInv hNewVal hRemVal.1
    let stepRes := restrictDAGStep v val F newLines remap c step
    cases rest with
    | nil =>
      dsimp only [endsWithEmpty] at hEnd
      have hcBot : c = emptyClause := beq_iff_eq.1 hEnd
      have hNoBot : hasLit v val c = false := by rw [hcBot]; rfl
      obtain ⟨botIdx, dBot, hEBot, hNthBot, hSubBot⟩ := hEntry1 hNoBot
      have hdBotEq : dBot = emptyClause := by
        rw [hcBot] at hSubBot
        exact clauseSubsumes_empty_eq dBot hSubBot
      rw [hdBotEq] at hEBot hNthBot
      dsimp only [restrictDAGLoop]
      refine ⟨hVal1, ⟨botIdx, hEBot, hNthBot⟩, ?_, ?_, ?_⟩
      · simp only [dagWidth, Nat.max_zero]
        exact hW1
      · simp only [List.length_cons, List.length_nil]
        exact hLen1
      · dsimp only [clausesOf, litHitWideCount, countWideClauses]
        simp only [Nat.add_zero]
        exact hWide1
    | cons hd2 tl2 =>
      dsimp only [endsWithEmpty] at hEnd
      obtain ⟨hValOut, hBotOut, hWOut, hLenOut, hWideOut⟩ :=
        restrictDAGLoop_correct v val minW F (hd2 :: tl2) (origDerived ++ [c])
          stepRes.1 (remap ++ [stepRes.2]) stepRes.2
          hInv1 hVal1 hRemVal.2 hEnd
      dsimp only [restrictDAGLoop]
      refine ⟨hValOut, hBotOut, ?_, ?_, ?_⟩
      · apply Nat.le_trans hWOut
        dsimp only [dagWidth]
        apply Nat.max_le.2
        refine ⟨Nat.le_trans hW1 (Nat.max_le.2
          ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩),
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
      · apply Nat.le_trans hLenOut
        have h1 := Nat.add_le_add_right hLen1 (hd2 :: tl2).length
        have hLenEq : (newLines.length + 1) + (hd2 :: tl2).length =
            newLines.length + ((c, step) :: hd2 :: tl2).length := by
          simp only [List.length_cons]
          rw [Nat.add_assoc, Nat.add_comm 1]
        rw [hLenEq] at h1
        exact h1
      · dsimp only [clausesOf, litHitWideCount, countWideClauses]
        let hitC := if Nat.ble minW (width c) && hasLit v val (dedupClause c) then 1 else 0
        let wideC := if Nat.ble minW (width c) then 1 else 0
        let hitRest := litHitWideCount minW v val (clausesOf (hd2 :: tl2))
        let wideRest := countWideClauses minW (clausesOf (hd2 :: tl2))
        let wideNew := countWideClauses minW (clausesOf newLines)
        let wideStep := countWideClauses minW (clausesOf stepRes.1)
        let wideOut := countWideClauses minW (clausesOf (restrictDAGLoop v val F stepRes.1 (remap ++ [stepRes.2]) stepRes.2 (hd2 :: tl2)).1)
        change wideOut + (hitC + hitRest) ≤ wideNew + (wideC + wideRest)
        have hA : wideOut + hitRest + hitC ≤ (wideStep + wideRest) + hitC :=
          Nat.add_le_add_right hWideOut hitC
        have hB : (wideStep + hitC) + wideRest ≤ (wideNew + wideC) + wideRest :=
          Nat.add_le_add_right hWide1 wideRest
        have hRearr1 : wideOut + (hitC + hitRest) = wideOut + hitRest + hitC := by
          rw [← Nat.add_assoc, Nat.add_assoc wideOut, Nat.add_comm hitC hitRest, ← Nat.add_assoc]
        have hRearr2 : (wideStep + wideRest) + hitC = (wideStep + hitC) + wideRest := by
          rw [Nat.add_assoc, Nat.add_comm wideRest hitC, ← Nat.add_assoc]
        have hRearr3 : (wideNew + wideC) + wideRest = wideNew + (wideC + wideRest) :=
          Nat.add_assoc _ _ _
        rw [hRearr1]
        apply Nat.le_trans hA
        rw [hRearr2, ← hRearr3]
        exact hB

/-- Theorem 7 (Astra Subclause-Forwarding `restrictDAG` Compiler & Wide-Clause Elimination): -/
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
  simp only [validRefutation, Bool.and_eq_true] at hValid
  have hInitInv : RemapInv v val [] [] [] := ⟨rfl, fun _ _ h => nomatch h⟩
  obtain ⟨hValOut, ⟨botIdx, hLastEq, hNthBot⟩, hWOut, hLenOut, hWideOut⟩ :=
    restrictDAGLoop_correct v val minW F lines [] [] [] none
      hInitInv rfl hValid.1 hValid.2
  dsimp only [restrictDAG]
  rw [hLastEq]
  dsimp only [dagWidth, List.length_nil, clausesOf, countWideClauses] at hWOut hLenOut hWideOut
  rw [Nat.zero_add] at hLenOut hWideOut
  have hWOut' : dagWidth (restrictDAGLoop v val F [] [] none lines).1 ≤ dagWidth lines := by
    have hZeroMax : Nat.max 0 (dagWidth lines) = dagWidth lines := Nat.zero_max (dagWidth lines)
    rw [hZeroMax] at hWOut
    exact hWOut
  let outLines := (restrictDAGLoop v val F [] [] none lines).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [validRefutation, Bool.and_eq_true]
    exact ⟨takeLines_validLinesAux (restrictCNF v val F) (botIdx + 1) outLines [] hValOut,
      takeLines_endsWithEmpty outLines botIdx hNthBot⟩
  · exact Nat.le_trans (takeLines_dagWidth_le (botIdx + 1) outLines) hWOut'
  · exact Nat.le_trans (takeLines_length_le (botIdx + 1) outLines) hLenOut
  · exact Nat.le_trans
      (Nat.add_le_add_right (takeLines_countWide_le minW (botIdx + 1) outLines) _)
      hWideOut

-- Pigeonhole Greedy High-Degree Literal Selection (Theorem 8):

private def sumLitHitsBelow (minW : Nat) (cs : List Clause) : Nat → Nat
  | 0 => 0
  | v + 1 =>
    (litHitWideCount minW v false cs + litHitWideCount minW v true cs) +
    sumLitHitsBelow minW cs v

private theorem bestPolForVar_spec (minW v : Nat) (cs : List Clause) :
    let res := bestPolForVar minW v cs
    res.1.1 = v ∧
    litHitWideCount minW res.1.1 res.1.2 cs = res.2 ∧
    litHitWideCount minW v false cs ≤ res.2 ∧
    litHitWideCount minW v true cs ≤ res.2 := by
  cases hBle : Nat.ble (litHitWideCount minW v true cs) (litHitWideCount minW v false cs) with
  | true =>
    have hEq : bestPolForVar minW v cs = ((v, false), litHitWideCount minW v false cs) := by
      simp [bestPolForVar, hBle]
    dsimp only
    rw [hEq]
    exact ⟨rfl, rfl, Nat.le_refl _, (nat_ble_iff_le _ _).1 hBle⟩
  | false =>
    have hEq : bestPolForVar minW v cs = ((v, true), litHitWideCount minW v true cs) := by
      simp [bestPolForVar, hBle]
    have hLt : litHitWideCount minW v false cs < litHitWideCount minW v true cs :=
      Nat.lt_of_not_le (fun hLe => by
        rw [(nat_ble_iff_le _ _).2 hLe] at hBle; nomatch hBle)
    dsimp only
    rw [hEq]
    exact ⟨rfl, rfl, Nat.le_of_lt hLt, Nat.le_refl _⟩

private theorem selectMaxHitAux_spec (minW : Nat) (cs : List Clause) :
    ∀ (k : Nat), 1 ≤ k →
      let res := selectMaxHitAux minW cs k
      res.1.1 < k ∧
      litHitWideCount minW res.1.1 res.1.2 cs = res.2 ∧
      (∀ v, v < k →
        litHitWideCount minW v false cs ≤ res.2 ∧
        litHitWideCount minW v true cs ≤ res.2)
  | 0, hk => nomatch hk
  | 1, _ => by
    obtain ⟨hV, hEq, hF, hT⟩ := bestPolForVar_spec minW 0 cs
    dsimp only [selectMaxHitAux]
    refine ⟨by rw [hV]; decide, hEq, ?_⟩
    intro v hv
    cases v with
    | zero => exact ⟨hF, hT⟩
    | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hv))
  | k' + 2, _ => by
    obtain ⟨hPrevLt, hPrevEq, hPrevAll⟩ :=
      selectMaxHitAux_spec minW cs (k' + 1) (Nat.succ_le_succ (Nat.zero_le k'))
    obtain ⟨hCurV, hCurEq, hCurF, hCurT⟩ := bestPolForVar_spec minW (k' + 1) cs
    let prev := selectMaxHitAux minW cs (k' + 1)
    let cur := bestPolForVar minW (k' + 1) cs
    dsimp only [selectMaxHitAux]
    cases hBle : Nat.ble cur.2 prev.2 with
    | true =>
      simp only [↓reduceIte]
      have hCurLePrev : cur.2 ≤ prev.2 := (nat_ble_iff_le _ _).1 hBle
      refine ⟨Nat.lt_succ_of_lt hPrevLt, hPrevEq, ?_⟩
      intro v hv
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
      | inl hEq =>
        rw [hEq]
        exact ⟨Nat.le_trans hCurF hCurLePrev, Nat.le_trans hCurT hCurLePrev⟩
      | inr hLt =>
        exact hPrevAll v hLt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPrevLtCur : prev.2 < cur.2 :=
        Nat.lt_of_not_le (fun hLe => by
          rw [(nat_ble_iff_le _ _).2 hLe] at hBle; nomatch hBle)
      have hPrevLeCur : prev.2 ≤ cur.2 := Nat.le_of_lt hPrevLtCur
      refine ⟨by rw [hCurV]; exact Nat.lt_succ_self (k' + 1), hCurEq, ?_⟩
      intro v hv
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
      | inl hEq =>
        rw [hEq]
        exact ⟨hCurF, hCurT⟩
      | inr hLt =>
        obtain ⟨hVF, hVT⟩ := hPrevAll v hLt
        exact ⟨Nat.le_trans hVF hPrevLeCur, Nat.le_trans hVT hPrevLeCur⟩

private theorem sumLitHitsBelow_le_two_mul_max (minW : Nat) (cs : List Clause) (M : Nat) :
    ∀ (k : Nat),
      (∀ v, v < k →
        litHitWideCount minW v false cs ≤ M ∧
        litHitWideCount minW v true cs ≤ M) →
      sumLitHitsBelow minW cs k ≤ (2 * k) * M
  | 0, _ => by
    dsimp only [sumLitHitsBelow]
    exact Nat.zero_le _
  | v + 1, hAll => by
    dsimp only [sumLitHitsBelow]
    obtain ⟨hF, hT⟩ := hAll v (Nat.lt_succ_self v)
    have hIH := sumLitHitsBelow_le_two_mul_max minW cs M v
      (fun u hu => hAll u (Nat.lt_succ_of_lt hu))
    have hSumLe :
        (litHitWideCount minW v false cs + litHitWideCount minW v true cs) +
          sumLitHitsBelow minW cs v ≤
        (M + M) + (2 * v) * M :=
      Nat.add_le_add (Nat.add_le_add hF hT) hIH
    have hArith : (M + M) + (2 * v) * M = (2 * (v + 1)) * M := by
      have h2M : M + M = 2 * M := (Nat.two_mul M).symm
      rw [h2M, Nat.mul_add 2 v 1, Nat.mul_one, Nat.add_mul (2 * v) 2 M, Nat.add_comm (2 * M)]
    rw [← hArith]
    exact hSumLe

private theorem sumLitHitsBelow_cons (minW : Nat) (c : Clause) (cs : List Clause) :
    ∀ (k : Nat),
      sumLitHitsBelow minW (c :: cs) k =
        sumLitHitsBelow minW [c] k + sumLitHitsBelow minW cs k
  | 0 => rfl
  | v + 1 => by
    dsimp only [sumLitHitsBelow, litHitWideCount]
    rw [sumLitHitsBelow_cons minW c cs v, Nat.add_zero, Nat.add_zero]
    let a1 := if Nat.ble minW (width c) && hasLit v false (dedupClause c) then 1 else 0
    let b1 := litHitWideCount minW v false cs
    let a2 := if Nat.ble minW (width c) && hasLit v true (dedupClause c) then 1 else 0
    let b2 := litHitWideCount minW v true cs
    let s1 := sumLitHitsBelow minW [c] v
    let s2 := sumLitHitsBelow minW cs v
    change ((a1 + b1) + (a2 + b2)) + (s1 + s2) = ((a1 + a2) + s1) + ((b1 + b2) + s2)
    rw [Nat.add_assoc a1 b1 (a2 + b2), ← Nat.add_assoc b1 a2 b2,
        Nat.add_comm b1 a2, Nat.add_assoc a2 b1 b2, ← Nat.add_assoc a1 a2 (b1 + b2),
        Nat.add_assoc (a1 + a2) (b1 + b2) (s1 + s2),
        ← Nat.add_assoc (b1 + b2) s1 s2, Nat.add_comm (b1 + b2) s1,
        Nat.add_assoc s1 (b1 + b2) s2, ← Nat.add_assoc (a1 + a2) s1 ((b1 + b2) + s2)]

private theorem single_clause_countVars_le_sumLitHits (minW : Nat) (c : Clause)
    (hWide : Nat.ble minW (width c) = true) :
    ∀ (k : Nat), countVarsBelow k c ≤ sumLitHitsBelow minW [c] k
  | 0 => Nat.le_refl 0
  | v + 1 => by
    dsimp only [countVarsBelow, sumLitHitsBelow, litHitWideCount]
    rw [Nat.add_zero, Nat.add_zero, hWide, Bool.true_and, Bool.true_and,
        hasLit_dedupClause, hasLit_dedupClause]
    have hBit : ∀ (x y : Bool),
        (if (x || y) then 1 else 0) ≤ (if y then 1 else 0) + (if x then 1 else 0) := by
      intro x y; cases x <;> cases y <;> decide
    exact Nat.add_le_add (hBit (hasLit v true c) (hasLit v false c))
      (single_clause_countVars_le_sumLitHits minW c hWide v)

private theorem wide_mul_le_sumLitHitsBelow (nVars minW : Nat) :
    ∀ (cs : List Clause),
      allClausesVarsBelow nVars cs = true →
      countWideClauses minW cs * minW ≤ sumLitHitsBelow minW cs nVars
  | [], _ => by
    dsimp only [countWideClauses]
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | c :: cs, hVars => by
    simp only [allClausesVarsBelow, Bool.and_eq_true] at hVars
    rw [sumLitHitsBelow_cons minW c cs nVars]
    dsimp only [countWideClauses]
    rw [Nat.add_mul]
    apply Nat.add_le_add _ (wide_mul_le_sumLitHitsBelow nVars minW cs hVars.2)
    cases hWide : Nat.ble minW (width c) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      have hMinLeW : minW ≤ width c := (nat_ble_iff_le _ _).1 hWide
      rw [width_eq_countVarsBelow nVars c hVars.1] at hMinLeW
      exact Nat.le_trans hMinLeW (single_clause_countVars_le_sumLitHits minW c hWide nVars)

/-- Theorem 8 (Deduplicated High-Degree Pigeonhole Incidence & Greedy DAG Restriction Step): -/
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
  refine ⟨fun c => ⟨listNoDupLits_dedupClause c, width_dedupClause c⟩, ?_⟩
  let cs := clausesOf lines
  obtain ⟨hBestLt, hBestEq, hBestAll⟩ := selectMaxHitAux_spec minW cs nVars hn
  let best := selectMaxHitLiteral nVars minW cs
  have hBestPair : best = (selectMaxHitAux minW cs nVars).1 := rfl
  obtain ⟨hRestVal, _, _, hWideDrop⟩ :=
    restrict_dag_preserves_refutation_and_kills_satisfied_wide_clauses
      best.1 best.2 minW F lines hValid
  have hPigeon :
      countWideClauses minW cs * minW ≤ (2 * nVars) * litHitWideCount minW best.1 best.2 cs := by
    have hLo := wide_mul_le_sumLitHitsBelow nVars minW cs hVars
    have hHi := sumLitHitsBelow_le_two_mul_max minW cs (selectMaxHitAux minW cs nVars).2
      nVars hBestAll
    rw [← hBestEq] at hHi
    exact Nat.le_trans hLo hHi
  exact ⟨hBestLt, hRestVal, hPigeon, hWideDrop⟩

-- ============================================================================
-- SECTION F: Structural `O(|V|)` Tseitin BSW Engine & Expander Families (Theorems 9–14)
-- ============================================================================

private theorem endsWithEmpty_mem :
    ∀ (lines : List (Clause × ResStep)),
      endsWithEmpty lines = true → ∃ step, (emptyClause, step) ∈ lines
  | [], h => nomatch h
  | [(c, step)], h => by
    dsimp only [endsWithEmpty] at h
    have hc : c = [] := beq_iff_eq.1 h
    rw [hc]
    exact ⟨step, List.Mem.head _⟩
  | _ :: hd2 :: tl, h => by
    dsimp only [endsWithEmpty] at h
    obtain ⟨step, hMem⟩ := endsWithEmpty_mem (hd2 :: tl) h
    exact ⟨step, List.Mem.tail _ hMem⟩

private theorem bsw_prefix_dichotomy
    (F : CNF) (mu : Clause → Nat) (s : Nat)
    (hs : 1 ≤ s)
    (hAx : ∀ c ∈ F, mu c ≤ 1)
    (hSub : ∀ pivot cL cR c, isResolvent pivot cL cR c = true → mu c ≤ mu cL + mu cR) :
    ∀ (remaining : List (Clause × ResStep)) (derived : List Clause),
      (∀ d ∈ derived, mu d ≤ s) →
      validLinesAux F derived remaining = true →
      (∀ line ∈ remaining, mu line.1 ≤ s) ∨
      (∃ line ∈ remaining, s < mu line.1 ∧ mu line.1 ≤ s + s)
  | [], _, _, _ => Or.inl (fun _ h => nomatch h)
  | (c, step) :: rest, derived, hDerLe, hLines => by
    simp only [validLinesAux, Bool.and_eq_true] at hLines
    cases nat_le_or_gt (mu c) s with
    | inl hLeS =>
      have hDerNext : ∀ d ∈ derived ++ [c], mu d ≤ s := by
        intro d hd
        cases List.mem_append.1 hd with
        | inl hOld => exact hDerLe d hOld
        | inr hNew =>
          cases hNew with
          | head => exact hLeS
          | tail _ hNil => nomatch hNil
      cases bsw_prefix_dichotomy F mu s hs hAx hSub rest (derived ++ [c]) hDerNext hLines.2 with
      | inl hAllRest =>
        left
        intro line hMem
        cases hMem with
        | head => exact hLeS
        | tail _ hTail => exact hAllRest line hTail
      | inr hWitRest =>
        right
        obtain ⟨line, hMem, hBounds⟩ := hWitRest
        exact ⟨line, List.Mem.tail _ hMem, hBounds⟩
    | inr hGtS =>
      have hStep := hLines.1
      cases step with
      | ax idx =>
        dsimp only [validStep] at hStep
        cases hNth : nthClause F idx with
        | none => rw [hNth] at hStep; nomatch hStep
        | some axC =>
          rw [hNth] at hStep
          have hcEq : c = axC := beq_iff_eq.1 hStep
          have hMuLe1 : mu c ≤ 1 := by
            rw [hcEq]
            exact hAx axC (nthClause_mem F idx axC hNth)
          have hMuLeS : mu c ≤ s := Nat.le_trans hMuLe1 hs
          exact False.elim (Nat.lt_irrefl s (Nat.lt_of_lt_of_le hGtS hMuLeS))
      | res pivot lIdx rIdx =>
        dsimp only [validStep] at hStep
        cases hL : nthClause derived lIdx with
        | none => rw [hL] at hStep; nomatch hStep
        | some cL =>
          rw [hL] at hStep
          cases hR : nthClause derived rIdx with
          | none => rw [hR] at hStep; nomatch hStep
          | some cR =>
            rw [hR] at hStep
            have hMuL : mu cL ≤ s := hDerLe cL (nthClause_mem derived lIdx cL hL)
            have hMuR : mu cR ≤ s := hDerLe cR (nthClause_mem derived rIdx cR hR)
            have hMuC : mu c ≤ s + s :=
              Nat.le_trans (hSub pivot cL cR c hStep) (Nat.add_le_add hMuL hMuR)
            right
            exact ⟨(c, .res pivot lIdx rIdx), List.Mem.head _, hGtS, hMuC⟩

private theorem bsw_subadditive_interval_private
    (F : CNF) (lines : List (Clause × ResStep)) (mu : Clause → Nat) (s : Nat)
    (hValid : validRefutation F lines = true)
    (hs : 1 ≤ s)
    (hAx : ∀ c ∈ F, mu c ≤ 1)
    (hSub : ∀ pivot cL cR c, isResolvent pivot cL cR c = true → mu c ≤ mu cL + mu cR)
    (hBot : s + s < mu emptyClause) :
    ∃ line ∈ lines, s < mu line.1 ∧ mu line.1 ≤ s + s := by
  simp only [validRefutation, Bool.and_eq_true] at hValid
  cases bsw_prefix_dichotomy F mu s hs hAx hSub lines [] (fun _ h => nomatch h) hValid.1 with
  | inr hFound => exact hFound
  | inl hAllSmall =>
    obtain ⟨step, hEmptyMem⟩ := endsWithEmpty_mem lines hValid.2
    have hBotLe2S : mu emptyClause ≤ s + s :=
      Nat.le_trans (hAllSmall (emptyClause, step) hEmptyMem) (Nat.le_add_right s s)
    exact False.elim (Nat.lt_irrefl (s + s) (Nat.lt_of_lt_of_le hBot hBotLe2S))

-- Bit-list, single-edge-flip, and minimal-support Tseitin helpers:

private def packBitList : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | k + 1, f => f 0 :: packBitList k (fun i => f (i + 1))

private theorem mem_extendBitLists (b : Bool) :
    ∀ (ubs : List (List Bool)) (bs : List Bool),
      bs ∈ ubs → (b :: bs) ∈ extendBitLists ubs
  | [], _, h => nomatch h
  | hd :: tl, bs, h => by
    dsimp only [extendBitLists]
    cases h with
    | head =>
      cases b with
      | false => exact List.Mem.head _
      | true => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ hTail =>
      exact List.Mem.tail _ (List.Mem.tail _ (mem_extendBitLists b tl bs hTail))

private theorem packBitList_mem_allBitLists :
    ∀ (k : Nat) (f : Nat → Bool), packBitList k f ∈ allBitLists k
  | 0, _ => List.Mem.head _
  | k + 1, f =>
    mem_extendBitLists (f 0) (allBitLists k) (packBitList k (fun i => f (i + 1)))
      (packBitList_mem_allBitLists k (fun i => f (i + 1)))

private theorem nthBool_packBitList :
    ∀ (k : Nat) (f : Nat → Bool) (i : Nat),
      i < k → nthBool (packBitList k f) i = f i
  | 0, _, _, hi => nomatch hi
  | _ + 1, _, 0, _ => rfl
  | k + 1, f, j + 1, hi =>
    nthBool_packBitList k (fun x => f (x + 1)) j (Nat.lt_of_succ_lt_succ hi)

private theorem vertexParityAux_congr (G : IndexedGraph) (v : Nat) (a1 a2 : Nat → Bool) :
    ∀ (k : Nat), (∀ e, e < k → a1 e = a2 e) →
      vertexParityAux G v a1 k = vertexParityAux G v a2 k
  | 0, _ => rfl
  | k + 1, hEq => by
    dsimp only [vertexParityAux]
    rw [vertexParityAux_congr G v a1 a2 k (fun e he => hEq e (Nat.lt_succ_of_lt he)),
        hEq k (Nat.lt_succ_self k)]

private theorem satisfiesSubsetAux_congr_assign (G : IndexedGraph) (charge : Nat → Bool)
    (U : Nat → Bool) (a1 a2 : Nat → Bool)
    (hEq : ∀ e, e < G.numEdges → a1 e = a2 e) :
    ∀ (m : Nat), satisfiesSubsetAux G charge U a1 m = satisfiesSubsetAux G charge U a2 m
  | 0 => rfl
  | m + 1 => by
    dsimp only [satisfiesSubsetAux, satisfiesVertex, vertexParity]
    rw [vertexParityAux_congr G m a1 a2 G.numEdges hEq,
        satisfiesSubsetAux_congr_assign G charge U a1 a2 hEq m]

private theorem satisfiesSubset_congr_subset (G : IndexedGraph) (charge : Nat → Bool)
    (U1 U2 : Nat → Bool) (a : Nat → Bool) :
    ∀ (m : Nat), (∀ v, v < m → U1 v = U2 v) →
      satisfiesSubsetAux G charge U1 a m = satisfiesSubsetAux G charge U2 a m
  | 0, _ => rfl
  | m + 1, hEq => by
    dsimp only [satisfiesSubsetAux]
    rw [hEq m (Nat.lt_succ_self m),
        satisfiesSubset_congr_subset G charge U1 U2 a m (fun v hv => hEq v (Nat.lt_succ_of_lt hv))]

private theorem entailsOnBitLists_mem_true
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (C : Clause) :
    ∀ (abs : List (List Bool)) (ab : List Bool),
      entailsOnBitLists G charge U C abs = true →
      ab ∈ abs →
      satisfiesSubset G charge U (nthBool ab) = true →
      evalClause C (nthBool ab) = true
  | [], _, _, hMem, _ => nomatch hMem
  | _ :: tl, ab, hEnt, hMem, hSat => by
    simp only [entailsOnBitLists, Bool.and_eq_true] at hEnt
    cases hMem with
    | head =>
      have hOr := hEnt.1
      rw [hSat] at hOr
      exact hOr
    | tail _ hTail =>
      exact entailsOnBitLists_mem_true G charge U C tl ab hEnt.2 hTail hSat

private theorem entailsOnBitLists_of_forall
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (C : Clause)
    (hAll : ∀ a : Nat → Bool, satisfiesSubset G charge U a = true → evalClause C a = true) :
    ∀ (abs : List (List Bool)), entailsOnBitLists G charge U C abs = true
  | [] => rfl
  | ab :: rest => by
    simp only [entailsOnBitLists, Bool.and_eq_true]
    refine ⟨?_, entailsOnBitLists_of_forall G charge U C hAll rest⟩
    cases hSat : satisfiesSubset G charge U (nthBool ab) with
    | false => rfl
    | true => rw [hAll (nthBool ab) hSat]; rfl

private theorem evalClause_flip_unchanged (a : Nat → Bool) (e : Nat) :
    ∀ (c : Clause), varInClause e c = false → evalClause c (flipAssign a e) = evalClause c a
  | [], _ => rfl
  | (u, b) :: rest, hNotIn => by
    rw [varInClause_cons, Bool.or_eq_false_iff, nat_beq_comm] at hNotIn
    simp only [evalClause, evalLiteral, flipAssign, hNotIn.1, Bool.false_eq_true, ↓reduceIte]
    rw [evalClause_flip_unchanged a e rest hNotIn.2]

private theorem xor_comm_assoc_step (p inc bit : Bool) :
    Bool.xor (Bool.xor p inc) bit = Bool.xor (Bool.xor p bit) inc := by
  cases p <;> cases inc <;> cases bit <;> rfl

private theorem vertexParityAux_flip_below (G : IndexedGraph) (v : Nat) (a : Nat → Bool)
    (e0 : Nat) :
    ∀ (k : Nat), k ≤ e0 →
      vertexParityAux G v (flipAssign a e0) k = vertexParityAux G v a k
  | 0, _ => rfl
  | k + 1, hk => by
    have hkLt : k < e0 := Nat.lt_of_succ_le hk
    have hNe : (k == e0) = false := (beq_false_iff_ne_nat k e0).2 (Nat.ne_of_lt hkLt)
    simp only [vertexParityAux, flipAssign, hNe, Bool.false_eq_true, ↓reduceIte]
    rw [vertexParityAux_flip_below G v a e0 k (Nat.le_of_lt hkLt)]

private theorem vertexParityAux_flip_above (G : IndexedGraph) (v : Nat) (a : Nat → Bool)
    (e0 : Nat) :
    ∀ (k : Nat), e0 < k →
      vertexParityAux G v (flipAssign a e0) k =
        Bool.xor (vertexParityAux G v a k) (edgeIncidenceParity G v e0)
  | 0, h => nomatch h
  | k + 1, hk => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl hEq =>
      subst hEq
      simp only [vertexParityAux, flipAssign, beq_self_eq_true, ↓reduceIte]
      rw [vertexParityAux_flip_below G v a e0 e0 (Nat.le_refl e0)]
      cases edgeIncidenceParity G v e0 <;> cases vertexParityAux G v a e0 <;> cases a e0 <;> rfl
    | inr hLt =>
      have hNe : (k == e0) = false := (beq_false_iff_ne_nat k e0).2 (Nat.ne_of_gt hLt)
      simp only [vertexParityAux, flipAssign, hNe, Bool.false_eq_true, ↓reduceIte]
      rw [vertexParityAux_flip_above G v a e0 k hLt]
      cases edgeIncidenceParity G v k with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte]
        exact xor_comm_assoc_step (vertexParityAux G v a k) (edgeIncidenceParity G v e0) (a k)

private theorem vertexParity_flipAssign (G : IndexedGraph) (v : Nat) (a : Nat → Bool)
    (e0 : Nat) (he0 : e0 < G.numEdges) :
    vertexParity G v (flipAssign a e0) =
      Bool.xor (vertexParity G v a) (edgeIncidenceParity G v e0) :=
  vertexParityAux_flip_above G v a e0 G.numEdges he0

private def flipBitList : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, i + 1 => b :: flipBitList bs i

private theorem mem_extendBitLists_inv :
    ∀ (ubs : List (List Bool)) (ab : List Bool),
      ab ∈ extendBitLists ubs → ∃ (b : Bool) (bs : List Bool), bs ∈ ubs ∧ ab = b :: bs
  | [], _, h => nomatch h
  | hd :: tl, _, h => by
    dsimp only [extendBitLists] at h
    cases h with
    | head => exact ⟨false, hd, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨true, hd, List.Mem.head _, rfl⟩
      | tail _ hRest =>
        obtain ⟨b, bs, hbs, hEq⟩ := mem_extendBitLists_inv tl _ hRest
        exact ⟨b, bs, List.Mem.tail _ hbs, hEq⟩

private theorem flipBitList_mem_allBitLists :
    ∀ (k : Nat) (ab : List Bool) (e : Nat),
      ab ∈ allBitLists k → e < k → flipBitList ab e ∈ allBitLists k
  | 0, _, _, _, he => nomatch he
  | k + 1, ab, 0, hMem, _ => by
    obtain ⟨b, bs, hbs, hEq⟩ := mem_extendBitLists_inv (allBitLists k) ab hMem
    rw [hEq]
    exact mem_extendBitLists (!b) (allBitLists k) bs hbs
  | k + 1, ab, i + 1, hMem, he => by
    obtain ⟨b, bs, hbs, hEq⟩ := mem_extendBitLists_inv (allBitLists k) ab hMem
    rw [hEq]
    exact mem_extendBitLists b (allBitLists k) (flipBitList bs i)
      (flipBitList_mem_allBitLists k bs i hbs (Nat.lt_of_succ_lt_succ he))

private theorem allBitLists_length :
    ∀ (k : Nat) (ab : List Bool), ab ∈ allBitLists k → ab.length = k
  | 0, _, hMem => by
    cases hMem with
    | head => rfl
    | tail _ h => nomatch h
  | k + 1, ab, hMem => by
    obtain ⟨_, bs, hbs, hEq⟩ := mem_extendBitLists_inv (allBitLists k) ab hMem
    rw [hEq, List.length_cons, allBitLists_length k bs hbs]

private theorem nthBool_flipBitList :
    ∀ (ab : List Bool) (e x : Nat),
      e < ab.length → nthBool (flipBitList ab e) x = flipAssign (nthBool ab) e x
  | [], _, _, he => nomatch he
  | _ :: _, 0, 0, _ => by
    simp only [flipBitList, nthBool, flipAssign, beq_self_eq_true, ↓reduceIte]
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: bs, i + 1, y + 1, he => by
    dsimp only [flipBitList, nthBool, flipAssign]
    rw [nthBool_flipBitList bs i y (Nat.lt_of_succ_lt_succ he)]
    dsimp only [flipAssign]
    rw [nat_beq_succ_succ y i]

private theorem evalClause_congr_pointwise (a1 a2 : Nat → Bool)
    (hEq : ∀ x, a1 x = a2 x) :
    ∀ (c : Clause), evalClause c a1 = evalClause c a2
  | [] => rfl
  | (v, _) :: rest => by
    simp only [evalClause, evalLiteral, hEq v]
    rw [evalClause_congr_pointwise a1 a2 hEq rest]

private theorem satisfiesSubset_congr_pointwise (G : IndexedGraph) (charge : Nat → Bool)
    (U : Nat → Bool) (a1 a2 : Nat → Bool) (hEq : ∀ x, a1 x = a2 x) :
    satisfiesSubset G charge U a1 = satisfiesSubset G charge U a2 :=
  satisfiesSubsetAux_congr_assign G charge U a1 a2 (fun e _ => hEq e) G.numVerts

private theorem entailsOnBitLists_false_exists
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (C : Clause) :
    ∀ (abs : List (List Bool)),
      entailsOnBitLists G charge U C abs = false →
      ∃ ab ∈ abs, satisfiesSubset G charge U (nthBool ab) = true ∧
                  evalClause C (nthBool ab) = false
  | [], h => nomatch h
  | ab :: rest, h => by
    simp only [entailsOnBitLists, Bool.and_eq_false_imp] at h
    cases hHead : ((!(satisfiesSubset G charge U (nthBool ab))) || evalClause C (nthBool ab)) with
    | false =>
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hHead
      exact ⟨ab, List.Mem.head _, hHead.1, hHead.2⟩
    | true =>
      obtain ⟨w, hMem, hProps⟩ := entailsOnBitLists_false_exists G charge U C rest (h hHead)
      exact ⟨w, List.Mem.tail _ hMem, hProps⟩

private theorem satisfiesSubsetAux_of_drop_and_vert
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (u : Nat) (a : Nat → Bool)
    (huSat : satisfiesVertex G charge u a = true) :
    ∀ (m : Nat),
      satisfiesSubsetAux G charge (dropVert U u) a m = true →
      satisfiesSubsetAux G charge U a m = true
  | 0, _ => rfl
  | m + 1, hDrop => by
    simp only [satisfiesSubsetAux, Bool.and_eq_true] at hDrop ⊢
    refine ⟨?_, satisfiesSubsetAux_of_drop_and_vert G charge U u a huSat m hDrop.2⟩
    cases hEq : (m == u) with
    | true =>
      have hmu : m = u := (beq_iff_eq_nat m u).1 hEq
      rw [hmu]
      cases U u <;> simp [huSat]
    | false =>
      have hDropEq : dropVert U u m = U m := by simp only [dropVert, hEq]; rfl
      rw [← hDropEq]
      exact hDrop.1

private theorem satisfiesSubsetAux_drop_flip_preserved
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (u w e0 : Nat)
    (he0 : e0 < G.numEdges)
    (hEnd : (G.endpointA e0 = u ∧ G.endpointB e0 = w) ∨
            (G.endpointA e0 = w ∧ G.endpointB e0 = u))
    (hUw : U w = false)
    (a : Nat → Bool) :
    ∀ (m : Nat),
      satisfiesSubsetAux G charge (dropVert U u) a m = true →
      satisfiesSubsetAux G charge (dropVert U u) (flipAssign a e0) m = true
  | 0, _ => rfl
  | m + 1, hDrop => by
    simp only [satisfiesSubsetAux, Bool.and_eq_true] at hDrop ⊢
    refine ⟨?_, satisfiesSubsetAux_drop_flip_preserved G charge U u w e0 he0 hEnd hUw a m hDrop.2⟩
    cases hDm : dropVert U u m with
    | false => rfl
    | true =>
      rw [hDm] at hDrop
      simp only [↓reduceIte] at hDrop ⊢
      have hNeU : (m == u) = false := by
        cases hmu : (m == u) with
        | false => rfl
        | true => simp only [dropVert, hmu, ↓reduceIte] at hDm; nomatch hDm
      have hUm : U m = true := by simp only [dropVert, hNeU] at hDm; exact hDm
      have hNeW : (m == w) = false := by
        cases hmw : (m == w) with
        | false => rfl
        | true =>
          rw [(beq_iff_eq_nat m w).1 hmw, hUw] at hUm; nomatch hUm
      have hIncZero : edgeIncidenceParity G m e0 = false := by
        simp only [edgeIncidenceParity]
        cases hEnd with
        | inl hAW => rw [hAW.1, hAW.2, hNeU, hNeW]; rfl
        | inr hWA => rw [hWA.1, hWA.2, hNeW, hNeU]; rfl
      simp only [satisfiesVertex] at hDrop ⊢
      rw [vertexParity_flipAssign G m a e0 he0, hIncZero, Bool.xor_false]
      exact hDrop.1

private theorem tseitin_minimal_support_boundary_in_clause_private
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (C : Clause) (e : Nat)
    (hMin : isMinimalSupport G charge U C)
    (he : e < G.numEdges)
    (hBdry : isBoundaryEdge G U e = true) :
    varInClause e C = true := by
  have hEnds := G.endpointsValid e he
  dsimp only [isBoundaryEdge] at hBdry
  have hSplit :
      ∃ u w : Nat,
        u < G.numVerts ∧ U u = true ∧ U w = false ∧ u ≠ w ∧
        ((G.endpointA e = u ∧ G.endpointB e = w) ∨
         (G.endpointA e = w ∧ G.endpointB e = u)) := by
    cases hUA : U (G.endpointA e) with
    | true =>
      cases hUB : U (G.endpointB e) with
      | true => rw [hUA, hUB] at hBdry; nomatch hBdry
      | false =>
        refine ⟨G.endpointA e, G.endpointB e, hEnds.1, hUA, hUB, ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro hEq; rw [hEq, hUB] at hUA; nomatch hUA
    | false =>
      cases hUB : U (G.endpointB e) with
      | false => rw [hUA, hUB] at hBdry; nomatch hBdry
      | true =>
        refine ⟨G.endpointB e, G.endpointA e, hEnds.2, hUB, hUA, ?_, Or.inr ⟨rfl, rfl⟩⟩
        intro hEq; rw [hEq, hUA] at hUB; nomatch hUB
  obtain ⟨u, w, huLt, hUu, hUw, huNeW, hEnd⟩ := hSplit
  obtain ⟨ab, habMem, hSatDrop, hEvalFalse⟩ :=
    entailsOnBitLists_false_exists G charge (dropVert U u) C
      (allBitLists G.numEdges) (hMin.2 u huLt hUu)
  have huFalse : satisfiesVertex G charge u (nthBool ab) = false := by
    cases hSu : satisfiesVertex G charge u (nthBool ab) with
    | false => rfl
    | true =>
      have hSatFull := satisfiesSubsetAux_of_drop_and_vert G charge U u (nthBool ab)
        hSu G.numVerts hSatDrop
      have hEvalTrue := entailsOnBitLists_mem_true G charge U C (allBitLists G.numEdges) ab
        hMin.1 habMem hSatFull
      rw [hEvalFalse] at hEvalTrue; nomatch hEvalTrue
  have hIncU : edgeIncidenceParity G u e = true := by
    simp only [edgeIncidenceParity]
    have hNeUW : (u == w) = false := (beq_false_iff_ne_nat u w).2 huNeW
    cases hEnd with
    | inl hAW => rw [hAW.1, hAW.2, beq_self_eq_true, hNeUW]; rfl
    | inr hWA => rw [hWA.1, hWA.2, hNeUW, beq_self_eq_true]; rfl
  have huFlipTrue : satisfiesVertex G charge u (flipAssign (nthBool ab) e) = true := by
    simp only [satisfiesVertex] at huFalse ⊢
    rw [vertexParity_flipAssign G u (nthBool ab) e he, hIncU]
    have hFlipBool : ∀ (x y : Bool), (x == y) = false → (Bool.xor x true == y) = true := by
      intro x y; cases x <;> cases y <;> decide
    exact hFlipBool (vertexParity G u (nthBool ab)) (charge u) huFalse
  have hDropFlip := satisfiesSubsetAux_drop_flip_preserved G charge U u w e he hEnd hUw
    (nthBool ab) G.numVerts hSatDrop
  have hFullFlip := satisfiesSubsetAux_of_drop_and_vert G charge U u
    (flipAssign (nthBool ab) e) huFlipTrue G.numVerts hDropFlip
  let abFlip := flipBitList ab e
  have habLen : ab.length = G.numEdges := allBitLists_length G.numEdges ab habMem
  have habFlipMem : abFlip ∈ allBitLists G.numEdges :=
    flipBitList_mem_allBitLists G.numEdges ab e habMem he
  have hPtEq : ∀ x, nthBool abFlip x = flipAssign (nthBool ab) e x :=
    fun x => nthBool_flipBitList ab e x (by rw [habLen]; exact he)
  have hFullFlipAb : satisfiesSubset G charge U (nthBool abFlip) = true := by
    rw [satisfiesSubset_congr_pointwise G charge U (nthBool abFlip) (flipAssign (nthBool ab) e) hPtEq]
    exact hFullFlip
  have hEvalFlipTrueAb := entailsOnBitLists_mem_true G charge U C (allBitLists G.numEdges) abFlip
    hMin.1 habFlipMem hFullFlipAb
  have hEvalFlipTrue : evalClause C (flipAssign (nthBool ab) e) = true := by
    rw [← evalClause_congr_pointwise (nthBool abFlip) (flipAssign (nthBool ab) e) hPtEq C]
    exact hEvalFlipTrueAb
  cases hVar : varInClause e C with
  | true => rfl
  | false =>
    rw [evalClause_flip_unchanged (nthBool ab) e C hVar, hEvalFalse] at hEvalFlipTrue
    nomatch hEvalFlipTrue

private theorem countBoundary_le_countVars (G : IndexedGraph) (U : Nat → Bool) (C : Clause)
    (hImp : ∀ e, e < G.numEdges → isBoundaryEdge G U e = true → varInClause e C = true) :
    ∀ (k : Nat), k ≤ G.numEdges → countBoundaryEdgesBelow G U k ≤ countVarsBelow k C
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    dsimp only [countBoundaryEdgesBelow, countVarsBelow]
    apply Nat.add_le_add _ (countBoundary_le_countVars G U C hImp k (Nat.le_of_lt hk))
    cases hB : isBoundaryEdge G U k with
    | false => exact Nat.zero_le _
    | true => rw [hImp k hk hB]; exact Nat.le_refl 1

private theorem tseitin_minimal_support_boundary_le_width_private
    (G : IndexedGraph) (charge : Nat → Bool) (U : Nat → Bool) (C : Clause)
    (hMin : isMinimalSupport G charge U C) :
    boundarySize G U ≤ width C :=
  Nat.le_trans
    (countBoundary_le_countVars G U C
      (fun e he hB => tseitin_minimal_support_boundary_in_clause_private G charge U C e hMin he hB)
      G.numEdges (Nat.le_refl G.numEdges))
    (countVarsBelow_le_width G.numEdges C)

private theorem subsetSize_congr :
    ∀ (n : Nat) (U1 U2 : Nat → Bool),
      (∀ v, v < n → U1 v = U2 v) → subsetSize n U1 = subsetSize n U2
  | 0, _, _, _ => rfl
  | k + 1, U1, U2, hEq => by
    dsimp only [subsetSize]
    rw [hEq k (Nat.lt_succ_self k),
        subsetSize_congr k U1 U2 (fun v hv => hEq v (Nat.lt_succ_of_lt hv))]

private theorem subsetSize_dropVert_succ :
    ∀ (n : Nat) (U : Nat → Bool) (v : Nat),
      v < n → U v = true → subsetSize n (dropVert U v) + 1 = subsetSize n U
  | 0, _, _, hv, _ => nomatch hv
  | k + 1, U, v, hv, hUv => by
    dsimp only [subsetSize]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
    | inl hEq =>
      subst hEq
      have hDropK : dropVert U v v = false := by simp [dropVert]
      have hBelow : subsetSize v (dropVert U v) = subsetSize v U := by
        apply subsetSize_congr v (dropVert U v) U
        intro i hi
        have hNe : (i == v) = false := (beq_false_iff_ne_nat i v).2 (Nat.ne_of_lt hi)
        simp only [dropVert, hNe]; rfl
      rw [hDropK, hUv, hBelow]
      simp [Nat.add_comm]
    | inr hLt =>
      have hNe : (k == v) = false := (beq_false_iff_ne_nat k v).2 (Nat.ne_of_gt hLt)
      have hDropK : dropVert U v k = U k := by simp only [dropVert, hNe]; rfl
      rw [hDropK, Nat.add_assoc, subsetSize_dropVert_succ k U v hLt hUv]

private theorem subsetSize_union_le :
    ∀ (n : Nat) (U1 U2 : Nat → Bool),
      subsetSize n (unionSubset U1 U2) ≤ subsetSize n U1 + subsetSize n U2
  | 0, _, _ => Nat.le_refl 0
  | k + 1, U1, U2 => by
    dsimp only [subsetSize, unionSubset]
    have hIH := subsetSize_union_le k U1 U2
    have hBit : (if (U1 k || U2 k) then 1 else 0) ≤
        (if U1 k then 1 else 0) + (if U2 k then 1 else 0) := by
      cases U1 k <;> cases U2 k <;> decide
    have hSum := Nat.add_le_add hBit hIH
    have hRearr :
        ((if U1 k then 1 else 0) + (if U2 k then 1 else 0)) +
          (subsetSize k U1 + subsetSize k U2) =
        ((if U1 k then 1 else 0) + subsetSize k U1) +
          ((if U2 k then 1 else 0) + subsetSize k U2) := by
      rw [Nat.add_assoc, ← Nat.add_assoc (if U2 k then 1 else 0),
          Nat.add_comm (if U2 k then 1 else 0) (subsetSize k U1),
          Nat.add_assoc (subsetSize k U1), ← Nat.add_assoc]
    rw [hRearr] at hSum
    exact hSum

private theorem entailsOnBitLists_congr_subset (G : IndexedGraph) (charge : Nat → Bool)
    (U1 U2 : Nat → Bool) (C : Clause)
    (hEq : ∀ v, v < G.numVerts → U1 v = U2 v) :
    ∀ (abs : List (List Bool)),
      entailsOnBitLists G charge U1 C abs = entailsOnBitLists G charge U2 C abs
  | [] => rfl
  | ab :: rest => by
    dsimp only [entailsOnBitLists, satisfiesSubset]
    rw [satisfiesSubset_congr_subset G charge U1 U2 (nthBool ab) G.numVerts hEq,
        entailsOnBitLists_congr_subset G charge U1 U2 C hEq rest]

private theorem findMinEntailingAux_sound (G : IndexedGraph) (charge : Nat → Bool) (C : Clause) :
    ∀ (ubs : List (List Bool)) (bestUb : List Bool) (bestSz : Nat),
      findMinEntailingAux G charge C ubs = some (bestUb, bestSz) →
      bestUb ∈ ubs ∧
      subsetEntails G charge (nthBool bestUb) C = true ∧
      subsetSize G.numVerts (nthBool bestUb) = bestSz
  | [], _, _, h => nomatch h
  | ub :: rest, bestUb, bestSz, h => by
    dsimp only [findMinEntailingAux] at h
    cases hEnt : subsetEntails G charge (nthBool ub) C with
    | false =>
      rw [hEnt] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hMem, hS1, hS2⟩ := findMinEntailingAux_sound G charge C rest bestUb bestSz h
      exact ⟨List.Mem.tail _ hMem, hS1, hS2⟩
    | true =>
      rw [hEnt] at h
      simp only [↓reduceIte] at h
      cases hTail : findMinEntailingAux G charge C rest with
      | none =>
        rw [hTail] at h
        injection h with hPair
        injection hPair with hUb hSz
        rw [← hUb, ← hSz]
        exact ⟨List.Mem.head _, hEnt, rfl⟩
      | some p =>
        obtain ⟨pUb, pSz⟩ := p
        rw [hTail] at h
        dsimp only at h
        cases hBle : Nat.ble (subsetSize G.numVerts (nthBool ub)) pSz with
        | true =>
          rw [hBle] at h
          simp only [↓reduceIte] at h
          injection h with hPair
          injection hPair with hUb hSz
          rw [← hUb, ← hSz]
          exact ⟨List.Mem.head _, hEnt, rfl⟩
        | false =>
          rw [hBle] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          injection h with hPair
          injection hPair with hUb hSz
          obtain ⟨hMem, hS1, hS2⟩ := findMinEntailingAux_sound G charge C rest pUb pSz hTail
          rw [← hUb, ← hSz]
          exact ⟨List.Mem.tail _ hMem, hS1, hS2⟩

private theorem findMinEntailingAux_le_of_mem (G : IndexedGraph) (charge : Nat → Bool)
    (C : Clause) :
    ∀ (ubs : List (List Bool)) (ub : List Bool),
      ub ∈ ubs →
      subsetEntails G charge (nthBool ub) C = true →
      ∃ bestUb bestSz,
        findMinEntailingAux G charge C ubs = some (bestUb, bestSz) ∧
        bestSz ≤ subsetSize G.numVerts (nthBool ub)
  | [], _, hMem, _ => nomatch hMem
  | hd :: tl, ub, hMem, hEnt => by
    dsimp only [findMinEntailingAux]
    cases hMem with
    | head =>
      rw [hEnt]
      simp only [↓reduceIte]
      cases hTail : findMinEntailingAux G charge C tl with
      | none => exact ⟨hd, subsetSize G.numVerts (nthBool hd), rfl, Nat.le_refl _⟩
      | some p =>
        obtain ⟨pUb, pSz⟩ := p
        dsimp only
        cases hBle : Nat.ble (subsetSize G.numVerts (nthBool hd)) pSz with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hd, subsetSize G.numVerts (nthBool hd), rfl, Nat.le_refl _⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hLt : pSz < subsetSize G.numVerts (nthBool hd) :=
            Nat.lt_of_not_le (fun hLe => by
              rw [(nat_ble_iff_le _ _).2 hLe] at hBle; nomatch hBle)
          exact ⟨pUb, pSz, rfl, Nat.le_of_lt hLt⟩
    | tail _ hTailMem =>
      obtain ⟨bUb, bSz, hFindTl, hLeTl⟩ :=
        findMinEntailingAux_le_of_mem G charge C tl ub hTailMem hEnt
      rw [hFindTl]
      cases hHd : subsetEntails G charge (nthBool hd) C with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨bUb, bSz, rfl, hLeTl⟩
      | true =>
        simp only [↓reduceIte]
        cases hBle : Nat.ble (subsetSize G.numVerts (nthBool hd)) bSz with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hd, subsetSize G.numVerts (nthBool hd), rfl,
            Nat.le_trans ((nat_ble_iff_le _ _).1 hBle) hLeTl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨bUb, bSz, rfl, hLeTl⟩

private theorem muTseitin_le_of_entails (G : IndexedGraph) (charge : Nat → Bool)
    (U : Nat → Bool) (C : Clause)
    (hEnt : subsetEntails G charge U C = true) :
    muTseitin G charge C ≤ subsetSize G.numVerts U := by
  let ub := packBitList G.numVerts U
  have hMem : ub ∈ allBitLists G.numVerts := packBitList_mem_allBitLists G.numVerts U
  have hAgree : ∀ v, v < G.numVerts → nthBool ub v = U v :=
    fun v hv => nthBool_packBitList G.numVerts U v hv
  have hEntUb : subsetEntails G charge (nthBool ub) C = true := by
    dsimp only [subsetEntails] at hEnt ⊢
    rw [entailsOnBitLists_congr_subset G charge (nthBool ub) U C hAgree]
    exact hEnt
  obtain ⟨bestUb, bestSz, hFind, hLe⟩ :=
    findMinEntailingAux_le_of_mem G charge C (allBitLists G.numVerts) ub hMem hEntUb
  simp only [muTseitin, hFind]
  rw [← subsetSize_congr G.numVerts (nthBool ub) U hAgree]
  exact hLe

private theorem satisfiesSubsetAux_union_imp (G : IndexedGraph) (charge : Nat → Bool)
    (U1 U2 : Nat → Bool) (a : Nat → Bool) :
    ∀ (m : Nat),
      satisfiesSubsetAux G charge (unionSubset U1 U2) a m = true →
      satisfiesSubsetAux G charge U1 a m = true ∧
      satisfiesSubsetAux G charge U2 a m = true
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, hU => by
    simp only [satisfiesSubsetAux, Bool.and_eq_true] at hU ⊢
    obtain ⟨h1, h2⟩ := satisfiesSubsetAux_union_imp G charge U1 U2 a m hU.2
    have hHead := hU.1
    refine ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩
    · cases hU1 : U1 m with
      | false => simp
      | true =>
        have hUn : unionSubset U1 U2 m = true := by simp [unionSubset, hU1]
        rw [hUn] at hHead; exact hHead
    · cases hU2 : U2 m with
      | false => simp
      | true =>
        have hUn : unionSubset U1 U2 m = true := by simp [unionSubset, hU2]
        rw [hUn] at hHead; exact hHead

private theorem subsetEntails_resolvent_union (G : IndexedGraph) (charge : Nat → Bool)
    (U1 U2 : Nat → Bool) (pivot : Nat) (cL cR c : Clause)
    (hRes : isResolvent pivot cL cR c = true)
    (hEntL : subsetEntails G charge U1 cL = true)
    (hEntR : subsetEntails G charge U2 cR = true) :
    subsetEntails G charge (unionSubset U1 U2) c = true := by
  have hLoop : ∀ (abs : List (List Bool)),
      entailsOnBitLists G charge U1 cL abs = true →
      entailsOnBitLists G charge U2 cR abs = true →
      entailsOnBitLists G charge (unionSubset U1 U2) c abs = true := by
    intro abs hL hR
    induction abs with
    | nil => rfl
    | cons ab rest ih =>
      simp only [entailsOnBitLists, Bool.and_eq_true] at hL hR ⊢
      refine ⟨?_, ih hL.2 hR.2⟩
      cases hSatU : satisfiesSubset G charge (unionSubset U1 U2) (nthBool ab) with
      | false => rfl
      | true =>
        obtain ⟨hSat1, hSat2⟩ :=
          satisfiesSubsetAux_union_imp G charge U1 U2 (nthBool ab) G.numVerts hSatU
        have hcL : evalClause cL (nthBool ab) = true := by
          have h1 := hL.1; dsimp only [satisfiesSubset] at h1; rw [hSat1] at h1; exact h1
        have hcR : evalClause cR (nthBool ab) = true := by
          have h2 := hR.1; dsimp only [satisfiesSubset] at h2; rw [hSat2] at h2; exact h2
        rw [isResolvent_sound pivot cL cR c (nthBool ab) hRes hcL hcR]
        rfl
  exact hLoop (allBitLists G.numEdges) hEntL hEntR

private theorem subsetEntails_empty_imp_any (G : IndexedGraph) (charge : Nat → Bool)
    (U : Nat → Bool) (C : Clause)
    (hBot : subsetEntails G charge U emptyClause = true) :
    subsetEntails G charge U C = true := by
  have hLoop : ∀ (abs : List (List Bool)),
      entailsOnBitLists G charge U emptyClause abs = true →
      entailsOnBitLists G charge U C abs = true := by
    intro abs h
    induction abs with
    | nil => rfl
    | cons ab rest ih =>
      simp only [entailsOnBitLists, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih h.2⟩
      cases hSat : satisfiesSubset G charge U (nthBool ab) with
      | false => rfl
      | true => have h1 := h.1; rw [hSat] at h1; nomatch h1
  exact hLoop (allBitLists G.numEdges) hBot

private theorem tseitin_mu_subadditive_and_witnesses_private
    (G : IndexedGraph) (charge : Nat → Bool)
    (hUnsat : subsetEntails G charge fullVertSet emptyClause = true) :
    (∀ pivot cL cR c, isResolvent pivot cL cR c = true →
      muTseitin G charge c ≤ muTseitin G charge cL + muTseitin G charge cR) ∧
    (∀ C : Clause, ∃ U : Nat → Bool,
      isMinimalSupport G charge U C ∧
      subsetSize G.numVerts U = muTseitin G charge C ∧
      boundarySize G U ≤ width C) := by
  have hExistsMin : ∀ (D : Clause),
      ∃ bestUb ∈ allBitLists G.numVerts,
        subsetEntails G charge (nthBool bestUb) D = true ∧
        subsetSize G.numVerts (nthBool bestUb) = muTseitin G charge D := by
    intro D
    have hFullD : subsetEntails G charge fullVertSet D = true :=
      subsetEntails_empty_imp_any G charge fullVertSet D hUnsat
    let ubFull := packBitList G.numVerts fullVertSet
    have hMemFull : ubFull ∈ allBitLists G.numVerts :=
      packBitList_mem_allBitLists G.numVerts fullVertSet
    have hAgree : ∀ v, v < G.numVerts → nthBool ubFull v = fullVertSet v :=
      fun v hv => nthBool_packBitList G.numVerts fullVertSet v hv
    have hEntUbFull : subsetEntails G charge (nthBool ubFull) D = true := by
      dsimp only [subsetEntails] at hFullD ⊢
      rw [entailsOnBitLists_congr_subset G charge (nthBool ubFull) fullVertSet D hAgree]
      exact hFullD
    obtain ⟨bestUb, bestSz, hFind, _⟩ :=
      findMinEntailingAux_le_of_mem G charge D (allBitLists G.numVerts) ubFull hMemFull hEntUbFull
    obtain ⟨hMemB, hEntB, hSzB⟩ :=
      findMinEntailingAux_sound G charge D (allBitLists G.numVerts) bestUb bestSz hFind
    refine ⟨bestUb, hMemB, hEntB, ?_⟩
    simp only [muTseitin, hFind, hSzB]
  constructor
  · intro pivot cL cR c hRes
    obtain ⟨ubL, _, hEntL, hSzL⟩ := hExistsMin cL
    obtain ⟨ubR, _, hEntR, hSzR⟩ := hExistsMin cR
    have hEntU := subsetEntails_resolvent_union G charge (nthBool ubL) (nthBool ubR)
      pivot cL cR c hRes hEntL hEntR
    have hLe1 := muTseitin_le_of_entails G charge (unionSubset (nthBool ubL) (nthBool ubR)) c hEntU
    have hLe2 := subsetSize_union_le G.numVerts (nthBool ubL) (nthBool ubR)
    rw [hSzL, hSzR] at hLe2
    exact Nat.le_trans hLe1 hLe2
  · intro C
    obtain ⟨bestUb, _, hEntB, hSzB⟩ := hExistsMin C
    let U := nthBool bestUb
    have hMinU : isMinimalSupport G charge U C := by
      refine ⟨hEntB, ?_⟩
      intro v hvLt hUv
      cases hDrop : subsetEntails G charge (dropVert U v) C with
      | false => rfl
      | true =>
        have hMuLeDrop := muTseitin_le_of_entails G charge (dropVert U v) C hDrop
        have hDropSucc : subsetSize G.numVerts (dropVert U v) + 1 = muTseitin G charge C := by
          rw [← hSzB]; exact subsetSize_dropVert_succ G.numVerts U v hvLt hUv
        have hContra : muTseitin G charge C + 1 ≤ muTseitin G charge C := by
          have h1 := Nat.add_le_add_right hMuLeDrop 1
          rw [hDropSucc] at h1; exact h1
        exact False.elim (Nat.lt_irrefl (muTseitin G charge C) hContra)
    exact ⟨U, hMinU, hSzB, tseitin_minimal_support_boundary_le_width_private G charge U C hMinU⟩

-- Structural Lemma F1: Odd total charge implies `fullVertSet` entails `emptyClause` (0 `2^|E|`)!

private def vertBelow (u : Nat) : Nat → Bool
  | 0 => false
  | v + 1 => Bool.xor (v == u) (vertBelow u v)

private theorem vertBelow_false_of_le (u : Nat) :
    ∀ (m : Nat), m ≤ u → vertBelow u m = false
  | 0, _ => rfl
  | v + 1, hLe => by
    have hvLt : v < u := Nat.lt_of_succ_le hLe
    have hNe : (v == u) = false := (beq_false_iff_ne_nat v u).2 (Nat.ne_of_lt hvLt)
    dsimp only [vertBelow]
    rw [hNe, vertBelow_false_of_le u v (Nat.le_of_lt hvLt)]
    rfl

private theorem vertBelow_true_of_gt (u : Nat) :
    ∀ (m : Nat), u < m → vertBelow u m = true
  | 0, h => nomatch h
  | v + 1, hGt => by
    dsimp only [vertBelow]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hGt) with
    | inl hEq =>
      subst hEq
      rw [beq_self_eq_true, vertBelow_false_of_le u u (Nat.le_refl u)]
      rfl
    | inr hLt =>
      have hNe : (v == u) = false := (beq_false_iff_ne_nat v u).2 (Nat.ne_of_gt hLt)
      rw [hNe, vertBelow_true_of_gt u v hLt]
      rfl

private def sumEdgeIncidenceBelow (G : IndexedGraph) (e : Nat) : Nat → Bool
  | 0 => false
  | v + 1 => Bool.xor (edgeIncidenceParity G v e) (sumEdgeIncidenceBelow G e v)

private theorem xor_four_rearr (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem sumEdgeIncidenceBelow_eq_xor (G : IndexedGraph) (e : Nat) :
    ∀ (m : Nat),
      sumEdgeIncidenceBelow G e m =
        Bool.xor (vertBelow (G.endpointA e) m) (vertBelow (G.endpointB e) m)
  | 0 => rfl
  | v + 1 => by
    dsimp only [sumEdgeIncidenceBelow, edgeIncidenceParity, vertBelow]
    rw [sumEdgeIncidenceBelow_eq_xor G e v]
    exact xor_four_rearr (v == G.endpointA e) (v == G.endpointB e)
      (vertBelow (G.endpointA e) v) (vertBelow (G.endpointB e) v)

private def sumVertParitiesAux (G : IndexedGraph) (a : Nat → Bool) (kEdges : Nat) : Nat → Bool
  | 0 => false
  | v + 1 => Bool.xor (vertexParityAux G v a kEdges) (sumVertParitiesAux G a kEdges v)

private theorem sumVertParitiesAux_edge_step (G : IndexedGraph) (a : Nat → Bool) (e : Nat) :
    ∀ (m : Nat),
      sumVertParitiesAux G a (e + 1) m =
        Bool.xor (sumVertParitiesAux G a e m)
          (if sumEdgeIncidenceBelow G e m then a e else false)
  | 0 => rfl
  | v + 1 => by
    dsimp only [sumVertParitiesAux, vertexParityAux, sumEdgeIncidenceBelow]
    rw [sumVertParitiesAux_edge_step G a e v]
    have hBool : ∀ (inc s p sv ae : Bool),
        Bool.xor (if inc then Bool.xor p ae else p)
          (Bool.xor sv (if s then ae else false)) =
        Bool.xor (Bool.xor p sv) (if Bool.xor inc s then ae else false) := by
      intro inc s p sv ae
      cases inc <;> cases s <;> cases p <;> cases sv <;> cases ae <;> rfl
    exact hBool (edgeIncidenceParity G v e) (sumEdgeIncidenceBelow G e v)
      (vertexParityAux G v a e) (sumVertParitiesAux G a e v) (a e)

private theorem sumVertParitiesAux_zero_all_edges (G : IndexedGraph) (a : Nat → Bool) :
    ∀ (k : Nat), k ≤ G.numEdges → sumVertParitiesAux G a k G.numVerts = false
  | 0, _ => by
    have h0 : ∀ m, sumVertParitiesAux G a 0 m = false := by
      intro m; induction m with
      | zero => rfl
      | succ v ih => dsimp only [sumVertParitiesAux, vertexParityAux]; rw [ih]; rfl
    exact h0 G.numVerts
  | e + 1, hk => by
    rw [sumVertParitiesAux_edge_step G a e G.numVerts,
        sumVertParitiesAux_zero_all_edges G a e (Nat.le_of_lt hk)]
    have hEnds := G.endpointsValid e hk
    have hSumInc : sumEdgeIncidenceBelow G e G.numVerts = false := by
      rw [sumEdgeIncidenceBelow_eq_xor G e G.numVerts,
          vertBelow_true_of_gt (G.endpointA e) G.numVerts hEnds.1,
          vertBelow_true_of_gt (G.endpointB e) G.numVerts hEnds.2]
      rfl
    rw [hSumInc]
    rfl

private theorem sumVertParities_eq_totalCharge_of_sat (G : IndexedGraph) (charge : Nat → Bool)
    (a : Nat → Bool) :
    ∀ (m : Nat),
      satisfiesSubsetAux G charge fullVertSet a m = true →
      sumVertParitiesAux G a G.numEdges m = totalChargeParityAux charge m
  | 0, _ => rfl
  | v + 1, hSat => by
    simp only [satisfiesSubsetAux, fullVertSet, ↓reduceIte, Bool.and_eq_true,
      satisfiesVertex, vertexParity] at hSat
    dsimp only [sumVertParitiesAux, totalChargeParityAux]
    rw [(beq_iff_eq_bool _ _).1 hSat.1,
        sumVertParities_eq_totalCharge_of_sat G charge a v hSat.2]

private theorem odd_charge_fullVertSet_unsat (G : IndexedGraph) (charge : Nat → Bool)
    (hOdd : totalChargeParity G charge = true) :
    subsetEntails G charge fullVertSet emptyClause = true := by
  apply entailsOnBitLists_of_forall
  intro a hSat
  have hZero := sumVertParitiesAux_zero_all_edges G a G.numEdges (Nat.le_refl G.numEdges)
  have hEq := sumVertParities_eq_totalCharge_of_sat G charge a G.numVerts hSat
  dsimp only [totalChargeParity] at hOdd
  rw [hZero, hOdd] at hEq
  nomatch hEq

-- Structural Lemma F2: Complement witnesses certify `muTseitin G charge emptyClause = G.numVerts`!

private theorem subsetSize_fullVertSet :
    ∀ (m : Nat), subsetSize m fullVertSet = m
  | 0 => rfl
  | k + 1 => by
    dsimp only [subsetSize, fullVertSet]
    simp only [↓reduceIte, subsetSize_fullVertSet k, Nat.add_comm]

private theorem exists_false_of_subsetSize_lt :
    ∀ (m : Nat) (U : Nat → Bool),
      subsetSize m U < m → ∃ r, r < m ∧ U r = false
  | 0, _, hLt => nomatch hLt
  | k + 1, U, hLt => by
    dsimp only [subsetSize] at hLt
    cases hUk : U k with
    | false => exact ⟨k, Nat.lt_succ_self k, hUk⟩
    | true =>
      rw [hUk] at hLt
      simp only [↓reduceIte] at hLt
      rw [Nat.add_comm 1 (subsetSize k U)] at hLt
      obtain ⟨r, hrLt, hUr⟩ :=
        exists_false_of_subsetSize_lt k U (Nat.lt_of_succ_lt_succ hLt)
      exact ⟨r, Nat.lt_succ_of_lt hrLt, hUr⟩

private theorem checkComplementWitnessesAux_get (G : IndexedGraph) (charge : Nat → Bool)
    (wits : Nat → List Nat) :
    ∀ (m r : Nat),
      checkComplementWitnessesAux G charge wits m = true →
      r < m →
      satisfiesSubset G charge (dropVert fullVertSet r) (edgeListAssign (wits r)) = true
  | 0, _, _, hr => nomatch hr
  | k + 1, r, hChk, hr => by
    simp only [checkComplementWitnessesAux, Bool.and_eq_true] at hChk
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with
    | inl hEq => rw [hEq]; exact hChk.1
    | inr hLt => exact checkComplementWitnessesAux_get G charge wits k r hChk.2 hLt

private theorem satisfiesSubsetAux_mono (G : IndexedGraph) (charge : Nat → Bool)
    (U1 U2 : Nat → Bool) (a : Nat → Bool)
    (hSub : ∀ v, U1 v = true → U2 v = true) :
    ∀ (m : Nat),
      satisfiesSubsetAux G charge U2 a m = true →
      satisfiesSubsetAux G charge U1 a m = true
  | 0, _ => rfl
  | v + 1, h2 => by
    simp only [satisfiesSubsetAux, Bool.and_eq_true] at h2 ⊢
    refine ⟨?_, satisfiesSubsetAux_mono G charge U1 U2 a hSub v h2.2⟩
    cases hU1 : U1 v with
    | false => rfl
    | true =>
      rw [hSub v hU1] at h2
      exact h2.1

private theorem complement_witnesses_mu_bot_eq (G : IndexedGraph) (charge : Nat → Bool)
    (wits : Nat → List Nat)
    (hOdd : totalChargeParity G charge = true)
    (hConn : allComplementWitnessesValid G charge wits = true) :
    muTseitin G charge emptyClause = G.numVerts := by
  have hUnsat := odd_charge_fullVertSet_unsat G charge hOdd
  have hUpper : muTseitin G charge emptyClause ≤ G.numVerts := by
    have h1 := muTseitin_le_of_entails G charge fullVertSet emptyClause hUnsat
    rw [subsetSize_fullVertSet G.numVerts] at h1
    exact h1
  obtain ⟨_, hWit⟩ := tseitin_mu_subadditive_and_witnesses_private G charge hUnsat
  obtain ⟨U, hMinU, hSzU, _⟩ := hWit emptyClause
  cases nat_le_or_gt G.numVerts (muTseitin G charge emptyClause) with
  | inl hLower => exact Nat.le_antisymm hUpper hLower
  | inr hLt =>
    rw [← hSzU] at hLt
    obtain ⟨r, hrLt, hUrFalse⟩ := exists_false_of_subsetSize_lt G.numVerts U hLt
    have hSatComp :
        satisfiesSubset G charge (dropVert fullVertSet r) (edgeListAssign (wits r)) = true :=
      checkComplementWitnessesAux_get G charge wits G.numVerts r hConn hrLt
    have hSubToComp : ∀ v, U v = true → dropVert fullVertSet r v = true := by
      intro v hUv
      dsimp only [dropVert, fullVertSet]
      cases hvr : (v == r) with
      | false => rfl
      | true =>
        rw [(beq_iff_eq_nat v r).1 hvr, hUrFalse] at hUv
        nomatch hUv
    have hSatU : satisfiesSubset G charge U (edgeListAssign (wits r)) = true :=
      satisfiesSubsetAux_mono G charge U (dropVert fullVertSet r)
        (edgeListAssign (wits r)) hSubToComp G.numVerts hSatComp
    let ab := packBitList G.numEdges (edgeListAssign (wits r))
    have hAbMem : ab ∈ allBitLists G.numEdges :=
      packBitList_mem_allBitLists G.numEdges (edgeListAssign (wits r))
    have hAgree : ∀ e, e < G.numEdges → nthBool ab e = edgeListAssign (wits r) e :=
      fun e he => nthBool_packBitList G.numEdges (edgeListAssign (wits r)) e he
    have hSatUAb : satisfiesSubset G charge U (nthBool ab) = true := by
      dsimp only [satisfiesSubset] at hSatU ⊢
      rw [satisfiesSubsetAux_congr_assign G charge U (nthBool ab) (edgeListAssign (wits r))
            hAgree G.numVerts]
      exact hSatU
    have hEvalBot := entailsOnBitLists_mem_true G charge U emptyClause
      (allBitLists G.numEdges) ab hMinU.1 hAbMem hSatUAb
    nomatch hEvalBot

-- Structural Lemma F3: Every clause in `tseitinCNF G charge` has `muTseitin ≤ 1` (0 `2^|E|`)!

private def xorMapAssign (a : Nat → Bool) : List Nat → Bool
  | [] => false
  | e :: es => Bool.xor (a e) (xorMapAssign a es)

private theorem xorMapAssign_append_singleton (a : Nat → Bool) :
    ∀ (es : List Nat) (e : Nat),
      xorMapAssign a (es ++ [e]) = Bool.xor (xorMapAssign a es) (a e)
  | [], e => by
    dsimp only [List.nil_append, xorMapAssign]
    cases a e <;> rfl
  | x :: xs, e => by
    dsimp only [List.cons_append, xorMapAssign]
    rw [xorMapAssign_append_singleton a xs e]
    cases a x <;> cases xorMapAssign a xs <;> cases a e <;> rfl

private theorem vertexParityAux_eq_xorMapAssign (G : IndexedGraph) (v : Nat) (a : Nat → Bool) :
    ∀ (k : Nat), vertexParityAux G v a k = xorMapAssign a (incidentEdgesBelow G v k)
  | 0 => rfl
  | e + 1 => by
    dsimp only [vertexParityAux, incidentEdgesBelow]
    rw [vertexParityAux_eq_xorMapAssign G v a e]
    cases edgeIncidenceParity G v e with
    | false => rfl
    | true =>
      simp only [↓reduceIte, xorMapAssign_append_singleton]

private theorem forbidTupleClause_false_imp_xor_eq (a : Nat → Bool) :
    ∀ (es : List Nat) (bs : List Bool),
      es.length = bs.length →
      evalClause (forbidTupleClause es bs) a = false →
      xorMapAssign a es = xorBoolList bs
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => nomatch hLen
  | _ :: _, [], hLen, _ => nomatch hLen
  | e :: es, b :: bs, hLen, hEval => by
    dsimp only [forbidTupleClause, evalClause, evalLiteral] at hEval
    simp only [Bool.or_eq_false_iff] at hEval
    have hae : a e = b := by
      have h1 := hEval.1
      have hHelper : ∀ (x y : Bool), (x == !y) = false → x = y := by
        intro x y; cases x <;> cases y <;> decide
      exact hHelper (a e) b h1
    dsimp only [xorMapAssign, xorBoolList]
    rw [hae, forbidTupleClause_false_imp_xor_eq a es bs (Nat.succ.inj hLen) hEval.2]

private theorem mem_filterViolatingClauses (es : List Nat) (req : Bool) :
    ∀ (ubs : List (List Bool)) (c : Clause),
      c ∈ filterViolatingClauses es req ubs →
      ∃ bs ∈ ubs, (xorBoolList bs == req) = false ∧ c = forbidTupleClause es bs
  | [], _, h => nomatch h
  | bs :: rest, c, h => by
    dsimp only [filterViolatingClauses] at h
    cases hEq : (xorBoolList bs == req) with
    | true =>
      rw [hEq] at h
      simp only [↓reduceIte] at h
      obtain ⟨w, hwMem, hwP⟩ := mem_filterViolatingClauses es req rest c h
      exact ⟨w, List.Mem.tail _ hwMem, hwP⟩
    | false =>
      rw [hEq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact ⟨bs, List.Mem.head _, hEq, rfl⟩
      | tail _ hTl =>
        obtain ⟨w, hwMem, hwP⟩ := mem_filterViolatingClauses es req rest c hTl
        exact ⟨w, List.Mem.tail _ hwMem, hwP⟩

private theorem mem_tseitinCNFAux (G : IndexedGraph) (charge : Nat → Bool) :
    ∀ (m : Nat) (c : Clause),
      c ∈ tseitinCNFAux G charge m → ∃ v, v < m ∧ c ∈ vertexTseitinClauses G charge v
  | 0, _, h => nomatch h
  | v + 1, c, h => by
    dsimp only [tseitinCNFAux] at h
    cases List.mem_append.1 h with
    | inl hPrev =>
      obtain ⟨u, huLt, huMem⟩ := mem_tseitinCNFAux G charge v c hPrev
      exact ⟨u, Nat.lt_succ_of_lt huLt, huMem⟩
    | inr hHere =>
      exact ⟨v, Nat.lt_succ_self v, hHere⟩

private theorem subsetSize_singleton_le_one (v : Nat) :
    ∀ (n : Nat), subsetSize n (singletonVert v) ≤ 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    dsimp only [subsetSize]
    cases hkv : singletonVert v k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact subsetSize_singleton_le_one v k
    | true =>
      simp only [↓reduceIte]
      have hkEq : k = v := (beq_iff_eq_nat k v).1 hkv
      have hZero : ∀ (m : Nat), m ≤ k → subsetSize m (singletonVert v) = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ih =>
          have hjLt : j < v := by rw [← hkEq]; exact Nat.lt_of_succ_le hm
          have hNe : singletonVert v j = false :=
            (beq_false_iff_ne_nat j v).2 (Nat.ne_of_lt hjLt)
          simp only [subsetSize, hNe, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hm))
      rw [hZero k (Nat.le_refl k)]
      exact Nat.le_refl 1

private theorem satisfiesSubsetAux_get_vert (G : IndexedGraph) (charge : Nat → Bool)
    (U : Nat → Bool) (a : Nat → Bool) :
    ∀ (m v : Nat),
      satisfiesSubsetAux G charge U a m = true →
      v < m →
      U v = true →
      satisfiesVertex G charge v a = true
  | 0, _, _, hv, _ => nomatch hv
  | k + 1, v, hSat, hv, hUv => by
    simp only [satisfiesSubsetAux, Bool.and_eq_true] at hSat
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
    | inl hEq =>
      subst hEq
      rw [hUv] at hSat
      exact hSat.1
    | inr hLt =>
      exact satisfiesSubsetAux_get_vert G charge U a k v hSat.2 hLt hUv

private theorem tseitinCNF_axioms_mu_le_one (G : IndexedGraph) (charge : Nat → Bool) :
    ∀ c ∈ tseitinCNF G charge, muTseitin G charge c ≤ 1 := by
  intro c hcMem
  obtain ⟨v, hvLt, hvMem⟩ := mem_tseitinCNFAux G charge G.numVerts c hcMem
  dsimp only [vertexTseitinClauses] at hvMem
  obtain ⟨bs, hbsMem, hXorNe, hcEq⟩ :=
    mem_filterViolatingClauses (incidentEdges G v) (charge v)
      (allBitLists (incidentEdges G v).length) c hvMem
  have hbsLen : bs.length = (incidentEdges G v).length :=
    allBitLists_length (incidentEdges G v).length bs hbsMem
  have hEntSing : subsetEntails G charge (singletonVert v) c = true := by
    apply entailsOnBitLists_of_forall
    intro a hSatSing
    have hSingV : singletonVert v v = true := by simp [singletonVert]
    have hSatV : satisfiesVertex G charge v a = true :=
      satisfiesSubsetAux_get_vert G charge (singletonVert v) a G.numVerts v hSatSing hvLt hSingV
    have hParEq : vertexParity G v a = charge v := (beq_iff_eq_bool _ _).1 hSatV
    cases hEval : evalClause c a with
    | true => rfl
    | false =>
      rw [hcEq] at hEval
      have hXorEq := forbidTupleClause_false_imp_xor_eq a (incidentEdges G v) bs hbsLen.symm hEval
      have hVpXor : vertexParity G v a = xorMapAssign a (incidentEdges G v) :=
        vertexParityAux_eq_xorMapAssign G v a G.numEdges
      rw [← hVpXor, hParEq] at hXorEq
      rw [← hXorEq, beq_self_eq_true] at hXorNe
      nomatch hXorNe
  exact Nat.le_trans
    (muTseitin_le_of_entails G charge (singletonVert v) c hEntSing)
    (subsetSize_singleton_le_one v G.numVerts)

private theorem boundarySize_congr (G : IndexedGraph) (U1 U2 : Nat → Bool)
    (hEq : ∀ v, v < G.numVerts → U1 v = U2 v) :
    ∀ (k : Nat), k ≤ G.numEdges →
      countBoundaryEdgesBelow G U1 k = countBoundaryEdgesBelow G U2 k
  | 0, _ => rfl
  | k + 1, hk => by
    have hEnds := G.endpointsValid k hk
    have hBdryEq : isBoundaryEdge G U1 k = isBoundaryEdge G U2 k := by
      simp only [isBoundaryEdge, hEq (G.endpointA k) hEnds.1, hEq (G.endpointB k) hEnds.2]
    dsimp only [countBoundaryEdgesBelow]
    rw [hBdryEq, boundarySize_congr G U1 U2 hEq k (Nat.le_of_lt hk)]

private theorem checkBdryInInterval_mem (G : IndexedGraph) (lo hi minBdry : Nat) :
    ∀ (ubs : List (List Bool)) (ub : List Bool),
      checkBdryInInterval G lo hi minBdry ubs = true →
      ub ∈ ubs →
      lo < subsetSize G.numVerts (nthBool ub) →
      subsetSize G.numVerts (nthBool ub) ≤ hi →
      minBdry ≤ boundarySize G (nthBool ub)
  | [], _, _, hMem, _, _ => nomatch hMem
  | hd :: tl, ub, hChk, hMem, hLo, hHi => by
    simp only [checkBdryInInterval, Bool.and_eq_true] at hChk
    cases hMem with
    | head =>
      have hCond : (Nat.blt lo (subsetSize G.numVerts (nthBool hd)) &&
                    Nat.ble (subsetSize G.numVerts (nthBool hd)) hi) = true := by
        rw [(nat_blt_iff_lt _ _).2 hLo, (nat_ble_iff_le _ _).2 hHi]; rfl
      have hOr := hChk.1
      rw [hCond] at hOr
      exact (nat_ble_iff_le _ _).1 hOr
    | tail _ hTail =>
      exact checkBdryInInterval_mem G lo hi minBdry tl ub hChk.2 hTail hLo hHi

private theorem checkBdryInInterval_sound (G : IndexedGraph) (lo hi minBdry : Nat)
    (hChk : checkBdryInInterval G lo hi minBdry (allBitLists G.numVerts) = true)
    (U : Nat → Bool)
    (hLo : lo < subsetSize G.numVerts U)
    (hHi : subsetSize G.numVerts U ≤ hi) :
    minBdry ≤ boundarySize G U := by
  let ub := packBitList G.numVerts U
  have hMem : ub ∈ allBitLists G.numVerts := packBitList_mem_allBitLists G.numVerts U
  have hAgree : ∀ v, v < G.numVerts → nthBool ub v = U v :=
    fun v hv => nthBool_packBitList G.numVerts U v hv
  have hSzEq : subsetSize G.numVerts (nthBool ub) = subsetSize G.numVerts U :=
    subsetSize_congr G.numVerts (nthBool ub) U hAgree
  have hBdryEq : boundarySize G (nthBool ub) = boundarySize G U :=
    boundarySize_congr G (nthBool ub) U hAgree G.numEdges (Nat.le_refl G.numEdges)
  rw [← hBdryEq]
  apply checkBdryInInterval_mem G lo hi minBdry (allBitLists G.numVerts) ub hChk hMem
  · rw [hSzEq]; exact hLo
  · rw [hSzEq]; exact hHi

private theorem width_mem_le_dagWidth :
    ∀ (lines : List (Clause × ResStep)) (line : Clause × ResStep),
      line ∈ lines → width line.1 ≤ dagWidth lines
  | [], _, hMem => nomatch hMem
  | (c, _) :: rest, line, hMem => by
    dsimp only [dagWidth]
    cases hMem with
    | head => exact Nat.le_max_left (width c) (dagWidth rest)
    | tail _ hTail =>
      exact Nat.le_trans (width_mem_le_dagWidth rest line hTail)
        (Nat.le_max_right (width c) (dagWidth rest))

-- Constructive Choice-Free Tree-Resolution Completeness & Odd-Charge Tseitin Non-Vacuity

private theorem evalClause_filterOutVar_of_hasLit_false (v : Nat) (val : Bool)
    (a : Nat → Bool) :
    ∀ (c : Clause),
      hasLit v val c = false →
      evalClause (filterOutVar v c) a = evalClause c (setAssign a v val)
  | [], _ => rfl
  | (u, b) :: rest, hNo => by
    simp only [hasLit, Bool.or_eq_false_iff] at hNo
    dsimp only [filterOutVar]
    cases huv : (u == v) with
    | true =>
      simp only [↓reduceIte]
      have huEq : u = v := (beq_iff_eq_nat u v).1 huv
      subst huEq
      rw [huv, Bool.true_and] at hNo
      dsimp only [evalClause, evalLiteral, setAssign]
      rw [huv]
      simp only [↓reduceIte]
      have hValNe : (val == b) = false := by
        cases val <;> cases b <;> first | rfl | nomatch hNo.1
      rw [hValNe, Bool.false_or]
      exact evalClause_filterOutVar_of_hasLit_false u val a rest hNo.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalClause, evalLiteral, setAssign, huv]
      rw [evalClause_filterOutVar_of_hasLit_false v val a rest hNo.2]

private theorem evalCNF_restrictCNF_eq (v : Nat) (val : Bool) (a : Nat → Bool) :
    ∀ (F : CNF), evalCNF (restrictCNF v val F) a = evalCNF F (setAssign a v val)
  | [] => rfl
  | c :: cs => by
    dsimp only [restrictCNF, restrictClause]
    cases hHas : hasLit v val c with
    | true =>
      simp only [↓reduceIte, evalCNF]
      have hSetVal : setAssign a v val v = val := by simp [setAssign]
      have hTrue : evalClause c (setAssign a v val) = true :=
        hasLit_eval_true c v val (setAssign a v val) hHas hSetVal
      rw [hTrue, Bool.true_and]
      exact evalCNF_restrictCNF_eq v val a cs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCNF]
      rw [evalClause_filterOutVar_of_hasLit_false v val a c hHas,
          evalCNF_restrictCNF_eq v val a cs]

private theorem clauseVarsBelow_filterOutVar_pred (n : Nat) :
    ∀ (c : Clause),
      clauseVarsBelow (n + 1) c = true →
      clauseVarsBelow n (filterOutVar n c) = true
  | [], _ => rfl
  | (u, b) :: rest, hBel => by
    simp only [clauseVarsBelow, Bool.and_eq_true] at hBel
    dsimp only [filterOutVar]
    cases hun : (u == n) with
    | true =>
      simp only [↓reduceIte]
      exact clauseVarsBelow_filterOutVar_pred n rest hBel.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, clauseVarsBelow, Bool.and_eq_true]
      have huLtSucc : u < n + 1 := (nat_blt_iff_lt u (n + 1)).1 hBel.1
      have huNe : u ≠ n := (beq_false_iff_ne_nat u n).1 hun
      have huLt : u < n := by
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ huLtSucc) with
        | inl hEq => exact False.elim (huNe hEq)
        | inr hLt => exact hLt
      exact ⟨(nat_blt_iff_lt u n).2 huLt, clauseVarsBelow_filterOutVar_pred n rest hBel.2⟩

private theorem allClausesVarsBelow_restrictCNF_pred (n : Nat) (val : Bool) :
    ∀ (F : CNF),
      allClausesVarsBelow (n + 1) F = true →
      allClausesVarsBelow n (restrictCNF n val F) = true
  | [], _ => rfl
  | c :: cs, hBel => by
    simp only [allClausesVarsBelow, Bool.and_eq_true] at hBel
    dsimp only [restrictCNF, restrictClause]
    cases hasLit n val c with
    | true =>
      simp only [↓reduceIte]
      exact allClausesVarsBelow_restrictCNF_pred n val cs hBel.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, allClausesVarsBelow, Bool.and_eq_true]
      exact ⟨clauseVarsBelow_filterOutVar_pred n c hBel.1,
             allClausesVarsBelow_restrictCNF_pred n val cs hBel.2⟩

private theorem clauseVarsBelow_zero_eq_nil :
    ∀ (c : Clause), clauseVarsBelow 0 c = true → c = emptyClause
  | [], _ => rfl
  | (u, _) :: _, h => by
    simp only [clauseVarsBelow, Bool.and_eq_true] at h
    exact False.elim (Nat.not_lt_zero u ((nat_blt_iff_lt u 0).1 h.1))

private theorem unsat_implies_exists_validTree :
    ∀ (nVars : Nat) (F : CNF),
      allClausesVarsBelow nVars F = true →
      (∀ a : Nat → Bool, evalCNF F a = false) →
      ∃ T : ResTree, validTree F T = true ∧ T.conclusion = emptyClause
  | 0, [], _, hUnsat => by
    have h := hUnsat (fun _ => false)
    nomatch h
  | 0, c :: _, hBel, _ => by
    simp only [allClausesVarsBelow, Bool.and_eq_true] at hBel
    have hcEmpty : c = emptyClause := clauseVarsBelow_zero_eq_nil c hBel.1
    refine ⟨.leaf 0 emptyClause, ?_, rfl⟩
    simp [validTree, nthClause, hcEmpty]
  | n + 1, F, hBel, hUnsat => by
    have hBel0 := allClausesVarsBelow_restrictCNF_pred n false F hBel
    have hBel1 := allClausesVarsBelow_restrictCNF_pred n true F hBel
    have hUnsat0 : ∀ a : Nat → Bool, evalCNF (restrictCNF n false F) a = false := by
      intro a; rw [evalCNF_restrictCNF_eq]; exact hUnsat (setAssign a n false)
    have hUnsat1 : ∀ a : Nat → Bool, evalCNF (restrictCNF n true F) a = false := by
      intro a; rw [evalCNF_restrictCNF_eq]; exact hUnsat (setAssign a n true)
    obtain ⟨t0, ht0V, ht0B⟩ := unsat_implies_exists_validTree n (restrictCNF n false F) hBel0 hUnsat0
    obtain ⟨t1, ht1V, ht1B⟩ := unsat_implies_exists_validTree n (restrictCNF n true F) hBel1 hUnsat1
    obtain ⟨hSV, hSB, _⟩ := bsw_lemma_3_2_width_stitching n false F t0 t1 ht0V ht0B ht1V ht1B
    exact ⟨stitchRefutations n false F t0 t1, hSV, hSB⟩

private theorem incidentEdgesBelow_mem_lt (G : IndexedGraph) (v : Nat) :
    ∀ (k e : Nat), e ∈ incidentEdgesBelow G v k → e < k
  | 0, _, h => nomatch h
  | k + 1, e, h => by
    dsimp only [incidentEdgesBelow] at h
    cases hE : edgeIncidenceParity G v k with
    | false =>
      rw [hE] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact Nat.lt_succ_of_lt (incidentEdgesBelow_mem_lt G v k e h)
    | true =>
      rw [hE] at h
      simp only [↓reduceIte] at h
      cases List.mem_append.1 h with
      | inl hPrev => exact Nat.lt_succ_of_lt (incidentEdgesBelow_mem_lt G v k e hPrev)
      | inr hSing =>
        cases hSing with
        | head => exact Nat.lt_succ_self k
        | tail _ hNil => nomatch hNil

private theorem clauseVarsBelow_forbidTupleClause (n : Nat) :
    ∀ (es : List Nat) (bs : List Bool),
      (∀ e ∈ es, e < n) →
      clauseVarsBelow n (forbidTupleClause es bs) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | e :: es, _ :: bs, hSub => by
    simp only [forbidTupleClause, clauseVarsBelow, Bool.and_eq_true]
    exact ⟨(nat_blt_iff_lt e n).2 (hSub e (List.Mem.head _)),
      clauseVarsBelow_forbidTupleClause n es bs (fun x hx => hSub x (List.Mem.tail _ hx))⟩

private theorem allClausesVarsBelow_append (n : Nat) :
    ∀ (xs ys : CNF),
      allClausesVarsBelow n xs = true →
      allClausesVarsBelow n ys = true →
      allClausesVarsBelow n (xs ++ ys) = true
  | [], _, _, hY => hY
  | c :: cs, ys, hX, hY => by
    simp only [List.cons_append, allClausesVarsBelow, Bool.and_eq_true] at hX ⊢
    exact ⟨hX.1, allClausesVarsBelow_append n cs ys hX.2 hY⟩

private theorem allClausesVarsBelow_filterViolating (n : Nat) (es : List Nat) (req : Bool)
    (hSub : ∀ e ∈ es, e < n) :
    ∀ (ubs : List (List Bool)),
      allClausesVarsBelow n (filterViolatingClauses es req ubs) = true
  | [] => rfl
  | bs :: rest => by
    dsimp only [filterViolatingClauses]
    cases xorBoolList bs == req with
    | true =>
      simp only [↓reduceIte]
      exact allClausesVarsBelow_filterViolating n es req hSub rest
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, allClausesVarsBelow, Bool.and_eq_true]
      exact ⟨clauseVarsBelow_forbidTupleClause n es bs hSub,
             allClausesVarsBelow_filterViolating n es req hSub rest⟩

private theorem allClausesVarsBelow_tseitinCNFAux (G : IndexedGraph) (charge : Nat → Bool) :
    ∀ (m : Nat), allClausesVarsBelow G.numEdges (tseitinCNFAux G charge m) = true
  | 0 => rfl
  | v + 1 => by
    dsimp only [tseitinCNFAux, vertexTseitinClauses]
    apply allClausesVarsBelow_append
    · exact allClausesVarsBelow_tseitinCNFAux G charge v
    · apply allClausesVarsBelow_filterViolating
      intro e he
      exact incidentEdgesBelow_mem_lt G v G.numEdges e he

private def mapAssignList (a : Nat → Bool) : List Nat → List Bool
  | [] => []
  | e :: es => a e :: mapAssignList a es

private theorem cons_mem_extendBitLists (b : Bool) :
    ∀ (ubs : List (List Bool)) (bs : List Bool),
      bs ∈ ubs → (b :: bs) ∈ extendBitLists ubs
  | [], _, h => nomatch h
  | _ :: tl, bs, h => by
    dsimp only [extendBitLists]
    cases h with
    | head =>
      cases b with
      | false => exact List.Mem.head _
      | true => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ hTl =>
      exact List.Mem.tail _ (List.Mem.tail _ (cons_mem_extendBitLists b tl bs hTl))

private theorem mapAssignList_mem_allBitLists (a : Nat → Bool) :
    ∀ (es : List Nat), mapAssignList a es ∈ allBitLists es.length
  | [] => List.Mem.head _
  | e :: es =>
    cons_mem_extendBitLists (a e) (allBitLists es.length) (mapAssignList a es)
      (mapAssignList_mem_allBitLists a es)

private theorem xorBoolList_mapAssignList (a : Nat → Bool) :
    ∀ (es : List Nat), xorBoolList (mapAssignList a es) = xorMapAssign a es
  | [] => rfl
  | e :: es => by
    simp only [mapAssignList, xorBoolList, xorMapAssign, xorBoolList_mapAssignList a es]

private theorem evalClause_forbidTupleClause_mapAssignList (a : Nat → Bool) :
    ∀ (es : List Nat), evalClause (forbidTupleClause es (mapAssignList a es)) a = false
  | [] => rfl
  | e :: es => by
    dsimp only [mapAssignList, forbidTupleClause, evalClause, evalLiteral]
    have hHead : (a e == !(a e)) = false := by cases a e <;> rfl
    rw [hHead, Bool.false_or]
    exact evalClause_forbidTupleClause_mapAssignList a es

private theorem mem_filterViolatingClauses_of_ne (es : List Nat) (req : Bool) :
    ∀ (ubs : List (List Bool)) (bs : List Bool),
      bs ∈ ubs →
      (xorBoolList bs == req) = false →
      forbidTupleClause es bs ∈ filterViolatingClauses es req ubs
  | [], _, h, _ => nomatch h
  | hd :: tl, bs, hMem, hNe => by
    dsimp only [filterViolatingClauses]
    cases hMem with
    | head =>
      rw [hNe]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.Mem.head _
    | tail _ hTl =>
      cases xorBoolList hd == req with
      | true =>
        simp only [↓reduceIte]
        exact mem_filterViolatingClauses_of_ne es req tl bs hTl hNe
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.Mem.tail _ (mem_filterViolatingClauses_of_ne es req tl bs hTl hNe)

private theorem vertexTseitinClauses_sub_tseitinCNFAux (G : IndexedGraph) (charge : Nat → Bool) :
    ∀ (m v : Nat) (c : Clause),
      v < m → c ∈ vertexTseitinClauses G charge v → c ∈ tseitinCNFAux G charge m
  | 0, _, _, hv, _ => nomatch hv
  | k + 1, v, c, hv, hc => by
    dsimp only [tseitinCNFAux]
    apply List.mem_append.2
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
    | inl hEq => subst hEq; exact Or.inr hc
    | inr hLt => exact Or.inl (vertexTseitinClauses_sub_tseitinCNFAux G charge k v c hLt hc)

private theorem satisfiesSubsetAux_full_of_all_verts (G : IndexedGraph) (charge : Nat → Bool)
    (a : Nat → Bool) :
    ∀ (m : Nat),
      (∀ v, v < m → satisfiesVertex G charge v a = true) →
      satisfiesSubsetAux G charge fullVertSet a m = true
  | 0, _ => rfl
  | k + 1, hAll => by
    simp only [satisfiesSubsetAux, fullVertSet, ↓reduceIte, Bool.and_eq_true]
    exact ⟨hAll k (Nat.lt_succ_self k),
      satisfiesSubsetAux_full_of_all_verts G charge a k
        (fun v hv => hAll v (Nat.lt_succ_of_lt hv))⟩

private theorem tseitinCNF_unsat_of_odd_charge (G : IndexedGraph) (charge : Nat → Bool)
    (hOdd : totalChargeParity G charge = true) :
    ∀ (a : Nat → Bool), evalCNF (tseitinCNF G charge) a = false := by
  intro a
  cases hEv : evalCNF (tseitinCNF G charge) a with
  | false => rfl
  | true =>
    have hAllV : ∀ v, v < G.numVerts → satisfiesVertex G charge v a = true := by
      intro v hv
      let es := incidentEdges G v
      let bs := mapAssignList a es
      cases hPar : (xorBoolList bs == charge v) with
      | true =>
        dsimp only [satisfiesVertex, vertexParity]
        rw [vertexParityAux_eq_xorMapAssign G v a G.numEdges]
        change (xorMapAssign a es == charge v) = true
        rw [← xorBoolList_mapAssignList a es]
        exact hPar
      | false =>
        have hMemV : forbidTupleClause es bs ∈ vertexTseitinClauses G charge v :=
          mem_filterViolatingClauses_of_ne es (charge v) (allBitLists es.length) bs
            (mapAssignList_mem_allBitLists a es) hPar
        have hMemCNF : forbidTupleClause es bs ∈ tseitinCNF G charge :=
          vertexTseitinClauses_sub_tseitinCNFAux G charge G.numVerts v
            (forbidTupleClause es bs) hv hMemV
        have hClTrue := evalCNF_mem (tseitinCNF G charge) a (forbidTupleClause es bs) hEv hMemCNF
        rw [evalClause_forbidTupleClause_mapAssignList a es] at hClTrue
        nomatch hClTrue
    have hSatFull : satisfiesSubset G charge fullVertSet a = true :=
      satisfiesSubsetAux_full_of_all_verts G charge a G.numVerts hAllV
    let ab := packBitList G.numEdges a
    have hAbMem : ab ∈ allBitLists G.numEdges := packBitList_mem_allBitLists G.numEdges a
    have hAgree : ∀ e, e < G.numEdges → nthBool ab e = a e :=
      fun e he => nthBool_packBitList G.numEdges a e he
    have hSatAb : satisfiesSubset G charge fullVertSet (nthBool ab) = true := by
      dsimp only [satisfiesSubset] at hSatFull ⊢
      rw [satisfiesSubsetAux_congr_assign G charge fullVertSet (nthBool ab) a hAgree G.numVerts]
      exact hSatFull
    have hUnsat := odd_charge_fullVertSet_unsat G charge hOdd
    have hBotTrue := entailsOnBitLists_mem_true G charge fullVertSet emptyClause
      (allBitLists G.numEdges) ab hUnsat hAbMem hSatAb
    nomatch hBotTrue

private theorem tseitinCNF_exists_refutations_of_odd_charge (G : IndexedGraph)
    (charge : Nat → Bool) (hOdd : totalChargeParity G charge = true) :
    (∃ lines : List (Clause × ResStep),
      validRefutation (tseitinCNF G charge) lines = true) ∧
    (∃ T : ResTree,
      validTree (tseitinCNF G charge) T = true ∧ T.conclusion = emptyClause) := by
  obtain ⟨T, hTV, hTB⟩ :=
    unsat_implies_exists_validTree G.numEdges (tseitinCNF G charge)
      (allClausesVarsBelow_tseitinCNFAux G charge G.numVerts)
      (tseitinCNF_unsat_of_odd_charge G charge hOdd)
  obtain ⟨hRef, _⟩ := (tree_and_dag_refutation_width_equivalence (tseitinCNF G charge)).1 T hTV hTB
  exact ⟨⟨treeToLines T, hRef⟩, ⟨T, hTV, hTB⟩⟩

/-- Theorem 9 (Master Structural Connected Odd-Charge Tseitin Expansion-to-Width & Tree-Size Engine): -/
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
  have hMuBot : muTseitin G charge emptyClause = G.numVerts :=
    complement_witnesses_mu_bot_eq G charge wits hOdd hConn
  obtain ⟨hExDag, hExTree⟩ := tseitinCNF_exists_refutations_of_odd_charge G charge hOdd
  have hUnsat : subsetEntails G charge fullVertSet emptyClause = true :=
    odd_charge_fullVertSet_unsat G charge hOdd
  obtain ⟨hSub, hWit⟩ := tseitin_mu_subadditive_and_witnesses_private G charge hUnsat
  have hAx : ∀ c ∈ tseitinCNF G charge, muTseitin G charge c ≤ 1 :=
    tseitinCNF_axioms_mu_le_one G charge
  have hDagLower : ∀ lines : List (Clause × ResStep),
      validRefutation (tseitinCNF G charge) lines = true →
      minBdry ≤ dagWidth lines := by
    intro lines hValid
    have hBotGt : s + s < muTseitin G charge emptyClause := by
      rw [hMuBot]; exact hInterval
    obtain ⟨line, hLineMem, hLo, hHi⟩ :=
      bsw_subadditive_interval_private (tseitinCNF G charge) lines
        (muTseitin G charge) s hValid hs hAx hSub hBotGt
    obtain ⟨U, _, hSzU, hBdryLeW⟩ := hWit line.1
    rw [← hSzU] at hLo hHi
    have hBdryGe : minBdry ≤ boundarySize G U :=
      checkBdryInInterval_sound G s (s + s) minBdry hExpand U hLo hHi
    exact Nat.le_trans hBdryGe
      (Nat.le_trans hBdryLeW (width_mem_le_dagWidth lines line hLineMem))
  refine ⟨hMuBot, hExDag, hExTree, hDagLower, ?_⟩
  intro T hTVal hTBot
  obtain ⟨hRef, hWEq⟩ :=
    (tree_and_dag_refutation_width_equivalence (tseitinCNF G charge)).1 T hTVal hTBot
  have hTreeW : minBdry ≤ treeWidth T := by
    rw [← hWEq]
    exact hDagLower (treeToLines T) hRef
  have hLeaves : 2 ^ d ≤ treeLeaves T :=
    (bsw_tree_size_width_theorem (tseitinCNF G charge) d minBdry hGap hDagLower T hTVal hTBot).1
  exact ⟨hTreeW, hLeaves⟩

/-- Theorem 10 (Odd-Charge `K_4` Width `≥ 4` & Tree-Resolution Lower Bound): -/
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
  have hInit : initWidth k4OddTseitinCNF = 3 :=
    (Nat.mul_one (initWidth k4OddTseitinCNF)).symm.trans rfl
  have hExpand : checkBdryInInterval k4Graph 1 2 4 (allBitLists 4) = true := rfl
  have hOdd : totalChargeParity k4Graph oddZeroCharge = true := rfl
  have hConn : allComplementWitnessesValid k4Graph oddZeroCharge k4ComplementEdges = true := rfl
  have hGap : initWidth k4OddTseitinCNF + 1 ≤ 4 := by rw [hInit]; decide
  obtain ⟨_, hExDag, hExTree, hDag, hTree⟩ :=
    structural_connected_odd_tseitin_expansion_to_width_and_tree_size
      k4Graph oddZeroCharge k4ComplementEdges 1 4 1
      hOdd hConn (Nat.le_refl 1) (by decide) hExpand hGap
  refine ⟨hInit, hExpand, hExDag, hExTree, hDag, ?_⟩
  intro T hVal hBot
  obtain ⟨hTW, hPow1⟩ := hTree T hVal hBot
  have hPow2 : 4 ≤ treeLeaves T :=
    (bsw_tree_size_width_theorem k4OddTseitinCNF 1 4 hGap hDag T hVal hBot).2
      (by rw [hInit]; decide) (Nat.le_refl 1)
  exact ⟨hTW, hPow1, hPow2⟩

set_option maxRecDepth 200000 in
/-- Theorem 11 (3-Regular Petersen Cubic Expander `Pet_10` Strict Width Growth `5 > 4 > 3` & Tree Bound): -/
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
  have hInit : initWidth petersenOddTseitinCNF = 3 := rfl
  have hExpand : checkBdryInInterval petersenGraph 2 4 5 (allBitLists 10) = true := rfl
  have hOdd : totalChargeParity petersenGraph oddZeroCharge = true := rfl
  have hConn : allComplementWitnessesValid petersenGraph oddZeroCharge petersenComplementEdges = true := rfl
  have hGap : initWidth petersenOddTseitinCNF + 2 ≤ 5 := by rw [hInit]; decide
  obtain ⟨hMu, hExDag, hExTree, hDag, hTree⟩ :=
    structural_connected_odd_tseitin_expansion_to_width_and_tree_size
      petersenGraph oddZeroCharge petersenComplementEdges 2 5 2
      hOdd hConn (by decide) (by decide) hExpand hGap
  refine ⟨hInit, hExpand, hMu, hExDag, hExTree, hDag, ?_⟩
  intro T hVal hBot
  obtain ⟨hTW, hPow2⟩ := hTree T hVal hBot
  have hPow3 : 8 ≤ treeLeaves T :=
    (bsw_tree_size_width_theorem petersenOddTseitinCNF 2 5 hGap hDag T hVal hBot).2
      (by rw [hInit]; decide) (by decide)
  exact ⟨hTW, hPow2, hPow3⟩

set_option maxRecDepth 200000 in
/-- Theorem 12 (High-Expansion Odd-Charge `K_6` Cut Expansion `≥ 8` & Exponential Tree Bound `≥ 2^3`): -/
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
  have hInit : initWidth k6OddTseitinCNF = 5 := rfl
  have hExpand : checkBdryInInterval k6Graph 2 4 8 (allBitLists 6) = true := rfl
  have hOdd : totalChargeParity k6Graph oddZeroCharge = true := rfl
  have hConn : allComplementWitnessesValid k6Graph oddZeroCharge k6ComplementEdges = true := rfl
  have hGap : initWidth k6OddTseitinCNF + 3 ≤ 8 := by rw [hInit]; decide
  obtain ⟨hMu, hExDag, hExTree, hDag, hTree⟩ :=
    structural_connected_odd_tseitin_expansion_to_width_and_tree_size
      k6Graph oddZeroCharge k6ComplementEdges 2 8 3
      hOdd hConn (by decide) (by decide) hExpand hGap
  refine ⟨hInit, hExpand, hMu, hExDag, hExTree, hDag, ?_⟩
  intro T hVal hBot
  obtain ⟨hTW, hPow3⟩ := hTree T hVal hBot
  have hPow4 : 16 ≤ treeLeaves T :=
    (bsw_tree_size_width_theorem k6OddTseitinCNF 3 8 hGap hDag T hVal hBot).2
      (by rw [hInit]; decide) (by decide)
  exact ⟨hTW, hPow3, hPow4⟩

set_option maxRecDepth 200000 in
/-- Theorem 13 (Disconnected-Graph Boundary Falsifier on `K_3 ⊔ K_3`): -/
theorem falsifier_disconnected_k3_disjoint_collapses_expansion_and_tree_bound :
    k3DisjointGraph.numVerts = 6 ∧
    totalChargeParity k3DisjointGraph oddZeroCharge = true ∧
    boundarySize k3DisjointGraph k3FirstComponent = 0 ∧
    checkBdryInInterval k3DisjointGraph 2 4 1 (allBitLists 6) = false ∧
    muTseitin k3DisjointGraph oddZeroCharge emptyClause = 3 ∧
    validTree (tseitinCNF k3DisjointGraph oddZeroCharge) k3DisjointTreeRefutation = true ∧
    k3DisjointTreeRefutation.conclusion = emptyClause ∧
    treeWidth k3DisjointTreeRefutation = 2 ∧
    treeLeaves k3DisjointTreeRefutation = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- Theorem 14 (Even-Charge Satisfiability Falsifier on `K_6` & `Petersen_10`): -/
theorem falsifier_even_charge_k6_and_petersen_satisfiable_no_refutation :
    totalChargeParity k6Graph k6EvenCharge = false ∧
    evalCNF (tseitinCNF k6Graph k6EvenCharge) k6EvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF k6Graph k6EvenCharge) T emptyClause = false) ∧
    totalChargeParity petersenGraph petersenEvenCharge = false ∧
    evalCNF (tseitinCNF petersenGraph petersenEvenCharge) petersenEvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF petersenGraph petersenEvenCharge) T emptyClause = false) := by
  have hK6Par : totalChargeParity k6Graph k6EvenCharge = false := rfl
  have hK6Sat : evalCNF (tseitinCNF k6Graph k6EvenCharge) k6EvenWitnessAssign = true := rfl
  have hPetPar : totalChargeParity petersenGraph petersenEvenCharge = false := rfl
  have hPetSat : evalCNF (tseitinCNF petersenGraph petersenEvenCharge) petersenEvenWitnessAssign = true := rfl
  refine ⟨hK6Par, hK6Sat, ?_, hPetPar, hPetSat, ?_⟩
  · intro T
    cases hDer : treeDerives (tseitinCNF k6Graph k6EvenCharge) T emptyClause with
    | false => rfl
    | true =>
      have hUnsat := ((tree_derives_sound_and_refutation_unsat
        (tseitinCNF k6Graph k6EvenCharge) T).2 hDer).2 k6EvenWitnessAssign
      rw [hK6Sat] at hUnsat
      nomatch hUnsat
  · intro T
    cases hDer : treeDerives (tseitinCNF petersenGraph petersenEvenCharge) T emptyClause with
    | false => rfl
    | true =>
      have hUnsat := ((tree_derives_sound_and_refutation_unsat
        (tseitinCNF petersenGraph petersenEvenCharge) T).2 hDer).2 petersenEvenWitnessAssign
      rw [hPetSat] at hUnsat
      nomatch hUnsat

end BSWSizeWidthAndTrees
