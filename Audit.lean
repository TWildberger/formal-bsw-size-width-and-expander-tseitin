/-
Compile-Time & `#eval` Axiom, Kernel `0 Nat.sub`, and `Challenge` <-> `Solution` Parity Audit
(`Audit.lean`) for Worker 20B (`w20b_formal_bsw_size_width_and_trees`).
Palomar v0.4 `module` header compatible; enforces choice-free pure-`Init` foundations
(`permittedAxioms = [propext, Quot.sound]`, `0 sorryAx`, `0 Classical.choice`,
`0 Lean.ofReduceBool`, `0 Nat.sub`).
-/
module

import all Solution
public meta import Lean

@[expose] public section

open Lean

def expectedTheorems : List Name :=
  [ `BSWSizeWidthAndTrees.tree_derives_sound_and_refutation_unsat
  , `BSWSizeWidthAndTrees.tree_and_dag_refutation_width_equivalence
  , `BSWSizeWidthAndTrees.restrict_tree_preserves_derivation_and_shrinks_pivot
  , `BSWSizeWidthAndTrees.bsw_lemma_3_2_width_stitching
  , `BSWSizeWidthAndTrees.bsw_tree_width_compression_of_small_size
  , `BSWSizeWidthAndTrees.bsw_tree_size_width_theorem
  , `BSWSizeWidthAndTrees.restrict_dag_preserves_refutation_and_kills_satisfied_wide_clauses
  , `BSWSizeWidthAndTrees.dag_greedy_high_degree_incidence_and_restriction_step
  , `BSWSizeWidthAndTrees.structural_connected_odd_tseitin_expansion_to_width_and_tree_size
  , `BSWSizeWidthAndTrees.k4_odd_tseitin_width_ge_4_and_tree_lower_bound
  , `BSWSizeWidthAndTrees.petersen_cubic_expander_width_ge_5_and_tree_lower_bound
  , `BSWSizeWidthAndTrees.k6_odd_tseitin_cut_expansion_8_and_tree_size_ge_8
  , `BSWSizeWidthAndTrees.falsifier_disconnected_k3_disjoint_collapses_expansion_and_tree_bound
  , `BSWSizeWidthAndTrees.falsifier_even_charge_k6_and_petersen_satisfiable_no_refutation
  ]

def permittedAxioms : List Name :=
  [`propext, `Quot.sound]

-- Compile-time exact type-signature verification of all 14 exported theorems
-- copied verbatim from `Challenge.lean` and attributed to `Solution.<thm>`:
section SignatureTypeChecks
open BSWSizeWidthAndTrees

private theorem sigCheck1
    (F : CNF) (T : ResTree) :
    (∀ (C : Clause) (a : Nat → Bool),
      treeDerives F T C = true → evalCNF F a = true → evalClause C a = true) ∧
    (treeDerives F T emptyClause = true →
      T.conclusion = emptyClause ∧ ∀ a : Nat → Bool, evalCNF F a = false) :=
  BSWSizeWidthAndTrees.tree_derives_sound_and_refutation_unsat F T

private theorem sigCheck2
    (F : CNF) :
    (∀ T : ResTree,
      validTree F T = true → T.conclusion = emptyClause →
      validRefutation F (treeToLines T) = true ∧ dagWidth (treeToLines T) = treeWidth T) ∧
    (∀ lines : List (Clause × ResStep),
      validRefutation F lines = true →
      ∃ T : ResTree,
        validTree F T = true ∧ T.conclusion = emptyClause ∧ treeWidth T ≤ dagWidth lines) :=
  BSWSizeWidthAndTrees.tree_and_dag_refutation_width_equivalence F

private theorem sigCheck3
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
      treeLeaves L + treeLeaves R = treeLeaves (.node v emptyClause L R)) :=
  BSWSizeWidthAndTrees.restrict_tree_preserves_derivation_and_shrinks_pivot v F

private theorem sigCheck4
    (v : Nat) (smallVal : Bool) (F : CNF) (tSmall tLarge : ResTree)
    (hSmall : validTree (restrictCNF v smallVal F) tSmall = true)
    (hSmallBot : tSmall.conclusion = emptyClause)
    (hLarge : validTree (restrictCNF v (!smallVal) F) tLarge = true)
    (hLargeBot : tLarge.conclusion = emptyClause) :
    let T := stitchRefutations v smallVal F tSmall tLarge
    validTree F T = true ∧
    T.conclusion = emptyClause ∧
    treeWidth T ≤ Nat.max (initWidth F) (Nat.max (treeWidth tSmall + 1) (treeWidth tLarge)) :=
  BSWSizeWidthAndTrees.bsw_lemma_3_2_width_stitching
    v smallVal F tSmall tLarge hSmall hSmallBot hLarge hLargeBot

private theorem sigCheck5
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
  BSWSizeWidthAndTrees.bsw_tree_width_compression_of_small_size m w0 F T hInit hValid hBot

private theorem sigCheck6
    (F : CNF) (d wMin : Nat)
    (hGap : initWidth F + d ≤ wMin)
    (hMinWidth : ∀ lines : List (Clause × ResStep),
      validRefutation F lines = true → wMin ≤ dagWidth lines)
    (T : ResTree)
    (hValid : validTree F T = true)
    (hBot : T.conclusion = emptyClause) :
    2 ^ d ≤ treeLeaves T ∧
    (1 ≤ initWidth F → 1 ≤ d → 2 ^ (d + 1) ≤ treeLeaves T) :=
  BSWSizeWidthAndTrees.bsw_tree_size_width_theorem F d wMin hGap hMinWidth T hValid hBot

private theorem sigCheck7
    (v : Nat) (val : Bool) (minW : Nat) (F : CNF) (lines : List (Clause × ResStep))
    (hValid : validRefutation F lines = true) :
    let lines' := restrictDAG v val F lines
    validRefutation (restrictCNF v val F) lines' = true ∧
    dagWidth lines' ≤ dagWidth lines ∧
    lines'.length ≤ lines.length ∧
    countWideClauses minW (clausesOf lines') +
      litHitWideCount minW v val (clausesOf lines) ≤
      countWideClauses minW (clausesOf lines) :=
  BSWSizeWidthAndTrees.restrict_dag_preserves_refutation_and_kills_satisfied_wide_clauses
    v val minW F lines hValid

private theorem sigCheck8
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
      countWideClauses minW (clausesOf lines) :=
  BSWSizeWidthAndTrees.dag_greedy_high_degree_incidence_and_restriction_step
    nVars minW F lines hn hValid hVars

private theorem sigCheck9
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
      minBdry ≤ treeWidth T ∧ 2 ^ d ≤ treeLeaves T) :=
  BSWSizeWidthAndTrees.structural_connected_odd_tseitin_expansion_to_width_and_tree_size
    G charge wits s minBdry d hOdd hConn hs hInterval hExpand hGap

private theorem sigCheck10 :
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
      4 ≤ treeWidth T ∧ 2 ^ 1 ≤ treeLeaves T ∧ 4 ≤ treeLeaves T) :=
  BSWSizeWidthAndTrees.k4_odd_tseitin_width_ge_4_and_tree_lower_bound

private theorem sigCheck11 :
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
      5 ≤ treeWidth T ∧ 2 ^ 2 ≤ treeLeaves T ∧ 8 ≤ treeLeaves T) :=
  BSWSizeWidthAndTrees.petersen_cubic_expander_width_ge_5_and_tree_lower_bound

private theorem sigCheck12 :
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
      8 ≤ treeWidth T ∧ 2 ^ 3 ≤ treeLeaves T ∧ 16 ≤ treeLeaves T) :=
  BSWSizeWidthAndTrees.k6_odd_tseitin_cut_expansion_8_and_tree_size_ge_8

private theorem sigCheck13 :
    k3DisjointGraph.numVerts = 6 ∧
    totalChargeParity k3DisjointGraph oddZeroCharge = true ∧
    boundarySize k3DisjointGraph k3FirstComponent = 0 ∧
    checkBdryInInterval k3DisjointGraph 2 4 1 (allBitLists 6) = false ∧
    muTseitin k3DisjointGraph oddZeroCharge emptyClause = 3 ∧
    validTree (tseitinCNF k3DisjointGraph oddZeroCharge) k3DisjointTreeRefutation = true ∧
    k3DisjointTreeRefutation.conclusion = emptyClause ∧
    treeWidth k3DisjointTreeRefutation = 2 ∧
    treeLeaves k3DisjointTreeRefutation = 6 :=
  BSWSizeWidthAndTrees.falsifier_disconnected_k3_disjoint_collapses_expansion_and_tree_bound

private theorem sigCheck14 :
    totalChargeParity k6Graph k6EvenCharge = false ∧
    evalCNF (tseitinCNF k6Graph k6EvenCharge) k6EvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF k6Graph k6EvenCharge) T emptyClause = false) ∧
    totalChargeParity petersenGraph petersenEvenCharge = false ∧
    evalCNF (tseitinCNF petersenGraph petersenEvenCharge) petersenEvenWitnessAssign = true ∧
    (∀ T : ResTree,
      treeDerives (tseitinCNF petersenGraph petersenEvenCharge) T emptyClause = false) :=
  BSWSizeWidthAndTrees.falsifier_even_charge_k6_and_petersen_satisfiable_no_refutation

end SignatureTypeChecks

meta def exprContainsNatSub : Expr → Bool
  | .const nm _ =>
    nm == Name.mkStr2 "Nat" "sub" || nm == Name.mkStr2 "Nat" "instSub"
  | .app f a => exprContainsNatSub f || exprContainsNatSub a
  | .lam _ t b _ => exprContainsNatSub t || exprContainsNatSub b
  | .forallE _ t b _ => exprContainsNatSub t || exprContainsNatSub b
  | .letE _ t v b _ => exprContainsNatSub t || exprContainsNatSub v || exprContainsNatSub b
  | .mdata _ e => exprContainsNatSub e
  | .proj _ _ e => exprContainsNatSub e
  | _ => false

meta def isTrackNamespace : Name → Bool
  | .str .anonymous s => s == "BSWSizeWidthAndTrees"
  | .str p _ => isTrackNamespace p
  | .num p _ => isTrackNamespace p
  | .anonymous => false

meta def collapseWsChars : List Char → Bool → List Char
  | [], _ => []
  | c :: cs, prevWs =>
    let isWs := c == ' ' || c == '\n' || c == '\t' || c == '\r'
    if isWs then
      if prevWs then collapseWsChars cs true else ' ' :: collapseWsChars cs true
    else
      c :: collapseWsChars cs false

meta def normalizeHeader (s : String) : String :=
  String.ofList (collapseWsChars s.toList true)

meta def extractPublicTheorems (src : String) : List String :=
  let chunks := src.splitOn "\ntheorem "
  match chunks with
  | [] => []
  | _ :: thmChunks =>
    thmChunks.map fun chunk =>
      let header := (chunk.splitOn ":=").headD ""
      normalizeHeader header

#eval show MetaM Unit from do
  let env := (← getEnv).setExporting false
  let mut observedAxioms : List Name := []
  for thm in expectedTheorems do
    let some ci := env.find? thm
      | throwError s!"Missing theorem in Solution: {thm}"
    let axs ← collectAxioms thm
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError s!"Forbidden axiom {ax} in {thm}"
      if !observedAxioms.contains ax then
        observedAxioms := observedAxioms ++ [ax]
    match ci with
    | ConstantInfo.thmInfo _ => pure ()
    | _ => throwError s!"Declaration {thm} is not a theorem!"

  -- Kernel-level check: 0 occurrences of `Nat.sub` / `Nat.instSub` across ALL Solution module constants
  -- (including `_private` helper lemmas and opaque theorem proof bodies via `allowOpaque := true`)
  let solModIdx? := env.getModuleIdx? `Solution
  let mut checkedConsts : Nat := 0
  for (nm, ci) in env.constants.toList do
    let inSolMod := match solModIdx?, env.getModuleIdxFor? nm with
      | some sIdx, some cIdx => sIdx == cIdx
      | _, _ => isTrackNamespace nm
    if inSolMod || isTrackNamespace nm then
      checkedConsts := checkedConsts + 1
      if exprContainsNatSub ci.type then
        throwError s!"Forbidden Nat subtraction found in kernel type of {nm}!"
      if let some val := ci.value? (allowOpaque := true) then
        if exprContainsNatSub val then
          throwError s!"Forbidden Nat subtraction found in kernel value/proof of {nm}!"

  -- Source-level `Challenge.lean` <-> `Solution.lean` public theorem signature & zero-`Nat.sub` check
  let auditPath := System.FilePath.mk (← getFileName)
  let baseDir := auditPath.parent.getD (System.FilePath.mk ".")
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  if (chalSrc.splitOn "Nat.sub").length > 1 then
    throwError "Forbidden `Nat.sub` token found in Challenge.lean source!"
  if (solSrc.splitOn "Nat.sub").length > 1 then
    throwError "Forbidden `Nat.sub` token found in Solution.lean source!"
  if (solSrc.splitOn "sorry").length > 1 then
    throwError "Forbidden `sorry` token found in Solution.lean source!"
  if (solSrc.splitOn "native_decide").length > 1 then
    throwError "Forbidden `native_decide` token found in Solution.lean source!"
  if (solSrc.splitOn "Classical").length > 1 then
    throwError "Forbidden `Classical` token found in Solution.lean source!"
  let chalThms := extractPublicTheorems chalSrc
  let solThms := extractPublicTheorems solSrc
  if chalThms.length != expectedTheorems.length then
    throwError s!"Challenge.lean theorem count mismatch: got {chalThms.length}, expected {expectedTheorems.length}"
  if chalThms != solThms then
    throwError s!"Challenge.lean <-> Solution.lean public theorem signature mismatch!\nChallenge: {chalThms}\nSolution: {solThms}"

  IO.println s!"[AUDIT PASS] All {expectedTheorems.length} BSWSizeWidthAndTrees theorems verified over choice-free pure Init Lean 4.36.0 foundations (axioms={observedAxioms}, 0 sorry, 0 Classical.choice, 0 native_decide, 0 Nat.sub across {checkedConsts} kernel constants, 14/14 Challenge<->Solution parity)."
