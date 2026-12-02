import EppsteinDefs
import EppsteinBasic
import EppsteinCheckSmall
import EppsteinGraph
import EppsteinSuppress
import EppsteinDigon
import EppsteinArith
import EppsteinCut
import EppsteinSwap
import EppsteinTriangle
import EppsteinSquare5b
import EppsteinSquare5c
import EppsteinTwoCut
import EppsteinDigonPin
import EppsteinPMBound
import EppsteinEdgeRed
import EppsteinTheoremM
import EppsteinDegree
import EppsteinPotential
import EppsteinPM
import EppsteinMTools
import EppsteinThmBGen
import EppsteinSmallM
import EppsteinFrames
import EppsteinStep1
import EppsteinStep2
import EppsteinStep3
import EppsteinStep4
import EppsteinSquare
import EppsteinSquare2
import EppsteinSquare3
import EppsteinMFinal
import EppsteinClosureDefs
import EppsteinClosureLemmas
import EppsteinClosureGlue
import EppsteinTotalTools
import EppsteinClosureDecomp
import EppsteinClosureSound
import EppsteinTotal
import EppsteinTotalCycles
import EppsteinSmallMaxGraphs
import EppsteinCycleIso
import EppsteinFamilies
import EppsteinClosureB
import EppsteinTheoremB
import EppsteinTotalIso
import EppsteinMain
import EppsteinClosureD5
import EppsteinTheoremD5
import EppsteinNecklace
import EppsteinTotalFinal
import EppsteinTotalMain
import EppsteinMembersEStar
import EppsteinClosureBStar1
import EppsteinClosureBStar2
import EppsteinClosureBStar3
import EppsteinClosureBStar4
import EppsteinClosureBStar5
import EppsteinTheoremBStar
import EppsteinExpansion
import EppsteinExpFrames
import EppsteinExcessDefs
import EppsteinExpFactor
import EppsteinGirthCycles
import EppsteinPentAdj
import EppsteinGirth7
import EppsteinPartE
import EppsteinExcessSound
import EppsteinClosureN20
import EppsteinClosureE6a
import EppsteinClosureE6b
import EppsteinClosureE6c
import EppsteinExcessGlue
import EppsteinExcessReal
import EppsteinExcess
import EppsteinBase16
import EppsteinExact
import EppsteinExactMain
import EppsteinWalk
import EppsteinFinal

/-!
# Axiom audit of the Eppstein library (Milestone 10)

Run from the `math-research` root, after `lake build EppsteinHC`:

    lake env lean general/eppstein-cubic-hamilton-count/runs/lean_support/axiom_audit.lean

It imports every module of `EppsteinHC` and, for each main theorem, walks the dependency closure
the way `#print axioms` does (`Lean.CollectAxioms`: types and values of definitions, theorems and
opaques; types of constructors and recursors; inductives with their constructors). It prints:
* the axioms in the closure;
* every declaration in the closure whose own type or value mentions `Lean.ofReduceBool`
  (the `native_decide` proofs), grouped by module;
* every declaration of the library (modules `Eppstein*`) that mentions `Lean.ofReduceBool`
  but lies outside the closure of all main theorems;
* every declaration of the library that mentions `sorryAx`.
-/

open Lean Elab Command

namespace AxiomAudit

/-- The constants a declaration refers to, as walked by `Lean.CollectAxioms` (`#print axioms`),
which does not look inside the type of an axiom; with `axTypes := true` the types of axioms are
walked too. -/
def refsOf (ci : ConstantInfo) (axTypes : Bool := false) : Array Name :=
  match ci with
  | .axiomInfo v => if axTypes then v.type.getUsedConstants else #[]
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _ => #[]
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Does the declaration itself (not its dependencies) mention `c`? -/
def mentions (ci : ConstantInfo) (c : Name) : Bool :=
  (refsOf ci true).contains c

/-- The Boolean computations `a` of the subterms `Lean.ofReduceBool a b h` of an expression. -/
def reduceBoolArgs (e : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  if let some t := e.find? (fun t => t.isAppOfArity ``Lean.ofReduceBool 3) then
    -- `t = Lean.ofReduceBool a b h`; report the head constant of `a`
    if let some n := t.appFn!.appFn!.appArg!.getAppFn.constName? then out := out.push n
  return out

/-- The dependency closure of `root` (including `root`). -/
def depClosure (env : Environment) (root : Name) (axTypes : Bool := false) :
    Std.HashSet Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if let some ci := env.find? c then
      for d in refsOf ci axTypes do
        if !visited.contains d then stack := stack.push d
  return visited

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `current

def isLibModule (m : Name) : Bool :=
  m.toString.startsWith "Eppstein"

/-- Sort names by their string. -/
def sortNames (a : Array Name) : Array Name :=
  a.qsort fun x y => x.toString < y.toString

def report (env : Environment) (root : Name) : CommandElabM (Std.HashSet Name) := do
  let cl := depClosure env root
  let mut axs : Array Name := #[]
  let mut users : Array Name := #[]
  for c in cl.toArray do
    if let some ci := env.find? c then
      if ci matches .axiomInfo _ then axs := axs.push c
      if mentions ci ``Lean.ofReduceBool then users := users.push c
  -- the same walk, also through the types of axioms
  let clT := depClosure env root (axTypes := true)
  let axsT := clT.toArray.filter fun c => (env.find? c).any (· matches .axiomInfo _)
  -- Lean's own `#print axioms`
  let printed ← liftCoreM (collectAxioms root)
  IO.println s!"=== {root}"
  IO.println s!"  closure size: {cl.size} declarations"
  IO.println s!"  axioms (this walk = #print axioms): {sortNames axs}"
  IO.println s!"  axioms (Lean's collectAxioms):       {sortNames printed}"
  IO.println s!"  axioms (walking axiom types too):    {sortNames axsT}"
  IO.println s!"  declarations using Lean.ofReduceBool directly: {users.size}"
  let mods := sortNames (users.map (moduleOf env) |>.toList.eraseDups.toArray)
  for m in mods do
    let us := sortNames (users.filter fun u => moduleOf env u == m)
    IO.println s!"    {m} ({us.size}): {us}"
  return cl

/-- For each declaration using `Lean.ofReduceBool`: the compiled Boolean it evaluates. -/
def boolArgsOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo v) => reduceBoolArgs v.value
  | some (.defnInfo v) => reduceBoolArgs v.value
  | _ => #[]

end AxiomAudit

open AxiomAudit in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mains : Array Name := #[
    `Eppstein.eppsteinConjecture, `Eppstein.theoremM, `Eppstein.perfectMatchingBound,
    `Eppstein.totalCountBound, `Eppstein.smallMaxima, `Eppstein.totalCountCorollary,
    `Eppstein.theoremC, `Eppstein.exactMaximum, `Eppstein.hcCount_le_exact,
    `Eppstein.eppstein_main, `Eppstein.eppstein_all, `Eppstein.theoremE, `Eppstein.corollaryTotal,
    `Eppstein.eppsteinConjecture_walk, `Eppstein.totalCountCorollary_walk,
    `Eppstein.totalCountBound_walk, `Eppstein.smallMaxima_walk, `Eppstein.exactMaximum_walk,
    `Eppstein.theoremE_walk, `Eppstein.eppstein_main_walk,
    `Eppstein.eppsteinConjecture_mathlib, `Eppstein.hcCount_le_exact_mathlib,
    `Eppstein.perfectMatchingBound_mathlib,
    `Eppstein.isHamCycle_iff_walk, `Eppstein.hcCount_eq_walkHcCount,
    `Eppstein.hcThrough_eq_walkHcThrough, `Eppstein.pmCount_eq_card_isPerfectMatching,
    `Eppstein.isCubic_iff_regular,
    `Eppstein.theoremB, `Eppstein.thmD5, `Eppstein.thmBStar, `Eppstein.consequenceB',
    `Eppstein.excessBound, `Eppstein.base16]
  let mut union : Std.HashSet Name := {}
  for r in mains do
    if (env.find? r).isNone then
      IO.println s!"=== {r}: NOT FOUND"
      continue
    let cl ← report env r
    union := union.insertMany cl.toArray
  -- all library declarations using `Lean.ofReduceBool` or `sorryAx`
  let mut libUsers : Array Name := #[]
  let mut libSorry : Array Name := #[]
  let mut libCount := 0
  for (n, ci) in env.constants.toList do
    if isLibModule (moduleOf env n) then
      libCount := libCount + 1
      if mentions ci ``Lean.ofReduceBool then libUsers := libUsers.push n
      if mentions ci ``sorryAx then libSorry := libSorry.push n
  IO.println s!"=== library: {libCount} declarations in modules Eppstein*"
  IO.println s!"  using Lean.ofReduceBool directly: {libUsers.size}"
  let outside := sortNames (libUsers.filter fun u => !union.contains u)
  IO.println s!"  of these, outside the closure of every theorem above: {outside.size}"
  for u in outside do
    IO.println s!"    {moduleOf env u}: {u}"
  IO.println s!"  using sorryAx directly: {libSorry.size} {sortNames libSorry}"
  IO.println "  every library declaration using Lean.ofReduceBool, with the Boolean it evaluates:"
  for u in sortNames libUsers do
    IO.println s!"    {moduleOf env u}: {u}  [{boolArgsOf env u}]  in closure: {union.contains u}"
  -- axioms declared in library modules: safe ones (real axioms) and unsafe compiler artefacts
  let mut safeAx : Array Name := #[]
  let mut unsafeAx := 0
  let mut unsafeOther : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if ci matches .axiomInfo _ then
      if isLibModule (moduleOf env n) then
        if ci.isUnsafe then
          unsafeAx := unsafeAx + 1
          unless (n.toString.splitOn "_spec_").length > 1 do unsafeOther := unsafeOther.push n
        else safeAx := safeAx.push n
  IO.println s!"  safe axioms declared in library modules: {sortNames safeAx}"
  IO.println s!"  unsafe axiom-kind entries in library modules (compiler specializations): {unsafeAx}"
  IO.println s!"    of these, not named `..._spec_N`: {sortNames unsafeOther}"
  -- what `Lean.ofReduceBool` rests on
  if let some ci := env.find? ``Lean.reduceBool then
    IO.println s!"  Lean.reduceBool is an opaque: {ci matches .opaqueInfo _}; it mentions: {refsOf ci true}"
