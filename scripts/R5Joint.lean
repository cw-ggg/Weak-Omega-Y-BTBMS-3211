import Lean.CoreM
import Lean.Replay
namespace ZAudit
open Lean

def grow := `OmegaY.Canonical.growColumn.eq_def
def dropEq := `R5Z.Charge.dropHead.eq_2

def variant (n : Name) : Option (Name × Name × List Name) :=
  if n == grow then some (`OmegaY.Canonical.Fuel, `OmegaY.Canonical.Locality,
    [`OmegaY.Canonical.growColumn.match_1.splitter, `OmegaY.Canonical.cellAt.match_1.splitter])
  else if n == dropEq then some (`R5ZFirst, `R5ZChargeLabelWrite,
    [`R5Z.Charge.dropHead.match_1.eq_2])
  else none

def auxName (m suffix : Name) := Name.append (.num (`_private ++ m) 0) suffix

-- Compare the actual two records. The module index of a name need not own its selected value.
def checkPair (a b : Name) (x y : ConstantInfo) : IO Unit := do
  unless a != b && x.name == y.name && x.isTheorem && y.isTheorem &&
      x.levelParams == y.levelParams && x.all == y.all && Expr.equal x.type y.type &&
      !x.isUnsafe && !x.isPartial && !y.isUnsafe && !y.isPartial do
    throw <| IO.userError s!"inconsistent duplicate {x.name} in {a} and {b}"
  let v := x.value! true
  let w := y.value! true
  let some (p, q, names) := variant x.name | do
    unless Expr.equal v w do throw <| IO.userError s!"different proof {x.name} in {a} and {b}"
    return
  unless ((a == p && b == q) || (a == q && b == p)) && !Expr.equal v w do
    throw <| IO.userError s!"unexpected variant {x.name} in {a} and {b}"
  let mut renamed := v
  for suffix in names do
    let src := auxName a suffix
    let dst := auxName b suffix
    unless v.getUsedConstantsAsSet.contains src && !v.getUsedConstantsAsSet.contains dst &&
        w.getUsedConstantsAsSet.contains dst && !w.getUsedConstantsAsSet.contains src do
      throw <| IO.userError s!"missing or mixed private constants {src} and {dst}"
    renamed := renamed.replace fun e => match e with
      | .const n us => if n == src then some (.const dst us) else none
      | _ => none
  unless Expr.equal renamed w do
    throw <| IO.userError s!"wrong proof after private-name substitution {x.name} {a} -> {b}"

end ZAudit
open Lean

-- Rebuild Proof against its boundary alone. Read only the 4.33.1 Proof objects,
-- which use the ordinary single-file (non-module) layout.
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let family := NameSet.ofList (args.map String.toName)
  unless family.size == args.length && family.size > 0 do throw <| IO.userError "invalid module list"
  let mut boundary : Array Import := #[]
  let mut members : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut omitted := 0
  for m in family do
    let path ← findOLean m
    for l in [OLeanLevel.server, OLeanLevel.private] do
      if ← (l.adjustFileName path).pathExists then throw <| IO.userError s!"split Proof object {m}"
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"missing {m}"
    for i in data.imports do
      if !family.contains i.module && !boundary.contains i then boundary := boundary.push i
    for ci in data.constants do
      if ci.isAxiom || ci.isUnsafe || ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"forbidden {m} {ci.name}"
      if ci.isPartial then
        omitted := omitted + 1
        IO.println s!"outside kernel replay (unsafe or partial): {ci.name}"
      if let some (prev, other) := members[ci.name]? then
        ZAudit.checkPair prev m other ci
      else members := members.insert ci.name (m, ci)
  IO.println s!"{family.size} modules, {members.size} unique declarations, {omitted} unsafe or partial"
  (← IO.getStdout).flush
  let base ← importModules boundary {} (level := .private)
  for m in family do
    if (base.getModuleIdx? m).isSome then throw <| IO.userError s!"leaked Proof import {m}"
  let decls : Std.HashMap Name ConstantInfo := members.fold (fun acc n p => acc.insert n p.2) {}
  let checked ← base.replay decls
  for (n, ci) in decls do
    if ci.isPartial then continue
    let some result := checked.toKernelEnv.find? n | throw <| IO.userError s!"omitted {n}"
    unless result.levelParams == ci.levelParams && Expr.equal result.type ci.type do
      throw <| IO.userError s!"wrong type {n}"
  IO.println "joint kernel replay complete"
