import ShortGCD

/-!
Check the axioms of every constant from this library, including private declarations
and generated helpers. Emit source locations for the human-readable index. Importing
from a non-module file gives access to private declarations in the pinned Lean version.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`ShortGCD).isPrefixOf mod do continue
    IO.println (Json.mkObj [
      ("module", toJson mod.toString), ("kind", toJson "module"),
      ("count", toJson data.constants.size),
      ("imports", toJson (data.imports.map (fun i => i.module.toString)))]).compress
    for info in data.constants do
      let name := info.name
      let kind := match info with
        | .thmInfo .. => "theorem"
        | .axiomInfo .. => "axiom"
        | .opaqueInfo .. => "opaque"
        | .defnInfo .. => "def"
        | .inductInfo .. => "inductive"
        | _ => "aux"
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "{name} depends on unapproved axiom {ax}"
      if kind == "axiom" then throwError "Project axiom {name}"
      if kind == "aux" then continue
      let clean := privateToUserName name
      if clean.isInternalOrNum then continue
      let pos := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      if pos.isNone then continue
      IO.println (Json.mkObj [
        ("module",toJson mod.toString), ("kind", toJson kind), ("name", toJson clean.toString),
        ("private",toJson (clean != name)), ("line",toJson pos),
        ("axioms",toJson (axioms.map Name.toString))]).compress
