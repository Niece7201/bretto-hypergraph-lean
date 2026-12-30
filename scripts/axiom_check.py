#!/usr/bin/env python3
"""Fail if any Bretto declaration uses a forbidden axiom.

Enumerates every constant in the Lean environment whose defining module is
`Bretto` or `Bretto.*` (no module is skipped, including `Statements`), runs
`Lean.collectAxioms` on each, and requires every collected axiom to lie in
`{propext, Classical.choice, Quot.sound}`. This catches `sorryAx`, custom
axioms, `native_decide` (`Lean.ofReduceBool`), compiler-trust axioms, and
any axiom hidden behind a definition, `private`/`protected` name, or an
instance.
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
GEN = ROOT / "scripts" / ".axiom_check_gen.lean"

SCRATCH = """\
import Bretto
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let allNames := env.checked.get.constants.fold
    (fun names name _ => names.push name) #[]
  let mut checked : Array Name := #[]
  let mut bad : Array (Name × Array Name) := #[]
  let mut declarations : Array Name := #[]
  for name in allNames do
    match env.getModuleIdxFor? name with
    | some modIdx =>
      match env.header.modules[modIdx.toNat]? with
      | some modData =>
        let modName : Name := modData.module
        if modName == `Bretto || modName.components.head? == some `Bretto then
          checked := checked.push name
          if (env.find? name).isSome then
            match env.find? name with
            | some ci =>
              match ci with
              | .axiomInfo _ => declarations := declarations.push name
              | _ => pure ()
            | none => pure ()
          let axs ← collectAxioms name
          let badAxs := axs.filter fun ax => !allowed.contains ax
          if !badAxs.isEmpty then
            bad := bad.push (name, badAxs)
      | none => continue
    | none => continue
  if checked.isEmpty then
    throwError "axiom-check: no Bretto declarations found"
  if !declarations.isEmpty then
    throwError s!"axiom-check: custom axiom declarations in Bretto: {declarations}"
  if !bad.isEmpty then
    throwError s!"axiom-check: forbidden axiom dependence in {bad}"
  logInfo s!"axiom-check: {checked.size} declarations checked; axioms all in allowed set"
"""


def main() -> int:
    GEN.write_text(SCRATCH)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(GEN)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
    finally:
        GEN.unlink(missing_ok=True)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        print(out[-6000:], file=sys.stderr)
        print("axiom-check: lean failed", file=sys.stderr)
        return 1
    lines = [ln.strip() for ln in out.splitlines() if "axiom-check:" in ln]
    if not lines:
        print(out[-6000:], file=sys.stderr)
        print("axiom-check: no result line from lean", file=sys.stderr)
        return 1
    for ln in lines:
        print(ln)
    return 0


if __name__ == "__main__":
    sys.exit(main())
