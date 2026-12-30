import Lean

set_option autoImplicit false

/-!
# Declaration metadata: the `@[bretto]` attribute

Every declaration formalising a numbered item of Bretto's book carries

```
@[bretto "B4.8-thm" (page := 67) (status := stated) (fidelity := corrected)
  (note := "false for plain balanced; see ERRATA E1")]
```

The tag is a stable readable ID (`B«section».«item»-«kind»`, e.g. `B2.2-prop`,
`B4.12-thm-ad`) connecting the Lean declaration to `docs/GAPS.md`,
`docs/ERRATA.md`, the blueprint (`blueprint/src/*.tex`, via `\lean{}`), and
the generated inventory in `docs/TAGS.md` (regenerate with
`lake exe bretto-report`).

* `status`: `defined | proved | stated | deferred | outOfScope`
  (`stated` = statement formalised, proof deferred as a placeholder in a
  `Statements.lean` layer; `proved` = proved in a non-Statements file).
* `fidelity`: `faithful | strengthenedHyp | corrected | convention`
  (`corrected` = the book's claim as printed is false, see ERRATA;
  `strengthenedHyp` = we added a hypothesis the book leaves as a standing
  assumption; `convention` = a reading choice recorded in GAPS).
* `page`: printed book page (optional).
* `note`: free-form pointer (optional).

Internal helper lemmas that do not correspond to a book item are untagged.
This is the "metadata in Lean" layer of `improvement_plan.md` §3.2: status
tables are generated from these tags, not maintained by hand.
-/

namespace Bretto.Meta

/-- Formalisation status of a tagged declaration. -/
inductive TagStatus
  | defined
  | proved
  | stated
  | deferred
  | outOfScope
deriving Repr, DecidableEq, Inhabited

/-- How the formalised statement relates to the book's text. -/
inductive TagFidelity
  | faithful
  | strengthenedHyp
  | corrected
  | convention
deriving Repr, DecidableEq, Inhabited

/-- The metadata recorded by `@[bretto …]`. -/
structure TagInfo where
  tag : String
  page : Option Nat
  status : TagStatus
  fidelity : TagFidelity
  note : String
deriving Repr, Inhabited

/-- The `@[bretto]` parametric attribute: stores one `TagInfo` per tagged
declaration in a persistent environment extension. -/
initialize brettoTagAttr : Lean.ParametricAttribute TagInfo ←
  Lean.registerParametricAttribute {
    name := `bretto
    descr := "Record Bretto book-item metadata (tag, page, status, fidelity, note)."
    applicationTime := .afterCompilation
    getParam := fun _decl stx => do
      let identName : Lean.Syntax → String := fun s =>
        match s with
        | Lean.Syntax.ident _ _ id _ => id.toString
        | _ => ""
      let stringVal : Lean.Syntax → String := fun s =>
        (Lean.Syntax.isStrLit? s).getD ""
      let tag := stringVal stx[1]
      let mut page : Option Nat := none
      let mut status : TagStatus := .defined
      let mut fidelity : TagFidelity := .faithful
      let mut note : String := ""
      for arg in stx[2].getArgs do
        let key := identName arg[1]
        let val := arg[3]
        match key with
        | "page" =>
          match Lean.Syntax.isNatLit? val with
          | some n => page := some n
          | none => Lean.throwErrorAt val "bretto: page must be a natural number literal"
        | "status" =>
          match identName val with
          | "defined" => status := .defined
          | "proved" => status := .proved
          | "stated" => status := .stated
          | "deferred" => status := .deferred
          | "outOfScope" => status := .outOfScope
          | _ => Lean.throwErrorAt val "bretto: unknown status"
        | "fidelity" =>
          match identName val with
          | "faithful" => fidelity := .faithful
          | "strengthenedHyp" => fidelity := .strengthenedHyp
          | "corrected" => fidelity := .corrected
          | "convention" => fidelity := .convention
          | _ => Lean.throwErrorAt val "bretto: unknown fidelity"
        | "note" =>
          note := stringVal val
        | _ =>
          Lean.throwErrorAt arg[1] "bretto: unknown argument"
      return { tag, page, status, fidelity, note }
  }

/-- All `(declaration, metadata)` pairs recorded in the environment:
entries from every imported module plus the current module's local entries. -/
def getTagEntries (env : Lean.Environment) : List (Lean.Name × TagInfo) :=
  let here := (brettoTagAttr.ext.getState env).2.foldl
    (fun acc n v => (n, v) :: acc) []
  let imported := (List.range env.header.modules.size).flatMap fun idx =>
    (brettoTagAttr.ext.getModuleEntries env idx).toList
  imported ++ here

/-- The metadata recorded for a declaration, if tagged. -/
def getTagInfo? (env : Lean.Environment) (decl : Lean.Name) : Option TagInfo :=
  brettoTagAttr.getParam? env decl

def TagStatus.toString : TagStatus → String
  | .defined => "defined"
  | .proved => "proved"
  | .stated => "stated"
  | .deferred => "deferred"
  | .outOfScope => "outOfScope"

def TagFidelity.toString : TagFidelity → String
  | .faithful => "faithful"
  | .strengthenedHyp => "strengthenedHyp"
  | .corrected => "corrected"
  | .convention => "convention"

declare_syntax_cat brettoArg

syntax (name := brettoNamedArg) "(" ident ":=" term ")" : brettoArg

syntax (name := bretto) "bretto" str (ppSpace brettoArg)* : attr

end Bretto.Meta
