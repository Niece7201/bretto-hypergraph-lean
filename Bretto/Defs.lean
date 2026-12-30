import Bretto.Core
import Bretto.Chapter1.Algebra
import Bretto.Chapter2.Graphs
import Bretto.Chapter2.Helly
import Bretto.Chapter2.Transversal
import Bretto.Chapter2.LinearSpaces

/-!
# Compatibility shim

The definitions formerly in this file now live in `Bretto/Core.lean`
(§§1.1–1.2), `Bretto/Chapter1/Algebra.lean` (§1.3), and
`Bretto/Chapter2/{Graphs,Helly,Transversal,LinearSpaces}.lean` (§§2.1–2.7),
with declaration names unchanged. This shim re-exports them so existing
`import Bretto.Defs` lines keep working.
-/
