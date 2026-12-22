import Lake
open Lake DSL

package «formalized-mathematics» where
  version := v!"0.1.0"

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.32.1"

private def readAuthorRoots (dir : System.FilePath) : IO (Array Lean.Name) := do
  let mut roots := #[]
  for entry in ← dir.readDir do
    if entry.path.extension == some "lean" && entry.fileName != "lakefile.lean" then
      if let some stem := entry.path.fileStem then
        roots := roots.push (Lean.Name.mkSimple stem)
  return roots.qsort Lean.Name.quickLt

-- Lake caches elaborated configuration. A run_io scan would freeze the author
-- list until reconfiguration. Read the directory when Lake evaluates the
-- library configuration instead, keeping IO local to this build file.
private unsafe def loadAuthorRoots (dir : System.FilePath) : Array Lean.Name :=
  match unsafeIO (readAuthorRoots dir) with
  | .ok names => names
  | .error e => panic! s!"Could not discover author modules: {e}"

@[implemented_by loadAuthorRoots]
private opaque authorRoots (dir : System.FilePath) : Array Lean.Name

@[default_target]
lean_lib Books where
  roots := authorRoots __dir__
