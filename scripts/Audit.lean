/-
Library audit, run by `scripts/check_build.sh`.

Collects every theorem declared in a module of the `LatticeFracture` library, walks the
constants its statement and proof use (transitively, through Mathlib and core), and lists
the axioms reached. The check passes only if these are among `propext`, `Classical.choice`
and `Quot.sound`. A proof that uses `sorry` reaches the axiom `sorryAx`; a proof that uses
`native_decide` reaches `Lean.ofReduceBool`; both make the check fail.
-/
import LatticeFracture

open Lean Elab Command

elab "#audit_lattice_fracture" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  -- the theorems of the library
  let mut roots : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if let some mod ← findModuleOf? name then
        if (`LatticeFracture).isPrefixOf mod && !name.isInternalDetail then
          roots := roots.push name
  -- one shared walk over all constants they use (same cases as Lean's `#print axioms`)
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots
  let mut axs : Array Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let push (st : Array Name) (e : Expr) : Array Name := e.getUsedConstants.foldl (·.push ·) st
    match env.find? c with
    | some (.axiomInfo v)  => axs := axs.push c; stack := push stack v.type
    | some (.defnInfo v)   => stack := push (push stack v.type) v.value
    | some (.thmInfo v)    => stack := push (push stack v.type) v.value
    | some (.opaqueInfo v) => stack := push (push stack v.type) v.value
    | some (.quotInfo _)   => pure ()
    | some (.ctorInfo v)   => stack := push stack v.type
    | some (.recInfo v)    => stack := push stack v.type
    | some (.inductInfo v) => stack := (push stack v.type) ++ v.ctors.toArray
    | none                 => logError m!"audit: constant {c} not found"
  axs := axs.qsort Name.lt
  let bad := axs.filter (fun a => !allowed.contains a)
  logInfo m!"audit: {roots.size} theorems in LatticeFracture, {seen.size} constants visited, axioms used: {axs.toList}"
  if bad.isEmpty then
    logInfo m!"audit: OK (only propext, Classical.choice, Quot.sound)"
  else
    logError m!"audit: FAILED, non-standard axioms used: {bad.toList}. Use `#print axioms <theorem>` to find the theorems that use them."

#audit_lattice_fracture

-- The headline theorems, one by one (output for the reader; the check above is the test).
#print axioms LatticeFracture.supersonic_crack_exists_speed_range
#print axioms LatticeFracture.supersonic_crack_exists_interval
#print axioms LatticeFracture.supersonic_crack_exists_r065
#print axioms LatticeFracture.supersonic_crack_exists
