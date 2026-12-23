import Lake
open Lake DSL

require martel from "packages" / "martel"
require leash from "packages" / "leash"
require cleanker from "packages" / "cleanker"
require «lean-grep» from "packages" / "lean-grep"
require tsp from "packages" / "tsp"
require leanos from "packages" / "leanos"

package «martel-workspace» where
  testDriver := "leanos/«leanos-check»"
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedVariables.funArgs, true⟩,
    ⟨`linter.unusedVariables.patternVars, true⟩,
    ⟨`linter.unusedVariables.analyzeTactics, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedRCasesPattern, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.unnecessaryRwa, true⟩,
    ⟨`linter.tactic.unusedName, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`linter.deprecated.arg, true⟩,
    ⟨`linter.deprecated.module, true⟩,
    ⟨`linter.deprecated.options, true⟩,
    ⟨`linter.deprecated.syntax, true⟩,
    ⟨`linter.deprecatedCoercions, true⟩,
    ⟨`linter.constructorNameAsVariable, true⟩,
    ⟨`linter.suspiciousUnexpanderPatterns, true⟩,
    ⟨`linter.ambiguousOpen, true⟩,
    ⟨`linter.checkUnivs, true⟩,
    ⟨`linter.defProp, true⟩,
    ⟨`linter.redundantVisibility, true⟩,
    ⟨`linter.omit, true⟩,
    ⟨`linter.loopingSimpArgs, true⟩,
    ⟨`linter.extra.unnecessarySeqFocus, true⟩,
    ⟨`linter.extra.unreachableTactic, true⟩,
    ⟨`linter.extra.unusedDecidableInType, true⟩,
    ⟨`linter.extra.dupNamespace, true⟩
  ]

@[default_target]
lean_lib OutputCheck

lean_exe «output-check» where
  root := `OutputCheck.Main

@[default_target]
lean_lib Workspace where
  roots := #[`Workspace, `WorkspaceCleanker]
