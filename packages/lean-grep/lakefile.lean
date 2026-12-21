import Lake
open Lake DSL

package «lean-grep» where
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
lean_lib LeanGrep

@[default_target]
lean_exe «lean-grep-ref» where
  root := `LeanGrep.RefMain

@[default_target]
lean_exe «lean-grep-emit» where
  root := `LeanGrep.EmitMain

@[default_target]
lean_exe «lean-grep-pure» where
  root := `LeanGrep.PureMain
