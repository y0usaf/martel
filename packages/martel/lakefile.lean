import Lake
open Lake DSL

package martel where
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
lean_lib MartelDigest

@[default_target]
lean_exe «martel-pin» where
  root := `MartelPinTool

@[default_target]
lean_lib MartelPins where
  needs := #[`@/«martel-ir-export», `@/«martel-pin»]

@[default_target]
lean_lib Martel

@[default_target]
lean_lib MartelKernel

@[default_target]
lean_lib MartelExport

@[default_target]
lean_exe martel where
  root := `Martel.Main

@[default_target]
lean_exe «martel-ir-export» where
  root := `MartelExport.IrExport
  supportInterpreter := true

@[default_target]
lean_exe «martel-core-check» where
  root := `MartelCoreCheck

@[default_target]
lean_exe «martel-x86-selftest» where
  root := `Martel.X86SelfTest

@[default_target]
lean_exe «martel-semantics» where
  root := `MartelSemantics

@[default_target, test_driver]
lean_exe «martel-trust-test» where
  root := `MartelTrustTest
