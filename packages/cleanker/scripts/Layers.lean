def layers : String := "
basics | Cleanker.Arr Cleanker.Directives Cleanker.Glob Cleanker.Regex Cleanker.TestPats
rulebook | Cleanker.Core Cleanker.Meaning Cleanker.Policy Cleanker.Unique
reading | Cleanker.Read Cleanker.Token Cleanker.Loop
tidying | Cleanker.Layout Cleanker.Tidy Cleanker.Rewrite
system | Cleanker.Sys
saving | Cleanker.Save Cleanker.Saver Cleanker.Batch Cleanker.Kernel Cleanker.Sweep
finding | Cleanker.Python Cleanker.Scan
deciding | Cleanker.Clean Cleanker.Repo Cleanker.Tests
laws | Cleanker.Laws Cleanker.Proofs
program | Cleanker.Main Cleanker
"
