def layers : String := "
basics | LeanOS.Json LeanOS.LeanLex LeanOS.Sha256 LeanOS.Types LeanOS.VmScripts LeanOS.X86.ISA
rules | LeanOS.Laws LeanOS.Switch LeanOS.X86.Encode LeanOS.X86.Elf64
hosts | LeanOS.Hosts.*
output | LeanOS.InitCodegen LeanOS.StatCodegen LeanOS.SwitchCodegen LeanOS.X86.Leash LeanOS.X86.Verify
system | LeanOS.Proc LeanOS.MkImage
program | LeanOS.BuildMain LeanOS.CheckMain LeanOS.EmitUserland LeanOS.PlanMain LeanOS.X86.Main LeanOS
"
