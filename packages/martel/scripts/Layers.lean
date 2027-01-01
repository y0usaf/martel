def layers : String := "
basics | MartelDigest Martel.Prim Martel.Compat Martel.Bits Martel.LirAst Martel.Ir
input | Martel.LirParse Martel.Fold Martel.Layout Martel.Analyze
registers | Martel.Limits Martel.RegAlloc Martel.Allocate Martel.RegCheck Martel.Opt
machine | Martel.Elf Martel.X86 Martel.Emit
runtime | Martel.Builder Martel.PathBuf Martel.RtAlloc Martel.RtBignum Martel.RtExt Martel.RtFast Martel.RtIo Martel.RtIoCore Martel.RtIoProc Martel.RtNum Martel.RtStr Martel.Runtime Martel.Externs
lowering | Martel.Lower
meaning | Martel.Semantics.*
building | MartelPins Martel.BuildCache Martel.BuildGraph Martel.BuildCheck Martel.Frozen Martel.Build
program | Martel Martel.Main Martel.X86SelfTest MartelCoreCheck MartelSemantics MartelKernel MartelExport MartelExport.* MartelPinTool
"
