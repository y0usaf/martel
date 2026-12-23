def reasons : String := "
unproven Leash.ShellParse.joinName | reads a name across removed quotes as bash does; only a comparison with bash can say that
unproven Leash.ShellParse.reopen | puts back the quote joinName stopped inside; only a comparison with bash can say the result is right
unproven Leash.ShellParse.keepDollarQuote | protects and reorders decoded text before it is read again; only a comparison with bash can say that
unproven Leash.ShellParse.spliceAnsiC | writes decoded text back to be read again; only a comparison with bash can say that
branchy Leash.Eval.expandWordFieldsFuel | field splitting walks the parts and operators of a word in one pass
"
