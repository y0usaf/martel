def reasons : String := "
unproven Cleanker.Meaning.before | rulebook: the byte just before a position, or 0 at the start of the file
unproven Cleanker.Meaning.beforeCr | rulebook: a line that ends in carriage return and newline ends before the carriage return
unproven Cleanker.Meaning.code | rulebook: how a piece of code is written down
unproven Cleanker.Meaning.com | rulebook: how a comment is written down
unproven Cleanker.Meaning.cppDelim | rulebook: the characters C++ allows in a raw string marker
unproven Cleanker.Meaning.hereStart | rulebook: a PowerShell here-string starts after an optional carriage return
unproven Cleanker.Meaning.isBlank | rulebook: space, tab and carriage return, the characters allowed before a line-start marker
unproven Cleanker.Meaning.isTagByte | rulebook: the characters allowed in a dollar-quote tag
unproven Cleanker.Meaning.lit | rulebook: how a string or other protected text is written down
unproven Cleanker.Meaning.notMarkerEnd | rulebook: the characters that end a heredoc marker
unproven Cleanker.Meaning.regexWords | rulebook: the JavaScript words after which a slash starts a pattern
unproven Cleanker.Meaning.see | rulebook: how one byte changes what counts as the word before a slash
unproven Cleanker.Meaning.tripled | rulebook: whether a closing quote is one character three times
unproven Cleanker.Meaning.word | rulebook: the word before a slash, read from the file
unproven Cleanker.Meaning.wordBreak | rulebook: the characters after which a hash starts a shell comment
unproven Cleanker.Save.Why.text | the words the promise is written in: one sentence for each way a save can fail
unproven Cleanker.Save.failLine | the words the promise is written in: the line naming a file that could not be saved and why
unproven Cleanker.Save.leftLine | the words the promise is written in: the line naming a temporary file left behind
unproven Cleanker.Save.linesFor | the words the promise is written in: the lines for one save, none when it was saved
unproven Cleanker.Save.Job.edit | the words the promise is written in: the edit a job stands for, without its temporary name
unproven Cleanker.Save.privateMode | the words the promise is written in: the mode a new temporary file is created with, 0600
unproven Cleanker.Save.shown | the words the promise is written in: escape control characters so a name fills one terminal line
"