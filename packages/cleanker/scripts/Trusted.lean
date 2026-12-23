def trusted : String := "
Posix.syscall6 | syscall | 130900659 | martel puts the number and six arguments in the right registers, and hands back what the kernel returned.
Posix.mmap | mmap | 407521204 | a private anonymous mapping gives 64 KB of zeroed memory that nothing else uses.
Cleanker.Kernel.openKit | mmap 318 293 72 file | 750837699 | getrandom gives 16 unpredictable bytes; pipe2 gives a private pipe; fcntl makes it hold 64 KB.
Cleanker.Kernel.openDesk | 302 | 666470690 | prlimit64 reports this process's open file limit in its first 8 bytes.
Cleanker.Kernel.bytesAt | 319 1 3 | 606904238 | memfd_create gives a private file, and reading it back returns the bytes written.
Cleanker.Kernel.put | 0 file | 625151993 | bytes written to our pipe come out once, in order, into our page.
Cleanker.Kernel.get | 1 | 166821820 | the same, in the other direction.
Cleanker.Kernel.openFolder | 257 5 3 | 854618490 | openat with O_DIRECTORY holds that folder until closed; fstat gives its device and inode number.
Cleanker.Kernel.look | 257 3 | 524905310 | openat with O_NOFOLLOW never opens a symlink.
Cleanker.Kernel.lookAt | 5 196 | 932754619 | fstat and flistxattr describe the open file; the fields sit at the x86-64 offsets used.
Cleanker.Kernel.peek | 262 | 463897666 | newfstatat with AT_SYMLINK_NOFOLLOW describes the name itself, not what a link points to.
Cleanker.Kernel.extrasAt | 465 195 | 341635651 | listxattrat, or llistxattr on older kernels, returns 0 only if there are no extended attributes; error 95 means there are none.
Cleanker.Kernel.readRest | 0 | 790230576 | read returns the next bytes in order, and 0 only at the end of the file.
Cleanker.Kernel.create | 257 | 276942286 | openat with O_CREAT, O_EXCL and mode 0600 makes a new, empty, private file or fails.
Cleanker.Kernel.writeFrom | 1 | 110036776 | write returns how many bytes it took from the front of what it was given.
Cleanker.Kernel.flush | 74 306 | 410272587 | fsync and syncfs report a write error to the file or folder they are given.
Cleanker.Kernel.rename | 264 | 190671483 | renameat is all or nothing.
Cleanker.Kernel.perform | 3 91 93 263 | 801618844 | fchown, fchmod, close and unlinkat do what Save.act says, to the file or folder named by the call.
Cleanker.Kernel.openPath | 257 | 901353183 | openat opens the path it is given, with the flags it is given.
Cleanker.Kernel.lockRun | 73 | 188843382 | flock locks the run's list file for this open file, or the call returns false on any failure, not only when another process holds the lock.
Cleanker.Kernel.listAt | file | 164435143 | readdir lists every name in the folder that was opened, and nothing else.
Cleanker.Kernel.whoAmI | 107 | 857045265 | geteuid reports the effective user id of this process.
"
