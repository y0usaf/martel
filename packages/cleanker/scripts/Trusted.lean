def trusted : String := "
Posix.syscall6 | syscall | 0 | martel puts the number and six arguments in the right registers, and hands back what the kernel returned.
Posix.mmap | mmap | 0 | a private anonymous mapping gives 64 KB of zeroed memory that nothing else uses.
Cleanker.Kernel.openKit | mmap 318 293 72 file | 0 | getrandom gives 16 unpredictable bytes; pipe2 gives a private pipe; fcntl makes it hold 64 KB.
Cleanker.Kernel.openDesk | 302 | 0 | prlimit64 reports this process's open file limit in its first 8 bytes.
Cleanker.Kernel.bytesAt | 319 1 3 | 0 | memfd_create gives a private file, and reading it back returns the bytes written.
Cleanker.Kernel.put | 0 file | 0 | bytes written to our pipe come out once, in order, into our page.
Cleanker.Kernel.get | 1 | 0 | the same, in the other direction.
Cleanker.Kernel.openFolder | 257 5 3 | 0 | openat with O_DIRECTORY holds that folder until closed; fstat gives its device and inode number.
Cleanker.Kernel.look | 257 3 | 0 | openat with O_NOFOLLOW never opens a symlink.
Cleanker.Kernel.lookAt | 5 196 | 0 | fstat and flistxattr describe the open file; the fields sit at the x86-64 offsets used.
Cleanker.Kernel.peek | 262 | 0 | newfstatat with AT_SYMLINK_NOFOLLOW describes the name itself, not what a link points to.
Cleanker.Kernel.extrasAt | 465 195 | 0 | listxattrat, or llistxattr on older kernels, returns 0 only if there are no extended attributes; error 95 means there are none.
Cleanker.Kernel.readRest | 0 | 0 | read returns the next bytes in order, and 0 only at the end of the file.
Cleanker.Kernel.create | 257 | 0 | openat with O_CREAT, O_EXCL and mode 0600 makes a new, empty, private file or fails.
Cleanker.Kernel.writeFrom | 1 | 0 | write returns how many bytes it took from the front of what it was given.
Cleanker.Kernel.flush | 74 306 | 0 | fsync and syncfs report a write error to the file or folder they are given.
Cleanker.Kernel.rename | 264 | 0 | renameat is all or nothing.
Cleanker.Kernel.openPath | 257 | 0 | openat opens the path it is given, with the flags it is given.
"
