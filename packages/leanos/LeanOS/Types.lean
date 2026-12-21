namespace LeanOS

inductive SourceAdapter where
  | url (uri sha256 : String)
  | git (repo rev sha256 : String)
  | steamDepot (app depot manifest : Nat) (sha256 : String) (gcKeep : Nat)
  | magnet (infoHash sha256 : String)
  deriving Repr, DecidableEq, BEq

structure Package where
  name : String
  version : String
  source : SourceAdapter
  gcKeep : Nat
  deriving Repr, DecidableEq, BEq

structure Mount where
  target : String
  fsType : String
  readOnly : Bool
  deriving Repr, DecidableEq, BEq

structure SealedCell where
  name : String
  root : String
  allowNet : Bool
  allowPaths : List String
  deriving Repr, DecidableEq, BEq

structure Service where
  name : String
  exec : String
  args : List String
  deps : List String
  ports : List Nat
  cell : Option String
  readyFile : String
  deriving Repr, DecidableEq, BEq

structure MutableDir where
  path : String
  root : String
  mode : Nat
  deriving Repr, DecidableEq, BEq

structure MutableFile where
  path : String
  root : String
  mode : Nat
  deriving Repr, DecidableEq, BEq

structure EtcFile where
  path : String
  content : String
  deriving Repr, DecidableEq, BEq

structure GcPolicy where
  keepGens : Nat
  keepTagged : Bool
  deriving Repr, DecidableEq, BEq

structure HostConfig where
  hostname : String
  generation : Nat
  packages : List Package
  mounts : List Mount
  cells : List SealedCell
  services : List Service
  mutableDirs : List MutableDir
  mutableFiles : List MutableFile
  etcFiles : List EtcFile
  gc : GcPolicy
  kernelModules : List String := []
  kernelParams : List String := []
  persistPaths : List String := []
  deriving Repr, DecidableEq, BEq

end LeanOS
