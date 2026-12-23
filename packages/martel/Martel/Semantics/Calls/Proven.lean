import Martel.Semantics.Calls.Blocks
import Martel.Semantics.Calls.Preserved

namespace Martel.Semantics

theorem calls_preserve_behaviour : CallsPreserveBehaviour := ⟨emitted_by_martel, calls_preserved⟩

end Martel.Semantics
