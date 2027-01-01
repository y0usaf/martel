import Martel.Semantics.Sanity
import Martel.Semantics.Rejected
import Martel.Semantics.Preserve.Runs
import Martel.Semantics.Calls.Accepted
import Martel.Semantics.Calls.Helpers
import Martel.Semantics.Calls.Proven
import Martel.Semantics.Refused
import Martel.Semantics.Heap
import Martel.Semantics.Search

#print axioms Martel.Semantics.spill_across_call_runs
#print axioms Martel.Semantics.separate_accepted
#print axioms Martel.Semantics.allocation_preserves_behaviour
#print axioms Martel.Semantics.martel_refused_at_sixteen
#print axioms Martel.Semantics.martelCalls_words_distinct
#print axioms Martel.Semantics.exampleLaunch_good
#print axioms Martel.Semantics.kernel_launch_good
#print axioms Martel.Semantics.ordinary_launch_good
#print axioms Martel.Semantics.wideChoice_fair
#print axioms Martel.Semantics.frameRoom_covers_calls
#print axioms Martel.Semantics.martelCalls_bent
#print axioms Martel.Semantics.bent_distinct
#print axioms Martel.Semantics.helperLaunch_good
#print axioms Martel.Semantics.freeing_supported
#print axioms Martel.Semantics.Tidy.unmap
#print axioms Martel.Semantics.Tidy.effects
#print axioms Martel.Semantics.allocate_fits
#print axioms Martel.Semantics.calls_preserved
#print axioms Martel.Semantics.emitted_by_martel
#print axioms Martel.Semantics.calls_preserve_behaviour
#print axioms Martel.Semantics.emitted_within_limits
#print axioms Martel.Semantics.counts_agree
#print axioms Martel.Semantics.accepted_supported
#print axioms Martel.Semantics.accepted_calls_full
#print axioms Martel.Semantics.crossed_supported
#print axioms Martel.Semantics.crossed_means
#print axioms Martel.Semantics.crossed_one_meaning
#print axioms Martel.Semantics.pair_defined
#print axioms Martel.Semantics.accepted_narrow
#print axioms Martel.Semantics.calls_one_result
#print axioms Martel.Semantics.calls_open_only_in_placement
#print axioms Martel.Semantics.allocations_open_only_in_placement
#print axioms Martel.Semantics.helpers_one_result
#print axioms Martel.Semantics.machine_goes_on
#print axioms Martel.Semantics.full_count_helper_differs_from_function
#print axioms Martel.Semantics.Heap.emitSpanBits_computes
#print axioms Martel.Semantics.Heap.spanBits_isSet
#print axioms Martel.Semantics.Heap.emitSpare_computes
#print axioms Martel.Semantics.Heap.spare_isSet
#print axioms Martel.Semantics.Search.takeRoom_reserves
#print axioms Martel.Semantics.Search.path_bytes_stay_in_their_room
#print axioms Martel.Semantics.Search.emitPathExec_writes_elsewhere
