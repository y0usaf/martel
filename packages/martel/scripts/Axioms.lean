import Martel.Semantics.Sanity
import Martel.Semantics.Rejected
import Martel.Semantics.Preserve.Runs
import Martel.Semantics.Calls.Limits

#print axioms Martel.Semantics.spill_across_call_runs
#print axioms Martel.Semantics.shared_register_breaks_conclusion
#print axioms Martel.Semantics.lost_rejected
#print axioms Martel.Semantics.separate_accepted
#print axioms Martel.Semantics.label_now_rejected
#print axioms Martel.Semantics.wide_now_rejected
#print axioms Martel.Semantics.allocation_preserves_behaviour
#print axioms Martel.Semantics.swapped_arguments_refused
#print axioms Martel.Semantics.clobbered_saved_register_refused
#print axioms Martel.Semantics.lost_stack_argument_refused
#print axioms Martel.Semantics.stack_argument_off_by_one_refused
#print axioms Martel.Semantics.overwritten_return_address_refused
#print axioms Martel.Semantics.result_in_wrong_register_refused
#print axioms Martel.Semantics.arguments_left_on_stack_refused
#print axioms Martel.Semantics.restore_order_refused
#print axioms Martel.Semantics.huge_frame_refused
#print axioms Martel.Semantics.tail_call_keeping_frame_refused
#print axioms Martel.Semantics.closure_in_wrong_register_refused
#print axioms Martel.Semantics.moves_in_order_refused
#print axioms Martel.Semantics.misaligned_stack_refused
#print axioms Martel.Semantics.refusing_everything_refused
#print axioms Martel.Semantics.never_returning_refused
#print axioms Martel.Semantics.looping_with_too_many_calls_refused
#print axioms Martel.Semantics.martel_refused_at_sixteen
#print axioms Martel.Semantics.martelCalls_words_distinct
#print axioms Martel.Semantics.mainWithSeven_supported
#print axioms Martel.Semantics.calleeWithEight_supported
#print axioms Martel.Semantics.closureWithEight_supported
#print axioms Martel.Semantics.mainWithSeven_preserved
#print axioms Martel.Semantics.calleeWithEight_preserved
#print axioms Martel.Semantics.closureWithEight_preserved
#print axioms Martel.Semantics.part_page_loses_argument
#print axioms Martel.Semantics.part_page_is_refused
#print axioms Martel.Semantics.lost_page_loses_return_address
#print axioms Martel.Semantics.lost_page_is_refused
#print axioms Martel.Semantics.exampleLaunch_good
#print axioms Martel.Semantics.flipped_tag_test_accepted
