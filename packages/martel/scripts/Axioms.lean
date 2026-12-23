import Martel.Semantics.Sanity
import Martel.Semantics.Rejected
import Martel.Semantics.Preserve.Runs
import Martel.Semantics.Calls.Accepted
import Martel.Semantics.Calls.Helpers
import Martel.Semantics.Calls.Pages
import Martel.Semantics.Calls.Proven
import Martel.Semantics.Refused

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
#print axioms Martel.Semantics.kernel_launch_good
#print axioms Martel.Semantics.ordinary_launch_good
#print axioms Martel.Semantics.wideChoice_fair
#print axioms Martel.Semantics.frameRoom_covers_calls
#print axioms Martel.Semantics.martelCalls_bent
#print axioms Martel.Semantics.bent_distinct
#print axioms Martel.Semantics.helperLaunch_good
#print axioms Martel.Semantics.freeing_supported
#print axioms Martel.Semantics.built_supported
#print axioms Martel.Semantics.freeing_runs
#print axioms Martel.Semantics.built_runs
#print axioms Martel.Semantics.helper_that_forgets_one_save_refused
#print axioms Martel.Semantics.helper_restoring_in_wrong_order_refused
#print axioms Martel.Semantics.helper_freeing_wrong_object_refused
#print axioms Martel.Semantics.constructor_helper_swapping_fields_refused
#print axioms Martel.Semantics.flipped_tag_test_refused
#print axioms Martel.Semantics.martel_helper_bytes
#print axioms Martel.Semantics.wrong_helpers_contradict_emission
#print axioms Martel.Semantics.full_count_helper_differs_from_function
#print axioms Martel.Semantics.only_an_object_has_a_full_count
#print axioms Martel.Semantics.short_page_is_refused
#print axioms Martel.Semantics.shared_addresses_are_refused
#print axioms Martel.Semantics.countedElsewhere_supported
#print axioms Martel.Semantics.shortPage_means
#print axioms Martel.Semantics.sharedAddresses_means
#print axioms Martel.Semantics.tidyLaunch_good
#print axioms Martel.Semantics.machine_loses_rest_of_short_page
#print axioms Martel.Semantics.machine_counts_in_other_region
#print axioms Martel.Semantics.both_conditions_needed
#print axioms Martel.Semantics.tidy_launch_agrees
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
