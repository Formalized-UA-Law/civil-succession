import CivilSuccession.Basic
import CivilSuccession.Generated

open CivilSuccession.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms queue_rules_ok
#print axioms queue_ordinals
#print axioms every_queue_has_a_rule
#print axioms mandatory_rules_ok
#print axioms CivilSuccession.estate_shares_sum_to_one
#print axioms CivilSuccession.mandatory_shares_leave_half
#print axioms CivilSuccession.calledQueue_some
