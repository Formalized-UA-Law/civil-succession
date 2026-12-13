import CivilSuccession.Basic

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace CivilSuccession.Generated

open CivilSuccession

/- Corpus commit `736055ecb1cecf8a1a739a04ae59545ebcbd44fd`. -/

def queueRules : List QueueRule := [
  { code := 12610000, headingOrdinal := 1, part := 1, index := 1, line := 19340, queue := 1, excluded := false },
  { code := 12620000, headingOrdinal := 1, part := 1, index := 1, line := 19346, queue := 2, excluded := false },
  { code := 12630000, headingOrdinal := 1, part := 1, index := 1, line := 19352, queue := 3, excluded := false },
  { code := 12640000, headingOrdinal := 1, part := 1, index := 1, line := 19358, queue := 4, excluded := false },
  { code := 12650000, headingOrdinal := 1, part := 1, index := 1, line := 19364, queue := 5, excluded := false },
  { code := 12650000, headingOrdinal := 1, part := 2, index := 2, line := 19370, queue := 5, excluded := false },
]

def equalRules : List EqualRule := [
  { code := 12660000, headingOrdinal := 1, part := 5, index := 1, line := 19391, kind := EqualKind.representation, excluded := false },
  { code := 12670000, headingOrdinal := 1, part := 1, index := 1, line := 19400, kind := EqualKind.heirs, excluded := false },
  { code := 12750000, headingOrdinal := 1, part := 2, index := 1, line := 19532, kind := EqualKind.refusal, excluded := false },
]

def mandatoryRules : List MandatoryRule := [
  { code := 12410000, headingOrdinal := 1, part := 1, index := 1, line := 19025, factor := { num := 1, den := 2 }, excluded := false },
]

theorem queue_rules_ok : queueRulesOk queueRules = true := by decide
theorem equal_rules_ok : equalRulesOk equalRules = true := by decide
theorem mandatory_rules_ok : mandatoryRulesOk mandatoryRules = true := by decide

theorem queue_rule_count : queueRules.length = 6 := rfl
theorem equal_rule_count : equalRules.length = 3 := rfl
theorem mandatory_rule_count : mandatoryRules.length = 1 := rfl

theorem queue_ordinals :
    queueRules.map (·.queue) = [1, 2, 3, 4, 5, 5] := by decide

theorem every_queue_has_a_rule :
    (List.range queueCount).all (fun i =>
      queueRules.any (fun rule => decide (rule.queue = i + 1))) = true := by decide

theorem every_equal_rule_is_stored :
    equalRules.any (fun rule => rule.kind == EqualKind.heirs) = true ∧
      equalRules.any (fun rule => rule.kind == EqualKind.representation) = true ∧
      equalRules.any (fun rule => rule.kind == EqualKind.refusal) = true := by decide

end CivilSuccession.Generated
