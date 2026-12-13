/-
Intestate succession in the Civil Code: the order of queues and the size
of a share.

Article 1258 calls the queues one after another. Article 1267 makes the
shares of the heirs of the called queue equal. Article 1266 gives the
persons who inherit by representation the share of their dead relative,
divided equally. Article 1275 passes the share of an heir who refused to
the other heirs of the queue, equally. Article 1241 writes the mandatory share as one half of
the share the person would take by law.

Who is an heir, who is unable to work, and whether an heir accepted the
estate are facts decided outside this kernel. The kernel takes the counts
and proves the arithmetic that follows for every count.

A share is a fraction `num / den`. `Frac.eq` is the same writing.
`Frac.same` is the same value by cross product. No floating point is used.
-/
namespace CivilSuccession

structure Frac where
  num : Nat
  den : Nat
deriving Repr, DecidableEq, BEq, Inhabited

def Frac.wf (f : Frac) : Bool :=
  decide (0 < f.num) && decide (0 < f.den) && decide (Nat.gcd f.num f.den = 1)

def Frac.le (a b : Frac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def Frac.eq (a b : Frac) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

/-- The same value by cross product. It is not the same writing. -/
def Frac.same (a b : Frac) : Prop :=
  a.num * b.den = b.num * a.den

/-- Sum by cross product. The result is not reduced. -/
def Frac.add (a b : Frac) : Frac :=
  { num := a.num * b.den + b.num * a.den, den := a.den * b.den }

def Frac.sum : List Frac → Frac
  | [] => { num := 0, den := 1 }
  | x :: xs => Frac.add x (Frac.sum xs)

/-- Article 1267(1): each of `heirs` heirs of the called queue takes an equal share. -/
def equalShare (heirs : Nat) : Frac :=
  { num := 1, den := heirs }

/-- Article 1266(5): each of `takers` persons who inherit by representation takes
an equal part of the share of their dead relative, one of `heirs` heirs. -/
def representedShare (heirs takers : Nat) : Frac :=
  { num := 1, den := heirs * takers }

/-- Article 1241(1): one half of the share the person would take by law
among `heirs` heirs. -/
def mandatoryShare (heirs : Nat) : Frac :=
  { num := 1, den := heirs * 2 }

/-- Article 1275(2): the share of an heir who refused, one of `others + 1`
heirs, is divided equally between the `others` heirs who remain. This is the
part each of them receives on top of the own share. -/
def refusedPart (others : Nat) : Frac :=
  { num := 1, den := (others + 1) * others }

/-- The shares of a whole estate. `stems` has one number for each heir of the
called queue: `1` for an heir who inherits in person, otherwise the number of
persons who inherit in that heir's place. `heirs` is the number of stems. -/
def estateShares (heirs : Nat) : List Nat → List Frac
  | [] => []
  | takers :: rest =>
    List.replicate takers (representedShare heirs takers) ++ estateShares heirs rest

/-- Product. The result is not reduced. -/
def Frac.mul (a b : Frac) : Frac :=
  { num := a.num * b.num, den := a.den * b.den }

/-- Articles 1261-1265 name five queues. -/
def queueCount : Nat := 5

/-- A line that names a queue: ``У першу чергу право на спадкування за законом``. -/
structure QueueRule where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  queue : Nat
  excluded : Bool
deriving Repr, DecidableEq, BEq

inductive EqualKind
  | heirs
  | representation
  | refusal
deriving Repr, DecidableEq, BEq, Inhabited

/-- A line that makes shares equal. `heirs` is article 1267(1).
`representation` is article 1266(5). `refusal` is article 1275(2).
The line writes no number. -/
structure EqualRule where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  kind : EqualKind
  excluded : Bool
deriving Repr, DecidableEq, BEq

/-- The written factor of the mandatory share: ``половину частки``. -/
structure MandatoryRule where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  factor : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

def queueRulesOk (xs : List QueueRule) : Bool :=
  xs.all fun item =>
    decide (0 < item.code) &&
      decide (0 < item.headingOrdinal) &&
      decide (0 < item.part) &&
      decide (0 < item.index) &&
      decide (0 < item.line) &&
      decide (0 < item.queue) &&
      decide (item.queue ≤ queueCount)

def equalRulesOk (xs : List EqualRule) : Bool :=
  xs.all fun item =>
    decide (0 < item.code) &&
      decide (0 < item.headingOrdinal) &&
      decide (0 < item.part) &&
      decide (0 < item.index) &&
      decide (0 < item.line)

def mandatoryRulesOk (xs : List MandatoryRule) : Bool :=
  xs.all fun item =>
    Frac.wf item.factor &&
      decide (0 < item.code) &&
      decide (0 < item.headingOrdinal) &&
      decide (0 < item.part) &&
      decide (0 < item.index) &&
      decide (0 < item.line) &&
      Frac.eq item.factor { num := 1, den := 2 }

/-- Article 1258(2): the first queue, counted from `first`, that has an heir. -/
def calledFrom (first : Nat) : List Nat → Option Nat
  | [] => none
  | count :: rest => if 0 < count then some first else calledFrom (first + 1) rest

/-- The called queue, counted from 1. `none` means no queue has an heir. -/
def calledQueue (counts : List Nat) : Option Nat :=
  calledFrom 1 counts

/-- Adding `c` copies of `1 / d` to a list whose sum has the value `b / d`
gives the value `(c + b) / d`. -/
private theorem sum_replicate_append (d b : Nat) (rest : List Frac)
    (h : (Frac.sum rest).num * d = b * (Frac.sum rest).den) :
    ∀ c : Nat,
      (Frac.sum (List.replicate c { num := 1, den := d } ++ rest)).num * d
        = (c + b) * (Frac.sum (List.replicate c { num := 1, den := d } ++ rest)).den
  | 0 => by
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    exact h
  | c + 1 => by
    have ih := sum_replicate_append d b rest h c
    simp only [List.replicate_succ, List.cons_append, Frac.sum, Frac.add] at ih ⊢
    grind

private theorem sum_replicate (d c : Nat) :
    (Frac.sum (List.replicate c { num := 1, den := d })).num * d
      = c * (Frac.sum (List.replicate c { num := 1, den := d })).den := by
  have h := sum_replicate_append d 0 [] (by simp [Frac.sum]) c
  simp only [List.append_nil, Nat.add_zero] at h
  exact h

private theorem sum_estate (heirs : Nat) :
    ∀ stems : List Nat, (∀ t ∈ stems, 0 < t) →
      (Frac.sum (estateShares heirs stems)).num * heirs
        = stems.length * (Frac.sum (estateShares heirs stems)).den
  | [], _ => by simp [estateShares, Frac.sum]
  | t :: rest, hpos => by
    have ht : 0 < t := hpos t (List.mem_cons_self ..)
    have ih := sum_estate heirs rest (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    have hrest : (Frac.sum (estateShares heirs rest)).num * (heirs * t)
        = rest.length * t * (Frac.sum (estateShares heirs rest)).den := by grind
    have key := sum_replicate_append (heirs * t) (rest.length * t) (estateShares heirs rest) hrest t
    simp only [estateShares, representedShare, List.length_cons]
    apply Nat.eq_of_mul_eq_mul_right ht
    grind

/-- Article 1267(1). For every positive number of heirs, the equal shares
of all heirs make the whole estate. -/
theorem equal_shares_sum_to_one (heirs : Nat) (h : 0 < heirs) :
    Frac.same (Frac.sum (List.replicate heirs (equalShare heirs))) { num := 1, den := 1 } := by
  have key := sum_replicate heirs heirs
  unfold Frac.same equalShare
  apply Nat.eq_of_mul_eq_mul_right h
  grind

/-- Article 1266(5). For every positive number of persons who inherit by
representation, their parts together are the share of their dead relative. -/
theorem represented_shares_sum_to_the_stem_share (heirs takers : Nat) (h : 0 < takers) :
    Frac.same
      (Frac.sum (List.replicate takers (representedShare heirs takers)))
      (equalShare heirs) := by
  have key := sum_replicate (heirs * takers) takers
  unfold Frac.same equalShare representedShare
  apply Nat.eq_of_mul_eq_mul_right h
  grind

/-- Articles 1266 and 1267 together. For every non-empty list of heirs of
the called queue, each replaced by any positive number of persons, all
shares make the whole estate. -/
theorem estate_shares_sum_to_one (stems : List Nat)
    (hne : stems ≠ []) (hpos : ∀ t ∈ stems, 0 < t) :
    Frac.same (Frac.sum (estateShares stems.length stems)) { num := 1, den := 1 } := by
  have key := sum_estate stems.length stems hpos
  have hlen : 0 < stems.length := List.length_pos_iff.mpr hne
  unfold Frac.same
  apply Nat.eq_of_mul_eq_mul_right hlen
  grind

/-- Article 1275(2) agrees with article 1267(1). For every number of heirs
who remain, the own share plus the part of the refused share is the equal
share among those who remain. -/
theorem refusal_gives_the_equal_share_of_the_rest (others : Nat) :
    Frac.same
      (Frac.add (equalShare (others + 1)) (refusedPart others))
      (equalShare others) := by
  unfold Frac.same Frac.add equalShare refusedPart
  grind

/-- An heir who inherits in person is a stem of one: the share is `1 / heirs`. -/
theorem represented_by_one_is_the_equal_share (heirs : Nat) :
    Frac.eq (representedShare heirs 1) (equalShare heirs) = true := by
  simp [Frac.eq, representedShare, equalShare]

theorem equalShare_wf (heirs : Nat) (h : 0 < heirs) : Frac.wf (equalShare heirs) = true := by
  simp [Frac.wf, equalShare, h]

theorem equalShare_of_no_heirs_is_not_a_share : Frac.wf (equalShare 0) = false := by decide

/-- Article 1241(1). Two mandatory shares are one share by law. -/
theorem mandatory_share_is_half_of_the_legal_share (heirs : Nat) :
    Frac.same
      (Frac.add (mandatoryShare heirs) (mandatoryShare heirs))
      (equalShare heirs) := by
  unfold Frac.same Frac.add mandatoryShare equalShare
  grind

/-- The mandatory share is the written half times the share by law. -/
theorem mandatory_share_is_the_written_half (heirs : Nat) :
    Frac.same
      (Frac.mul { num := 1, den := 2 } (equalShare heirs))
      (mandatoryShare heirs) := by
  unfold Frac.same Frac.mul mandatoryShare equalShare
  grind

theorem mandatory_share_is_at_most_the_legal_share (heirs : Nat) :
    Frac.le (mandatoryShare heirs) (equalShare heirs) = true := by
  unfold Frac.le mandatoryShare equalShare
  exact decide_eq_true (show 1 * heirs ≤ 1 * (heirs * 2) by omega)

/-- For every number `entitled` of persons with a mandatory share among
`heirs` heirs by law, the mandatory shares together are at most one half
of the estate. The will always keeps the other half. -/
theorem mandatory_shares_leave_half (heirs entitled : Nat)
    (h : 0 < heirs) (hle : entitled ≤ heirs) :
    Frac.le
      (Frac.sum (List.replicate entitled (mandatoryShare heirs)))
      { num := 1, den := 2 } = true := by
  have key := sum_replicate (heirs * 2) entitled
  unfold Frac.le mandatoryShare
  apply decide_eq_true
  apply Nat.le_of_mul_le_mul_right _ h
  have hmul := Nat.mul_le_mul_right
    (Frac.sum (List.replicate entitled { num := 1, den := heirs * 2 })).den hle
  grind

/-- Article 1258(2). The called queue has an heir, and every queue before it has none. -/
theorem calledFrom_some (first : Nat) :
    ∀ (counts : List Nat) (queue : Nat), calledFrom first counts = some queue →
      ∃ before count after,
        counts = before ++ count :: after ∧ (∀ c ∈ before, c = 0) ∧ 0 < count ∧
          queue = first + before.length
  | [], _, h => by simp [calledFrom] at h
  | count :: rest, queue, h => by
    unfold calledFrom at h
    by_cases hc : 0 < count
    · simp only [hc, ↓reduceIte] at h
      refine ⟨[], count, rest, rfl, ?_, hc, ?_⟩
      · intro c hmem
        cases hmem
      · cases h
        rfl
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨before, c, after, hsplit, hzero, hpos, hq⟩ :=
        calledFrom_some (first + 1) rest queue h
      refine ⟨count :: before, c, after, ?_, ?_, hpos, ?_⟩
      · rw [hsplit]
        rfl
      · intro x hx
        cases hx with
        | head => omega
        | tail _ hmem => exact hzero x hmem
      · simp only [List.length_cons]
        omega

theorem calledQueue_some (counts : List Nat) (queue : Nat)
    (h : calledQueue counts = some queue) :
    ∃ before count after,
      counts = before ++ count :: after ∧ (∀ c ∈ before, c = 0) ∧ 0 < count ∧
        queue = 1 + before.length :=
  calledFrom_some 1 counts queue h

/-- No queue is called exactly when every queue is empty. -/
theorem calledFrom_none (first : Nat) :
    ∀ counts : List Nat, calledFrom first counts = none ↔ ∀ c ∈ counts, c = 0
  | [] => by simp [calledFrom]
  | count :: rest => by
    unfold calledFrom
    by_cases hc : 0 < count
    · simp only [hc, ↓reduceIte]
      constructor
      · intro h
        cases h
      · intro h
        have := h count (List.mem_cons_self ..)
        omega
    · simp only [hc, ↓reduceIte]
      rw [calledFrom_none (first + 1) rest]
      constructor
      · intro h x hx
        cases hx with
        | head => omega
        | tail _ hmem => exact h x hmem
      · intro h x hx
        exact h x (List.mem_cons_of_mem _ hx)

theorem calledQueue_none (counts : List Nat) :
    calledQueue counts = none ↔ ∀ c ∈ counts, c = 0 :=
  calledFrom_none 1 counts

/-- Two brothers in the second queue are called when the first queue is empty,
whatever stands in the later queues. -/
theorem second_queue_is_called_when_the_first_is_empty :
    calledQueue [0, 2, 0, 0, 1] = some 2 := by decide

/-- A spouse and two children, one of them dead and replaced by three grandchildren. -/
theorem spouse_child_and_three_grandchildren :
    estateShares 3 [1, 1, 3] =
      [{ num := 1, den := 3 }, { num := 1, den := 3 },
       { num := 1, den := 9 }, { num := 1, den := 9 }, { num := 1, den := 9 }] := by decide

end CivilSuccession
