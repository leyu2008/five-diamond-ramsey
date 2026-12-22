import RkD5.LocalCharges

open scoped BigOperators Classical

namespace RkD5

/-- A transfer is accounted for by one weight per ordered source/target
pair. The sums at each end are inequalities because the receiving budget
can overestimate the amount sent. -/
structure ChargeTable {ι : Type*} [Fintype ι]
    (weight : ι → ℚ) (gap : ι → ℕ) (allowed : ℕ → Prop)
    (sent received : ι → ℚ) where
  entry : ι → ι → ℚ
  nonnegative : ∀ source target, 0 ≤ entry source target
  support : ∀ source target, entry source target ≠ 0 →
    allowed (gap source) ∧ gap source + 2 ≤ gap target
  source_bound : ∀ source, weight source * sent source ≤ ∑ target, entry source target
  target_bound : ∀ target, (∑ source, entry source target) ≤ weight target * received target

/-- Per-group certificates imply the global transfer inequality by
interchanging the finite sums. -/
theorem ChargeTable.total_le {ι : Type*} [Fintype ι]
    {weight : ι → ℚ} {gap : ι → ℕ} {allowed : ℕ → Prop}
    {sent received : ι → ℚ} (table : ChargeTable weight gap allowed sent received) :
    total weight sent ≤ total weight received := by
  unfold total
  calc
    _ ≤ ∑ source, ∑ target, table.entry source target :=
      Finset.sum_le_sum fun source _ => table.source_bound source
    _ = ∑ target, ∑ source, table.entry source target := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun target _ => table.target_bound target

/-- In particular an incoming charge cannot reach a group whose gap is
less than two above every allowed source gap. -/
theorem ChargeTable.empty_column {ι : Type*} [Fintype ι]
    {weight : ι → ℚ} {gap : ι → ℕ} {allowed : ℕ → Prop}
    {sent received : ι → ℚ} (table : ChargeTable weight gap allowed sent received)
    (target : ι) (h : ∀ j, allowed j → gap target < j + 2) :
    (∑ source, table.entry source target) = 0 := by
  apply Finset.sum_eq_zero
  intro source _
  by_contra hn
  obtain ⟨hs, ht⟩ := table.support source target hn
  exact (Nat.not_lt_of_ge ht) (h _ hs)

/-- Compose the two applications directly from finite local charge
tables, without assuming either global transfer inequality. -/
theorem twoApplications_from_tables {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (gap : ι → ℕ)
    (base keptFirst sentFirst incomingFirst keptSecond sentSecond incomingSecond final : ι → ℚ)
    (hFirst : ∀ i, if gap i = 4 ∨ gap i = 5 then
          base i ≤ keptFirst i + sentFirst i
        else base i ≤ keptFirst i ∧ sentFirst i = 0)
    (hSecond : ∀ i, if gap i = 6 ∨ gap i = 7 then
          keptFirst i + incomingFirst i ≤ keptSecond i + sentSecond i
        else keptFirst i + incomingFirst i ≤ keptSecond i ∧ sentSecond i = 0)
    (first : ChargeTable w gap (fun j => j = 4 ∨ j = 5) sentFirst incomingFirst)
    (second : ChargeTable w gap (fun j => j = 6 ∨ j = 7) sentSecond incomingSecond)
    (hFinal : ∀ i, keptSecond i + incomingSecond i ≤ final i) :
    total w base ≤ total w final :=
  twoApplications w hw gap base keptFirst sentFirst incomingFirst
    keptSecond sentSecond incomingSecond final hFirst hSecond first.total_le second.total_le hFinal

end RkD5
