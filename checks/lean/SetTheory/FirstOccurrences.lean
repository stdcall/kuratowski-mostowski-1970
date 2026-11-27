import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Find

namespace SetTheory

/-- The first indices of all eligible values in an enumeration. -/
def FirstOccurrence {α : Type*} (u : ℕ → α) (eligible : α → Prop) :=
  {n : ℕ // eligible (u n) ∧ ∀ m < n, u m ≠ u n}

def firstValue {α : Type*} (u : ℕ → α) (eligible : α → Prop)
    (n : FirstOccurrence u eligible) : {x : α // x ∈ Set.range u ∧ eligible x} :=
  ⟨u n.val, ⟨n.val, rfl⟩, n.property.1⟩

/-- Restricting to first occurrences gives a bijection even for empty eligible range. -/
theorem first_occurrences_bijective {α : Type*} (u : ℕ → α) (eligible : α → Prop) :
    Function.Bijective (firstValue u eligible) := by
  classical
  constructor
  · intro a b h
    have same : u a.val = u b.val := congrArg Subtype.val h
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with lt | eq | gt
    · exact (b.property.2 a.val lt same).elim
    · exact eq
    · exact (a.property.2 b.val gt same.symm).elim
  · intro x
    have occurs : ∃ n, u n = x.val := x.property.1
    have value := Nat.find_spec occurs
    refine ⟨⟨Nat.find occurs, value.symm ▸ x.property.2, ?_⟩, Subtype.ext value⟩
    intro m before same
    exact Nat.find_min occurs before (same.trans value)

#print axioms SetTheory.first_occurrences_bijective
end SetTheory
