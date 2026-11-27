import Mathlib.Data.Sum.Order
import Mathlib.Order.Bounds.Basic

namespace SetTheory

/-- The seam in the ordered sum of two orders without adjacent endpoints
is a proper, unrealized MacNeille cut. -/
theorem ordered_sum_gap (α β : Type*) [LinearOrder α] [LinearOrder β]
    [NoMaxOrder α] [NoMinOrder β] [Nonempty α] [Nonempty β] :
    ∃ L R : Set (α ⊕ₗ β), L.Nonempty ∧ R.Nonempty ∧
      upperBounds L = R ∧ lowerBounds R = L ∧ Disjoint L R := by
  let left (a : α) : α ⊕ₗ β := toLex (.inl a)
  let right (b : β) : α ⊕ₗ β := toLex (.inr b)
  refine ⟨Set.range left, Set.range right, Set.range_nonempty left,
    Set.range_nonempty right, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨a | b, rfl⟩ := toLex.surjective x
      · obtain ⟨a', ha⟩ := exists_gt a
        exact (ha.not_ge (Sum.Lex.inl_le_inl_iff.mp
          (h (Set.mem_range_self a')))).elim
      · exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩ _ ⟨a, rfl⟩
      exact Sum.Lex.inl_le_inr a b
  · ext x
    constructor
    · intro h
      obtain ⟨a | b, rfl⟩ := toLex.surjective x
      · exact ⟨a, rfl⟩
      · obtain ⟨b', hb⟩ := exists_lt b
        exact (hb.not_ge (Sum.Lex.inr_le_inr_iff.mp
          (h (Set.mem_range_self b')))).elim
    · rintro ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact Sum.Lex.inl_le_inr a b
  · apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h

#print axioms SetTheory.ordered_sum_gap

end SetTheory
