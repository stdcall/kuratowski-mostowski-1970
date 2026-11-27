import Mathlib.Data.Set.Insert

namespace SetTheory

/-- The single closure identity of Iseki, without a hypothesis on the empty set. -/
theorem iseki_closure_identity {α : Type*} (c : Set α → Set α) :
    (∀ A B, A ∪ c A ∪ c (c B) = c (A ∪ B)) ↔
      (∀ A B, c (A ∪ B) = c A ∪ c B) ∧
      (∀ A, c (c A) = c A) ∧ (∀ A, A ⊆ c A) := by
  constructor
  · intro h
    have diagonal (A : Set α) : A ∪ c A ∪ c (c A) = c A := by
      simpa only [Set.union_self] using h A A
    have extensive (A : Set α) : A ⊆ c A := by
      intro x hx
      rw [← diagonal A]
      exact Or.inl (Or.inl hx)
    have idempotent (A : Set α) : c (c A) = c A := by
      apply Set.Subset.antisymm _ (extensive (c A))
      intro x hx
      rw [← diagonal A]
      exact Or.inr hx
    refine ⟨?_, idempotent, extensive⟩
    intro A B
    rw [← h, Set.union_eq_right.mpr (extensive A), idempotent B]
  · rintro ⟨additive, idempotent, extensive⟩ A B
    rw [Set.union_eq_right.mpr (extensive A), idempotent B, additive A B]

#print axioms SetTheory.iseki_closure_identity

end SetTheory
