import Mathlib.Data.Set.Insert

namespace SetTheory

private def meets (exactly : Bool) (required actual : Nat) : Prop :=
  if exactly then actual = required else required ≤ actual

theorem finite_split_criterion (n p q : Nat) (i j : Bool) :
    (∃ a b : Nat, a + b = n ∧ meets i p a ∧ meets j q b) ↔
      (if i && j then n = p + q else p + q ≤ n) := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    cases i <;> cases j <;> simp_all [meets] <;> omega
  · intro h
    cases i <;> cases j
    · refine ⟨p, n - p, ?_⟩
      simp_all [meets]
      omega
    · refine ⟨n - q, q, ?_⟩
      simp_all [meets]
      omega
    · refine ⟨p, n - p, ?_⟩
      simp_all [meets]
      omega
    · exact ⟨p, q, by simpa [meets] using h.symm⟩

theorem unique_default {α : Type*} (P : α → Prop) [DecidablePred P] (a x : α) :
    ∃! y, (P x ∧ y = x) ∨ (¬ P x ∧ y = a) := by
  by_cases h : P x
  · exact ⟨x, Or.inl ⟨h, rfl⟩, fun y hy => hy.elim And.right (fun h' => (h'.1 h).elim)⟩
  · exact ⟨a, Or.inr ⟨h, rfl⟩, fun y hy => hy.elim (fun h' => (h h'.1).elim) And.right⟩

theorem inclusion_equivalences {α : Type*} (A B : Set α) :
    (A ⊆ B ↔ A ∪ B = B) ∧ (A ⊆ B ↔ A ∩ B = A) :=
  ⟨sup_eq_right.symm, inf_eq_left.symm⟩

def pairCode {α : Type*} (a b : α) : Set (Set α) := {{a}, {a, b}}

private theorem first_of_singleton_mem {α : Type*} {a b x : α}
    (h : ({x} : Set α) ∈ pairCode a b) : x = a := by
  rcases Set.mem_insert_iff.mp h with h | h
  · simpa using h
  · have equal := Set.mem_singleton_iff.mp h
    have ha : a ∈ ({x} : Set α) := equal ▸ Set.mem_insert a {b}
    exact (Set.mem_singleton_iff.mp ha).symm

private theorem right_mem {α : Type*} {a b x : α}
    (h : ({a, x} : Set α) ∈ pairCode a b) : x = a ∨ x = b := by
  have hx : x ∈ ({a, x} : Set α) := Set.mem_insert_of_mem a (Set.mem_singleton x)
  rcases Set.mem_insert_iff.mp h with h | h
  · exact Or.inl (Set.mem_singleton_iff.mp (h ▸ hx))
  · have equal := Set.mem_singleton_iff.mp h
    simpa using (equal ▸ hx : x ∈ ({a, b} : Set α))

theorem ordered_pair_eq_iff {α : Type*} (a b c d : α) :
    pairCode a b = pairCode c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have first : a = c := by
      apply first_of_singleton_mem (b := d)
      rw [← h]
      exact Set.mem_insert _ _
    subst c
    have hb : b = a ∨ b = d := by
      apply right_mem
      rw [← h]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hd : d = a ∨ d = b := by
      apply right_mem
      rw [h]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact ⟨rfl, hb.elim (fun ba => hd.elim (fun da => ba.trans da.symm) Eq.symm) id⟩
  · rintro ⟨rfl, rfl⟩
    rfl

#print axioms inclusion_equivalences
#print axioms ordered_pair_eq_iff
#print axioms finite_split_criterion
#print axioms unique_default

end SetTheory
