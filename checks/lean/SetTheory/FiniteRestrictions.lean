import Mathlib.Data.Set.Insert

namespace SetTheory

private abbrev Relation := Nat → Nat → Prop

private def cut (r : Relation) (n : Nat) : Relation :=
  fun x y => x < n ∧ y < n ∧ r x y

private def inField (r : Relation) (x : Nat) := ∃ y, r x y ∨ r y x

-- Empty relations and relations consisting of a single diagonal pair.
private def singleLoop (r : Relation) :=
  ∃ k : Nat, ∀ x y, r x y → x = k ∧ y = k

private theorem loopOfCut {r : Relation} {n k x y : Nat}
    (small : ∀ i j, cut r n i j → i = k ∧ j = k)
    (hx : x < n) (hy : y < n) (edge : r x y ∨ r y x) : x = k := by
  rcases edge with h | h
  · exact (small x y ⟨hx, hy, h⟩).1
  · exact (small y x ⟨hy, hx, h⟩).2

theorem finite_restrictions_counterexample :
    (∀ x, ∃ r, singleLoop r ∧ inField r x) ∧
    (∀ r, singleLoop r → ∀ n, singleLoop (cut r n)) ∧
    ¬ ∃ r, (∀ x, inField r x) ∧ ∀ n, singleLoop (cut r n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨fun i j => i = x ∧ j = x, ⟨x, fun _ _ h => h⟩,
      x, Or.inl ⟨rfl, rfl⟩⟩
  · rintro r ⟨k, h⟩ n
    exact ⟨k, fun x y edge => h x y edge.2.2⟩
  · rintro ⟨r, field, restricted⟩
    obtain ⟨u, hu⟩ := field 0
    obtain ⟨v, hv⟩ := field 1
    obtain ⟨k, hk⟩ := restricted (u + v + 2)
    have zero : 0 = k := loopOfCut hk (by omega) (by omega) hu
    have one : 1 = k := loopOfCut hk (by omega) (by omega) hv
    omega

#print axioms finite_restrictions_counterexample

end SetTheory
