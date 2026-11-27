import Mathlib.Data.Set.Insert
import Mathlib.Data.List.OfFn

namespace SetTheory

private def initialSegment (b : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => b i

/-- With the empty prefix in every branch, the root excludes one of two points. -/
theorem empty_prefix_obstructs_union (H : List ℕ → Set Bool)
    (h : ∀ e, ∃ v : Bool, H e = {v}) :
    {x | ∃ b : ℕ → ℕ, ∀ n, x ∈ H (initialSegment b n)} ≠ Set.univ := by
  obtain ⟨v, hv⟩ := h []
  intro heq
  have hx : (!v) ∈ {x | ∃ b : ℕ → ℕ, ∀ n, x ∈ H (initialSegment b n)} := by
    rw [heq]
    exact Set.mem_univ _
  obtain ⟨b, hb⟩ := hx
  have hr := hb 0
  simp [initialSegment, hv] at hr

/-- With positive lengths a singleton-valued scheme realizes both points. -/
theorem positive_prefix_realizes_union :
    ∃ H : List ℕ → Set Bool, (∀ e, ∃ v : Bool, H e = {v}) ∧
      {x | ∃ b : ℕ → ℕ, ∀ n, x ∈ H (initialSegment b (n + 1))} = Set.univ := by
  let H : List ℕ → Set Bool := fun e => {decide (e.head? = some 0)}
  refine ⟨H, fun e => ⟨_, rfl⟩, Set.eq_univ_of_forall ?_⟩
  intro x
  cases x with
  | false =>
    refine ⟨fun _ => 1, fun n => ?_⟩
    simp [H, initialSegment, List.ofFn_succ]
  | true =>
    refine ⟨fun _ => 0, fun n => ?_⟩
    simp [H, initialSegment, List.ofFn_succ]

#print axioms SetTheory.empty_prefix_obstructs_union
#print axioms SetTheory.positive_prefix_realizes_union
end SetTheory
