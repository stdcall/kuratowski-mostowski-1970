import Mathlib.Data.Nat.Choose.Basic

namespace SetTheory

private def triangular (n : Nat) := (n + 1).choose 2

private theorem triangular_step (n : Nat) :
    triangular (n + 1) = triangular n + n + 1 := by
  unfold triangular
  rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
  change (n + 1) + (n + 1).choose 2 = (n + 1).choose 2 + n + 1
  omega

private theorem separated {m n : Nat} (h : m < n) :
    triangular m + m < triangular n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [triangular_step]
    by_cases hm : m = n
    · subst m
      omega
    · have lt : m < n := by omega
      have := ih lt
      omega

def diagonalCode (p : Nat × Nat) := triangular (p.1 + p.2) + p.1

theorem diagonalCode_bijective : Function.Bijective diagonalCode := by
  constructor
  · rintro ⟨x, y⟩ ⟨a, b⟩ h
    change triangular (x + y) + x = triangular (a + b) + a at h
    have same : x + y = a + b := by
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · have := separated lt
        omega
      · have := separated gt
        omega
    rw [same] at h
    have : x = a := by omega
    have : y = b := by omega
    congr
  · intro n
    induction n with
    | zero => exact ⟨(0, 0), rfl⟩
    | succ n ih =>
      obtain ⟨⟨x, y⟩, h⟩ := ih
      change triangular (x + y) + x = n at h
      cases y with
      | zero =>
        refine ⟨(0, x+1), ?_⟩
        simp only [diagonalCode, Nat.zero_add, Nat.add_zero, triangular_step] at *
        omega
      | succ y =>
        refine ⟨(x+1, y), ?_⟩
        change triangular (x + 1 + y) + (x + 1) = n + 1
        rw [show x + 1 + y = x + (y + 1) by omega]
        omega

#print axioms diagonalCode_bijective

end SetTheory
