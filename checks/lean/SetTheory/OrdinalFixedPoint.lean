import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.NormNum

open Ordinal
open scoped Ordinal

namespace SetTheory

universe u

/-- Multiplication by two fixes ω·3, which is not one of the proposed powers. -/
theorem double_fixed_outside_powers :
    (2 : Ordinal.{u}) * (ω * 3) = ω * 3 ∧ ∀ σ : Ordinal.{u}, (2 : Ordinal.{u}) ^ (ω + σ) ≠ ω * 3 := by
  have h₂ : (0 : Ordinal.{u}) < 2 := by norm_num
  have hω : (2 : Ordinal.{u}) ^ ω = ω :=
    opow_omega0 (by norm_num) (by simpa using natCast_lt_omega0 2)
  constructor
  · rw [← mul_assoc, mul_omega0 h₂ (by simpa using natCast_lt_omega0 2)]
  · intro σ hσ
    rw [opow_add, hω] at hσ
    have hthree := (isNormal_mul_right omega0_pos).strictMono.injective hσ
    by_cases hsmall : σ ≤ 1
    · have h := opow_le_opow_right h₂ hsmall
      rw [hthree, opow_one] at h
      exact (Nat.not_succ_le_self 2) (by exact_mod_cast h)
    · have hlarge : (2 : Ordinal.{u}) ≤ σ := by
        simpa only [Order.succ_eq_add_one, one_add_one_eq_two] using
          (Order.succ_le_of_lt (lt_of_not_ge hsmall))
      have h := opow_le_opow_right h₂ hlarge
      rw [hthree, show (2 : Ordinal.{u}) = 1 + 1 by norm_num, opow_add_one, opow_one] at h
      exact (show ¬ (2 * 2 : ℕ) ≤ 3 by decide) (by exact_mod_cast h)

#print axioms SetTheory.double_fixed_outside_powers
end SetTheory
