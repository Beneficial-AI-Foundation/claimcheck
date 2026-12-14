import Demo.Basic

namespace Demo

/-- Stepping a counter keeps it within its cap. -/
theorem step_ok (c : Counter) (h : c.ok) : c.step.ok := by
  unfold Counter.step Counter.ok at *
  split <;> omega

theorem deep_spec (n : Nat) : deep1 n = n + 3 := by
  simp [deep1, deep2, deep3]

/-- A string may contain "--" without starting a comment. -/
theorem str_spec : "a -- b".length = 6 := rfl

theorem countdown_zero (n : Nat) : countdown n = 0 := by
  sorry

/-- The helper value is `n + 3` (nested /- comment -/ inside). -/
@[simp] theorem uses_helper (n : Nat) : (viaHelper n).val = n + 3 :=
  (viaHelper n).property

theorem A.same : True := trivial

theorem B.same : True := trivial

/-- A private theorem. -/
private theorem priv_spec (c : Counter) : c.step.cap = c.cap := by
  unfold Counter.step; split <;> rfl

end Demo
