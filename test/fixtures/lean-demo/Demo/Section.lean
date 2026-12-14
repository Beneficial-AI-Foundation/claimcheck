namespace Demo

section Pos
variable (n : Nat) (h : 0 < n)
  {m : Nat}
include h

/-- A positive number is not zero. -/
theorem pos_ne_zero : n ≠ 0 := by
  omega

def double := n + n

omit h in
theorem double_eq : double n = 2 * n := by omega
end Pos

theorem outside (k : Nat) : k = k := rfl

/-- not this one -/
theorem docd : True := trivial
/- plain comment -/
theorem undocd : True := trivial

theorem uses_double (k : Nat) : double k = k + k := rfl

end Demo
