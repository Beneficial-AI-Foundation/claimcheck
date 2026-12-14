/-! Fixture for claimcheck's Lean support. Never compiled; only sliced by line. -/
namespace Demo

/-- A bounded counter. -/
structure Counter where
  val : Nat
  cap : Nat
  deriving Repr

-- the cap is never exceeded
def Counter.ok (c : Counter) : Prop := c.val ≤ c.cap

def Counter.step (c : Counter) : Counter :=
  if c.val < c.cap then { c with val := c.val + 1 } else c -- saturate

def deep3 (n : Nat) : Nat := n + 3
def deep2 (n : Nat) : Nat := deep3 n /- a block
  comment -/
def deep1 (n : Nat) : Nat := deep2 n

def countdown (n : Nat) : Nat :=
  if h : n = 0 then 0 else countdown (n - 1)
termination_by n
decreasing_by
  simp_wf
  omega

theorem helper_lemma (n : Nat) : deep3 n = n + 3 := rfl

def viaHelper (n : Nat) : { m // m = n + 3 } := ⟨deep3 n, helper_lemma n⟩

end Demo
