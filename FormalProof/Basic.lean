import Std

namespace R6

abbrev Label := Fin 2 × Fin 2

abbrev Col := Fin 6 → Label

def size (x : Label) : Nat := x.1.val + x.2.val

def mass (b : Col) : Nat :=
  size (b 0) + size (b 1) + size (b 2) + size (b 3) + size (b 4) + size (b 5)

/-- An empty vertex must see both indicators among its four neighbours. -/
abbrev Sees (x l r u v : Label) : Prop :=
  0 < size x ∨
    (0 < l.1.val + r.1.val + u.1.val + v.1.val ∧
     0 < l.2.val + r.2.val + u.2.val + v.2.val)

abbrev Triple (a b c : Col) : Prop :=
  Sees (b 0) (a 0) (c 0) (b 5) (b 1) ∧
  Sees (b 1) (a 1) (c 1) (b 0) (b 2) ∧
  Sees (b 2) (a 2) (c 2) (b 1) (b 3) ∧
  Sees (b 3) (a 3) (c 3) (b 2) (b 4) ∧
  Sees (b 4) (a 4) (c 4) (b 3) (b 5) ∧
  Sees (b 5) (a 5) (c 5) (b 4) (b 0)

def total (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total s k + s k

def weight (f : Nat → Col) (n : Nat) : Nat := total (fun i => mass (f i)) n

/-- Periodic lifts encode all assignments on the quotient, with no minimal-period requirement. -/
def Legal (f : Nat → Col) (n : Nat) : Prop :=
  (∀ i, f (i+n) = f i) ∧ ∀ i, Triple (f i) (f (i+1)) (f (i+2))

def Minimum (n w : Nat) : Prop :=
  (∀ f, Legal f n → w ≤ weight f n) ∧ ∃ f, Legal f n ∧ weight f n = w

end R6
