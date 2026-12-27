import FormalProof.Finite

namespace R6

/-- A local integer cover, with a binary centre. -/
abbrev BinaryTriple (a b c : Col) : Prop :=
  Rows a b c (2 ≤ ·) ∧ ∀ r : Fin 6, size (b r) ≤ 1

def BinaryWalk (a b x y : Col) (n e : Nat) : Prop :=
  ∃ f : Nat → Col, f 0 = a ∧ f 1 = b ∧ f n = x ∧ f (n+1) = y ∧
    (∀ i, i < n → BinaryTriple (f i) (f (i+1)) (f (i+2))) ∧ weight f n = 2*n+e

theorem emptyBinaryWalk (a b : Col) : BinaryWalk a b a b 0 0 := by
  exact ⟨fun i => if i = 0 then a else b, rfl, rfl, rfl, rfl, by intro i hi; omega, rfl⟩

theorem putBinary (a : Col) (d : Nat) {b c x y : Col} {n e : Nat}
    (w : BinaryWalk b c x y n e) (ht : BinaryTriple a b c) (hm : mass a = 2+d) :
    BinaryWalk a b x y (n+1) (e+d) := by
  obtain ⟨f,hb,hc,hx,hy,h,hf⟩ := w
  let g : Nat → Col := fun i => match i with
    | 0 => a
    | j+1 => f j
  refine ⟨g, rfl, hb, hx, hy, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      change BinaryTriple a (f 0) (f 1)
      rw [hb,hc]
      exact ht
    | succ i => exact h i (by omega)
  · have hs := slide (fun i => mass (g i)) n
    change weight f n + mass a = weight g n + mass (g n) at hs
    change weight g n + mass (g n) = _
    omega

theorem closeBinaryWalk {a b : Col} {n e : Nat} (hn : 2 ≤ n) (w : BinaryWalk a b a b n e) :
    ∃ g, ((∀ i, g (i+n) = g i) ∧ ∀ i, BinaryTriple (g i) (g (i+1)) (g (i+2))) ∧ weight g n = 2*n+e := by
  obtain ⟨f,h0,h1,hx,hy,h,hf⟩ := w
  have wrap (i : Nat) (hi : i < n+2) : f (i%n) = f i := by
    by_cases hlt : i < n
    · rw [Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e0 : i = n ∨ i = n+1 := by omega
    rcases e0 with rfl | rfl
    · rw [show i-i = 0 by omega,h0,hx]
    · rw [show n+1-n = 1 by omega,h1,hy]
  refine ⟨fun i => f (i%n), ⟨?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    rw [Nat.add_mod_right]
  · intro i
    dsimp only
    have hlt := Nat.mod_lt i (show 0 < n by omega)
    rw [← Nat.mod_add_mod i n 1, ← Nat.mod_add_mod i n 2,
      wrap (i%n+1) (by omega), wrap (i%n+2) (by omega)]
    exact h _ hlt
  · rw [← hf]
    apply total_ext
    intro i hi
    dsimp only
    rw [Nat.mod_eq_of_lt hi]

theorem binary_block {n e : Nat}
    (w : BinaryWalk (tile 100100) (tile 010010) (tile 100100) (tile 010010) n e)
    (t : Nat) :
    BinaryWalk (tile 100100) (tile 010010) (tile 100100) (tile 010010) (n+3*t) e := by
  induction t with
  | zero => exact w
  | succ t ih =>
    have u0 := putBinary (tile 001001) 0 ih (by unfold BinaryTriple Rows; decide) (by decide)
    have u1 := putBinary (tile 010010) 0 u0 (by unfold BinaryTriple Rows; decide) (by decide)
    have u2 := putBinary (tile 100100) 0 u1 (by unfold BinaryTriple Rows; decide) (by decide)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact u2

theorem binary_words (n : Nat) (hn : 6 ≤ n) :
    BinaryWalk (tile 100100) (tile 010010) (tile 100100) (tile 010010) n
      (if n%3 = 0 then 0 else 2) := by
  have w := emptyBinaryWalk (tile 100100) (tile 010010)
  split
  · have q := binary_block w (n/3)
    rw [show 0+3*(n/3) = n by omega] at q
    exact q
  by_cases one : n%3=1
  ·
    have u0 := putBinary (tile 101101) 2 w (by unfold BinaryTriple Rows; decide) (by decide)
    have u1 := putBinary (tile 001001) 0 u0 (by unfold BinaryTriple Rows; decide) (by decide)
    have u2 := putBinary (tile 010010) 0 u1 (by unfold BinaryTriple Rows; decide) (by decide)
    have u3 := putBinary (tile 100100) 0 u2 (by unfold BinaryTriple Rows; decide) (by decide)
    have base : BinaryWalk (tile 100100) (tile 010010) (tile 100100) (tile 010010) 4 2 := u3
    have q := binary_block base ((n-4)/3)
    rw [show 4+3*((n-4)/3) = n by omega] at q
    exact q
  ·
    have u0 := putBinary (tile 011011) 2 w (by unfold BinaryTriple Rows; decide) (by decide)
    have u1 := putBinary (tile 100100) 0 u0 (by unfold BinaryTriple Rows; decide) (by decide)
    have u2 := putBinary (tile 001001) 0 u1 (by unfold BinaryTriple Rows; decide) (by decide)
    have u3 := putBinary (tile 010010) 0 u2 (by unfold BinaryTriple Rows; decide) (by decide)
    have u4 := putBinary (tile 100100) 0 u3 (by unfold BinaryTriple Rows; decide) (by decide)
    have base : BinaryWalk (tile 100100) (tile 010010) (tile 100100) (tile 010010) 5 2 := u4
    have q := binary_block base ((n-5)/3)
    rw [show 5+3*((n-5)/3) = n by omega] at q
    exact q

abbrev Counts (n : Nat) := Fin 6 × Fin n → Nat

/-- Cap one gives ordinary 2-domination. Cap two gives Italian domination. -/
def CountCover {n : Nat} (p : 0 < n) (cap : Nat) (U : Counts n) : Prop :=
  ∀ (r : Fin 6) (j : Fin n), U (r,j) ≤ cap ∧
    (U (r,j) = 0 → 2 ≤ U (r,idx p (j.val+(n-1))) + U (r,idx p (j.val+1)) +
      U (r+5,j) + U (r+1,j))

def countWeight {n : Nat} (p : 0 < n) (U : Counts n) : Nat :=
  total (fun i => U (0,idx p i) + U (1,idx p i) + U (2,idx p i) +
      U (3,idx p i) + U (4,idx p i) + U (5,idx p i)) n

theorem count_eq {n : Nat} {p : 0 < n} {U : Counts n} {f : Nat → Col}
    (e : ∀ i r, size (f i r) = U (r,idx p i)) : countWeight p U = weight f n := by
  unfold countWeight weight
  simp only [mass, e]

theorem rows_iff (a b c : Col) : Rows a b c (2 ≤ ·) ↔ ∀ r : Fin 6,
    2 ≤ size (a r) + 2 * size (b r) + size (c r) + size (b (r+5)) + size (b (r+1)) := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ r
    have cases6 : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases cases6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

def tag (v : Nat) : Label :=
  if v = 0 then (0,0) else if v = 1 then (1,0) else (1,1)

theorem tag_size {v : Nat} (hv : v ≤ 2) : size (tag v) = v := by
  have cases3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases cases3 with rfl | rfl | rfl <;> rfl

theorem count_lower {n cap : Nat} (hn : 6 ≤ n) {p : 0 < n} (hc : cap ≤ 2)
    (U : Counts n) (h : CountCover p cap U) : optimum n ≤ countWeight p U := by
  let f : Nat → Col := fun i r => tag (U (r,idx p i))
  have eq (i : Nat) (r : Fin 6) : size (f i r) = U (r,idx p i) := by
    have := (h r (idx p i)).1
    exact tag_size (by omega)
  rw [count_eq (p := p) (U := U) (f := f) eq]
  apply weak_lower hn
  · intro i
    unfold f
    rw [idx_cycle]
  · intro i
    apply (rows_iff _ _ _).mpr
    intro r
    simp only [eq]
    have a := (h r (idx p (i+1))).2
    rw [idx_shift,idx_shift,show i+1+(n-1) = i+n by omega,idx_cycle,
      show i+1+1 = i+2 from rfl] at a
    omega

theorem binary_solution (n : Nat) (hn : 6 ≤ n) (p : 0 < n) :
    ∃ U : Counts n, CountCover p 1 U ∧ countWeight p U = optimum n := by
  obtain ⟨f,⟨per,check⟩,wt⟩ := closeBinaryWalk (by omega) (binary_words n hn)
  let U : Counts n := fun v => size (f v.2.val v.1)
  have eq (i : Nat) (r : Fin 6) : size (f i r) = U (r,idx p i) := by
    have period (k : Nat) : f (i%n+n*k) = f (i%n) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
    have hh := period (i/n)
    rw [Nat.mod_add_div] at hh
    change size (f i r) = size (f (i%n) r)
    rw [← hh]
  refine ⟨U, ?_, ?_⟩
  · intro r j
    have step (i : Nat) : U (r,idx p (i+1)) ≤ 1 ∧
        2 ≤ U (r,idx p i) + 2*U (r,idx p (i+1)) + U (r,idx p (i+2)) +
          U (r+5,idx p (i+1)) + U (r+1,idx p (i+1)) := by
      simp only [← eq]
      exact ⟨(check i).2 r, (rows_iff _ _ _).mp (check i).1 r⟩
    have h := step (j.val+(n-1))
    have e : idx p j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [show j.val+(n-1)+1 = j.val+n by omega, show j.val+(n-1)+2 = j.val+1+n by omega,
        idx_cycle, idx_cycle, e] at h
    exact ⟨h.1, by intro hu; omega⟩
  · rw [count_eq (p := p) (U := U) (f := f) eq]
    exact wt

/-- Both cap 1 and cap 2 give the same minimum. -/
theorem italian_and_two_domination (n cap : Nat) (hn : 6 ≤ n) (hc : cap = 1 ∨ cap = 2) :
    let w := 2*n + if n%3 = 0 then 0 else 2
    (∀ U : Counts n, CountCover (by omega) cap U → w ≤ countWeight (by omega) U) ∧
    ∃ U : Counts n, CountCover (by omega) cap U ∧ countWeight (by omega) U = w := by
  refine ⟨fun U h => count_lower hn (by omega) U h, ?_⟩
  obtain ⟨U,h,e⟩ := binary_solution n hn (by omega)
  refine ⟨U,?_,e⟩
  intro r j
  obtain ⟨h1,h2⟩ := h r j
  exact ⟨by omega,h2⟩

end R6

#print axioms R6.italian_and_two_domination
#print axioms R6.count_lower
#print axioms R6.binary_solution
