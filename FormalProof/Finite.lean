import FormalProof.MainTheorem

namespace R6

/-- The two coordinates of a label are its two membership indicators. -/
abbrev Assignment (n : Nat) := Fin 6 × Fin n → Label

def idx {n : Nat} (p : 0 < n) (i : Nat) : Fin n := ⟨i%n, Nat.mod_lt i p⟩

def covered (p a c u v : Label) : Prop :=
  size p = 0 → ∀ x : Bool, bit x a = 1 ∨ bit x c = 1 ∨ bit x u = 1 ∨ bit x v = 1

/-- The actual four neighbours in the product of cycles, with the centre indexed by j. -/
def Dominates {n : Nat} (p : 0 < n) (F : Assignment n) : Prop :=
  ∀ (r : Fin 6) (j : Fin n), covered (F (r,j))
    (F (r,idx p (j.val+(n-1)))) (F (r,idx p (j.val+1)))
    (F (r+5,j)) (F (r+1,j))

def finiteWeight {n : Nat} (F : Assignment n) : Nat :=
  total (fun i => if hi : i < n then mass (fun r => F (r,⟨i,hi⟩)) else 0) n

def liftGrid {n : Nat} (p : 0 < n) (F : Assignment n) (i : Nat) : Col :=
  fun r => F (r,idx p i)

theorem cover_iff (p a c u v : Label) : covered p a c u v ↔ Sees p a c u v := by
  constructor
  · intro h
    by_cases e : size p = 0
    · have h1 := h e true
      have h2 := h e false
      simp [bit] at h1 h2
      unfold Sees
      omega
    · exact .inl (by omega)
  · intro h e x
    unfold Sees at h
    cases x <;> simp [bit] <;> omega

theorem triple_iff (a b c : Col) : Triple a b c ↔
    ∀ r : Fin 6, covered (b r) (a r) (c r) (b (r+5)) (b (r+1)) := by
  simp only [cover_iff]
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

theorem idx_shift {n : Nat} (p : 0 < n) (i k : Nat) :
    idx p ((idx p i).val+k) = idx p (i+k) :=
  Fin.ext (Nat.mod_add_mod i n k)

theorem idx_cycle {n : Nat} (p : 0 < n) (i : Nat) : idx p (i+n) = idx p i :=
  Fin.ext (Nat.add_mod_right i n)

theorem lift_iff {n : Nat} (p : 0 < n) (F : Assignment n) :
    Legal (liftGrid p F) n ↔ Dominates p F := by
  constructor
  · intro h r j
    have t := (triple_iff _ _ _).mp (h.2 (j.val+(n-1))) r
    have e : idx p j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    unfold liftGrid at t
    rw [show j.val+(n-1)+1 = j.val+n by omega, show j.val+(n-1)+2 = j.val+1+n by omega,
        idx_cycle, idx_cycle, e] at t
    exact t
  · intro h
    constructor
    · intro i
      unfold liftGrid
      rw [idx_cycle]
    · intro i
      apply (triple_iff _ _ _).mpr
      intro r
      have t := h r (idx p (i+1))
      rw [idx_shift, idx_shift, show i+1+(n-1) = i+n by omega, idx_cycle] at t
      exact t

theorem lift_weight {n : Nat} (p : 0 < n) (F : Assignment n) :
    finiteWeight F = weight (liftGrid p F) n := by
  apply total_ext
  intro i hi
  have e : idx p i = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  simp [hi]
  unfold liftGrid
  rw [e]

theorem restrict_lift {n : Nat} (p : 0 < n) {f : Nat → Col} (h : Legal f n) :
    liftGrid p (fun v => f v.2.val v.1) = f := by
  have period (i k : Nat) : f (i+n*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h.1, ih]
  funext i
  change f (i%n) = f i
  have t := period (i%n) (i/n)
  rw [Nat.mod_add_div] at t
  exact t.symm

theorem finite_minimum {n w : Nat} (p : 0 < n) (h : Minimum n w) :
    (∀ F : Assignment n, Dominates p F → w ≤ finiteWeight F) ∧
    ∃ F : Assignment n, Dominates p F ∧ finiteWeight F = w := by
  constructor
  · intro F d
    rw [lift_weight p]
    exact h.1 _ ((lift_iff p F).mpr d)
  · obtain ⟨f,hf,e⟩ := h.2
    refine ⟨fun v => f v.2.val v.1, ?_⟩
    rw [← lift_iff, lift_weight p, restrict_lift p hf]
    exact ⟨hf,e⟩

theorem torus_classification (n : Nat) (hn : 6 ≤ n) :
    let w := 2*n + if n%3 = 0 then 0 else if n%6 = 4 then 4 else 2
    (∀ F : Assignment n, Dominates (by omega) F → w ≤ finiteWeight F) ∧
    ∃ F : Assignment n, Dominates (by omega) F ∧ finiteWeight F = w :=
  finite_minimum (by omega) (main_theorem n hn)

end R6

#print axioms R6.torus_classification
#print axioms R6.lift_iff
#print axioms R6.restrict_lift
