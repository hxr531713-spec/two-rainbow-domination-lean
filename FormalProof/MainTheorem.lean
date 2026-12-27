import FormalProof.Lemmas

namespace R6

theorem phase_one (k : Nat) (hk : 1 ≤ k) : Minimum (6*k+1) (12*k+4) := by
  constructor
  · intro f h
    have lo := rainbow_lower (by omega) h
    unfold optimum at lo
    split at lo <;> omega
  · have h := closeWalk (by omega) (phase_one_walk (k-1))
    rw [show 6*(k-1)+7 = 6*k+1 by omega, show 2*(6*k+1)+2 = 12*k+4 by omega] at h
    exact h

theorem phase_two (k : Nat) (hk : 1 ≤ k) : Minimum (6*k+4) (12*k+12) := by
  rw [show 12*k+12 = 2*(6*k+4)+4 by omega]
  exact ⟨fun _ h => four_lower (by omega) (by omega) h, upper_four (by omega) (by omega)⟩

theorem main_theorem (n : Nat) (hn : 6 ≤ n) :
    Minimum n (2*n + if n%3 = 0 then 0 else if n%6 = 4 then 4 else 2) := by
  by_cases a : n%3 = 0
  · simp only [a, ite_true, Nat.add_zero]
    refine ⟨?_, upper_zero hn a⟩
    intro f h
    have q := rainbow_lower hn h
    simpa only [optimum, a, ite_true, Nat.add_zero] using q
  by_cases b : n%6 = 4
  · have hl : 10 ≤ n := by omega
    simp only [ite_eq_right a, b, ite_true]
    exact ⟨fun _ h => four_lower hl b h, upper_four hl b⟩
  simp only [ite_eq_right a, ite_eq_right b]
  by_cases c : n%3 = 2
  · refine ⟨?_, upper_two hn c⟩
    intro f h
    have q := rainbow_lower hn h
    simpa only [optimum, ite_eq_right a] using q
  · have t := phase_one (n/6) (by omega)
    rw [show 6*(n/6)+1 = n by omega, show 12*(n/6)+4 = 2*n+2 by omega] at t
    exact t

end R6

#print axioms R6.main_theorem
#print axioms R6.phase_one
#print axioms R6.phase_two
#print axioms R6.weak_lower
#print axioms R6.four_lower
#print axioms R6.boundary
#print axioms R6.budget_window
#print axioms R6.no_window
