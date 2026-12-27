import FormalProof.Finite

namespace R6

/-- Indicator of a subset of the vertices of the prism. -/
abbrev Selection (n : Nat) := ((Fin 6 × Fin n) × Bool) → Fin 2

def layers {n : Nat} (D : Selection n) : Assignment n :=
  fun v => (D (v,true), D (v,false))

def prismDom {n : Nat} (p : 0 < n) (D : Selection n) : Prop :=
  ∀ (r : Fin 6) (j : Fin n) (x : Bool),
    (D ((r,j),x)).val = 1 ∨ (D ((r,j),!x)).val = 1 ∨
    (D ((r,idx p (j.val+(n-1))),x)).val = 1 ∨ (D ((r,idx p (j.val+1)),x)).val = 1 ∨
    (D ((r+5,j),x)).val = 1 ∨ (D ((r+1,j),x)).val = 1

theorem prism_iff {n : Nat} (p : 0 < n) (D : Selection n) :
    prismDom p D ↔ Dominates p (layers D) := by
  have project (v : Fin 6 × Fin n) (x : Bool) : bit x (layers D v) = (D (v,x)).val := by
    cases x <;> rfl
  have sum (v : Fin 6 × Fin n) (x : Bool) :
      (D (v,x)).val + (D (v,!x)).val = size (layers D v) := by
    have e := complement x (layers D v)
    rw [project,project] at e
    exact e
  constructor
  · intro h r j emp x
    simp only [project]
    have s := sum (r,j) x
    rcases h r j x with yes | yes | rest
    · omega
    · omega
    · exact rest
  · intro h r j x
    have s := sum (r,j) x
    by_cases emp : size (layers D (r,j)) = 0
    · have t := h r j emp x
      simp only [project] at t
      exact .inr (.inr t)
    · have yes : (D ((r,j),x)).val = 1 ∨ (D ((r,j),!x)).val = 1 := by omega
      rcases yes with a | a
      · exact .inl a
      · exact .inr (.inl a)

theorem prism_classification (n : Nat) (hn : 6 ≤ n) :
    let w := 2*n + if n%3 = 0 then 0 else if n%6 = 4 then 4 else 2
    (∀ D : Selection n, prismDom (by omega) D → w ≤ finiteWeight (layers D)) ∧
    ∃ D : Selection n, prismDom (by omega) D ∧ finiteWeight (layers D) = w := by
  obtain ⟨lower,F,good,cost⟩ := torus_classification n hn
  constructor
  · intro D h
    exact lower (layers D) ((prism_iff _ D).mp h)
  · let D : Selection n := fun v => if v.2 then (F v.1).1 else (F v.1).2
    exact ⟨D, (prism_iff _ D).mpr good, cost⟩

theorem four_columns_example :
    ∃ F : Assignment 4, Dominates (by decide) F ∧ finiteWeight F = 10 := by
    have w := emptyWalk (tile 100010) (tile 003002)
    have u0 := put (tile 020200) 0 w (by decide) (by decide)
    have u1 := put (tile 001003) 1 u0 (by decide) (by decide)
    have u2 := put (tile 003002) 1 u1 (by decide) (by decide)
    have u3 := put (tile 100010) 0 u2 (by decide) (by decide)
    have base : Walk (tile 100010) (tile 003002) (tile 100010) (tile 003002) 4 2 := u3
    obtain ⟨f,h,e⟩ := closeWalk (by decide) base
    refine ⟨fun v => f v.2.val v.1, ?_⟩
    rw [← lift_iff, lift_weight (show 0 < 4 by decide), restrict_lift _ h]
    exact ⟨h,e⟩

end R6

#print axioms R6.prism_iff
#print axioms R6.prism_classification
#print axioms R6.four_columns_example
