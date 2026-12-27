import FormalProof.Geometry

namespace R6

/-- All scalar hypotheses used in the window argument. -/
structure Budget (s : Nat → Nat) (n : Nat) : Prop where
  large : 10 ≤ n
  per : ∀ i, s (i+n) = s i
  need : ∀ i, 12 ≤ supply s i
  cost : total s n ≤ 2*n+3

theorem shifted {s : Nat → Nat} {n : Nat} (b : Budget s n) (j : Nat) :
    Budget (fun i => s (j+i)) n := by
  refine ⟨b.large, ?_, ?_, ?_⟩
  · intro i
    simp only [← Nat.add_assoc, b.per]
  · intro i
    simp only [supply, ← Nat.add_assoc]
    exact b.need (j+i)
  · rw [rotate_sum b.per]
    exact b.cost

theorem prefix_cap {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (lo : ∀ i, 2 ≤ s i) (j k : Nat) (hk : k ≤ n) :
    total (fun i => s (j+i)) k ≤ 2*k+3 := by
  have a := floor_sum 2 (s := fun i => s (j+i)) (fun i => lo _) hk
  have h := (shifted b j).cost
  omega

theorem short_block {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (j : Nat) (hj : s j ≤ 3 ∧ s (j+1) = 2 ∧ s (j+2) = 2 ∧
      s (j+3) = 2 ∧ s (j+4) ≤ 3 ∧ (s j ≤ 2 ∨ s (j+4) ≤ 2)) :
    ∃ i, Window s i := by
  have hn := b.large
  refine ⟨j+n-2, ?_⟩
  unfold Window Light
  rw [show j+n-2+2 = j+n by omega, show j+n-2+3 = j+1+n by omega,
      show j+n-2+4 = j+2+n by omega, show j+n-2+5 = j+3+n by omega,
      show j+n-2+6 = j+4+n by omega, b.per, b.per, b.per, b.per, b.per]
  omega

theorem heavy_window {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (lo : ∀ i, 2 ≤ s i) (j : Nat) (hj : 4 ≤ s j) :
    ∃ i, Window s i := by
  have h := prefix_cap b lo j 10 b.large
  simp only [total, Nat.add_zero] at h
  have h1 := lo (j+1)
  have h2 := lo (j+2)
  have h3 := lo (j+3)
  have h4 := lo (j+4)
  have h5 := lo (j+5)
  have h6 := lo (j+6)
  have h7 := lo (j+7)
  have h8 := lo (j+8)
  have h9 := lo (j+9)
  by_cases e : s (j+1) + s (j+2) + s (j+3) + s (j+4) = 8
  · apply short_block b (j+1)
    simp only [show j+1+1 = j+2 from rfl, show j+1+2 = j+3 from rfl,
      show j+1+3 = j+4 from rfl, show j+1+4 = j+5 from rfl]
    omega
  · apply short_block b (j+5)
    simp only [show j+5+1 = j+6 from rfl, show j+5+2 = j+7 from rfl,
      show j+5+3 = j+8 from rfl, show j+5+4 = j+9 from rfl]
    omega

theorem find_three {s : Nat → Nat} {n : Nat} (b : Budget s n) :
    ∃ j, s (j+3) + s (j+4) + s (j+5) ≤ 6 := by
  let g := fun j => s (j+3) + s (j+4) + s (j+5)
  have eq (m : Nat) : total g m = total (fun i => s (3+i)) m +
      total (fun i => s (4+i)) m + total (fun i => s (5+i)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [total, Nat.add_comm 3 m, Nat.add_comm 4 m, Nat.add_comm 5 m]
      unfold g at *
      omega
  by_cases ex : ∃ j, g j ≤ 6
  · exact ex
  have high (i : Nat) : 7 ≤ g i := by
    have hh : ¬g i ≤ 6 := fun e => ex ⟨i,e⟩
    omega
  have hh := floor_sum 7 high (n := n) (k := 0) (by omega)
  rw [eq n, rotate_sum b.per, rotate_sum b.per, rotate_sum b.per] at hh
  have := b.cost
  have := b.large
  omega

theorem medium_window {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (lo : ∀ i, 2 ≤ s i) (hi : ∀ i, s i ≤ 3) :
    ∃ i, Window s i := by
  obtain ⟨j,e⟩ := find_three b
  have hn := b.large
  have h := prefix_cap b lo j 9 (by omega)
  simp only [total, Nat.add_zero] at h
  have l0 := lo j
  have l1 := lo (j+1)
  have l2 := lo (j+2)
  have l3 := lo (j+3)
  have l4 := lo (j+4)
  have l5 := lo (j+5)
  have l6 := lo (j+6)
  have l7 := lo (j+7)
  have l8 := lo (j+8)
  have u2 := hi (j+2)
  have u6 := hi (j+6)
  refine ⟨j, ?_⟩
  unfold Window Light
  omega

theorem slack_cap {s : Nat → Nat} {n : Nat} (b : Budget s n)
    {k : Nat} (hk : k ≤ n) : total (supply s) k ≤ 12*k+18 := by
  have h := floor_sum 12 b.need hk
  rw [supply_sum b.per] at h
  have := b.cost
  omega

theorem positive {s : Nat → Nat} {n : Nat} (b : Budget s n) (j : Nat) : 1 ≤ s j := by
  have hn := b.large
  let q := fun i => s (j+n-2+i)
  have h : Budget q n := shifted b _
  have h0 := slack_cap h (k := 3) (by omega)
  have h1 := h.need 1
  simp only [total,supply] at h0 h1
  have mid : q 2 = s j := by
    unfold q
    rw [show j+n-2+2 = j+n by omega,b.per]
  change 12 ≤ q 1 + 4*q 2 + q 3 at h1
  change 0 + (q 0 + 4*q 1 + q 2) + (q 1 + 4*q 2 + q 3) + (q 2 + 4*q 3 + q 4) ≤ _ at h0
  omega

theorem separated {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (j d : Nat) (low : s j = 1) (hd : 3 ≤ d) (he : d+3 ≤ n) : 2 ≤ s (j+d) := by
  let q := fun i => s (j+n-2+i)
  have h : Budget q n := shifted b _
  have hn := b.large
  have m : q 2 = 1 := by
    unfold q
    rw [show j+n-2+2 = j+n by omega, b.per, low]
  have e : q (d+2) = s (j+d) := by
    unfold q
    rw [show j+n-2+(d+2) = j+d+n by omega,b.per]
  have block (i : Nat) (hi : q (i+2) ≤ 1) :
      total (supply q) i + 46 ≤ total (supply q) (i+3) := by
    have k := h.need (i+1)
    change 12 ≤ q (i+1) + 4*q (i+2) + q (i+3) at k
    change _ ≤ total (supply q) i + (q i + 4*q (i+1) + q (i+2)) +
      (q (i+1) + 4*q (i+2) + q (i+3)) + (q (i+2) + 4*q (i+3) + q (i+4))
    omega
  have start := block 0 (by change q 2 ≤ 1; omega)
  change total (supply q) 0 + 46 ≤ total (supply q) 3 at start
  have mid := floor_sum 12 h.need hd
  have cap := slack_cap h he
  by_cases hh : q (d+2) ≤ 1
  · have := block d hh
    omega
  · omega

theorem prefix_ten {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (h : ∀ i, 10 ≤ i → i < n → 2 ≤ s i) : total s 10 ≤ 23 := by
  have aux (k : Nat) (hk : 10 ≤ k) (hu : k ≤ n) :
      total s 10 + 2*(k-10) ≤ total s k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases p : k < 10
      · have e : k = 9 := by omega
        subst k
        change total s 10 + 2*(10-10) ≤ total s 10
        omega
      · have hh := ih (by omega) (by omega)
        have hl := h k (by omega) hu
        change _ ≤ total s k + s k
        omega
  have := aux n b.large (by omega)
  have := b.cost
  have := b.large
  omega

theorem thin_prefix {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (h0 : 2 ≤ s 0) (h2 : s 2 = 1) :
    s 5 ≤ 3 ∧ s 6 = 2 ∧ s 7 = 2 ∧ s 8 = 2 ∧ s 9 = 2 := by
  have hn := b.large
  have hi (i : Nat) (a : 5 ≤ i) (c : i < n) : 2 ≤ s i := by
    have m := separated b 2 (i-2) h2 (by omega) (by omega)
    rw [show 2+(i-2) = i by omega] at m
    exact m
  have sum := prefix_ten b (fun i u v => hi i (by omega) v)
  simp only [total] at sum
  have l5 := hi 5 (by omega) (by omega)
  have l6 := hi 6 (by omega) (by omega)
  have l7 := hi 7 (by omega) (by omega)
  have l8 := hi 8 (by omega) (by omega)
  have l9 := hi 9 (by omega) (by omega)
  have l4 := positive b 4
  have a0 : 12 ≤ s 0 + 4*s 1 + s 2 := b.need 0
  have a1 : 12 ≤ s 1 + 4*s 2 + s 3 := b.need 1
  have a3 : 12 ≤ s 3 + 4*s 4 + s 5 := b.need 3
  have a4 : 12 ≤ s 4 + 4*s 5 + s 6 := b.need 4
  by_cases low : s 4 = 1
  · have key : s 1 ≥ 3 ∧ s 5 ≥ 3 := by omega
    omega
  · omega

theorem thin_window {s : Nat → Nat} {n : Nat} (b : Budget s n)
    (j : Nat) (hj : s j = 1) : ∃ i, Window s i := by
  have hn := b.large
  have make (k : Nat) (hk : 2 ≤ s k) (hl : s (k+2) = 1) : ∃ i, Window s i := by
    obtain ⟨m,a,c,d,e⟩ := thin_prefix (shifted b k) hk hl
    exact short_block b (k+5) ⟨m,a,c,d, by change s (k+9) ≤ 3; omega,
      .inr (by change s (k+9) ≤ 2; omega)⟩
  by_cases p : 2 ≤ s (j+n-2)
  · apply make (j+n-2) p
    rw [show j+n-2+2 = j+n by omega, b.per, hj]
  · have hh := positive b (j+n-2)
    have low : s (j+n-2) = 1 := by omega
    have far : 2 ≤ s (j+n-4) := by
      by_cases v : s (j+n-4) = 1
      · have q := separated b (j+n-4) 4 v (by omega) (by omega)
        rw [show j+n-4+4 = j+n by omega, b.per, hj] at q
        omega
      · have := positive b (j+n-4)
        omega
    apply make _ far
    rw [show j+n-4+2 = j+n-2 by omega,low]

theorem budget_window {s : Nat → Nat} {n : Nat} (b : Budget s n) : ∃ i, Window s i := by
  by_cases low : ∃ j, s j = 1
  · obtain ⟨j,hj⟩ := low
    exact thin_window b j hj
  have lo (j : Nat) : 2 ≤ s j := by
    have p := positive b j
    have q : s j ≠ 1 := fun e => low ⟨_,e⟩
    omega
  by_cases high : ∃ j, 4 ≤ s j
  · obtain ⟨j,hj⟩ := high
    exact heavy_window b lo j hj
  apply medium_window b lo
  intro j
  have q : ¬4 ≤ s j := fun e => high ⟨_,e⟩
  omega

theorem four_lower {f : Nat → Col} {n : Nat} (hn : 10 ≤ n) (hm : n % 6 = 4)
    (h : Legal f n) : 2*n+4 ≤ weight f n := by
  by_cases hw : weight f n ≤ 2*n+3
  · have b : Budget (fun j => mass (f j)) n := by
      refine ⟨hn, ?_, fun j => column_bound (rowsOfTriple (h.2 j)), hw⟩
      intro j
      simp only [h.1]
    obtain ⟨i,hi⟩ := budget_window b
    exact False.elim (no_window (f := f) (n := n) ⟨hm,h,hw⟩ hi)
  · omega

theorem block_three {x y : Col} {n e : Nat}
    (w : Walk (tile 200100) (tile 010020) x y n e) (t : Nat) :
    Walk (tile 200100) (tile 010020) x y (n+3*t) e := by
  induction t with
  | zero => exact w
  | succ t ih =>
    have u0 := put (tile 002001) 0 ih (by decide) (by decide)
    have u1 := put (tile 010020) 0 u0 (by decide) (by decide)
    have u2 := put (tile 200100) 0 u1 (by decide) (by decide)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact u2

theorem upper_zero {n : Nat} (hn : 6 ≤ n) (hm : n%3 = 0) :
    ∃ f, Legal f n ∧ weight f n = 2*n := by
  have w := block_three (emptyWalk (tile 200100) (tile 010020)) (n/3)
  rw [show 0 + 3*(n/3) = n by omega] at w
  exact closeWalk (by omega) w

theorem upper_two {n : Nat} (hn : 6 ≤ n) (hm : n%3 = 2) :
    ∃ f, Legal f n ∧ weight f n = 2*n+2 := by
    have w := emptyWalk (tile 200100) (tile 010020)
    have u0 := put (tile 012021) 2 w (by decide) (by decide)
    have u1 := put (tile 200100) 0 u0 (by decide) (by decide)
    have u2 := put (tile 002001) 0 u1 (by decide) (by decide)
    have u3 := put (tile 010020) 0 u2 (by decide) (by decide)
    have u4 := put (tile 200100) 0 u3 (by decide) (by decide)
    have base : Walk (tile 200100) (tile 010020) (tile 200100) (tile 010020) 5 2 := u4
    have t := block_three base ((n-5)/3)
    rw [show 5+3*((n-5)/3) = n by omega] at t
    exact closeWalk (by omega) t

theorem block_six {x y : Col} {n e : Nat}
    (w : Walk (tile 020020) (tile 001001) x y n e) (t : Nat) :
    Walk (tile 020020) (tile 001001) x y (n+6*t) e := by
  induction t with
  | zero => exact w
  | succ t ih =>
    have u0 := put (tile 100100) 0 ih (by decide) (by decide)
    have u1 := put (tile 002002) 0 u0 (by decide) (by decide)
    have u2 := put (tile 010010) 0 u1 (by decide) (by decide)
    have u3 := put (tile 200200) 0 u2 (by decide) (by decide)
    have u4 := put (tile 001001) 0 u3 (by decide) (by decide)
    have u5 := put (tile 020020) 0 u4 (by decide) (by decide)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact u5

theorem upper_four {n : Nat} (hn : 10 ≤ n) (hm : n%6 = 4) :
    ∃ f, Legal f n ∧ weight f n = 2*n+4 := by
    have w := emptyWalk (tile 020020) (tile 001001)
    have u0 := put (tile 330110) 4 w (by decide) (by decide)
    have u1 := put (tile 200200) 0 u0 (by decide) (by decide)
    have u2 := put (tile 001001) 0 u1 (by decide) (by decide)
    have u3 := put (tile 020020) 0 u2 (by decide) (by decide)
    have base : Walk (tile 020020) (tile 001001) (tile 020020) (tile 001001) 4 4 := u3
    have t := block_six base ((n-4)/6)
    rw [show 4+6*((n-4)/6) = n by omega] at t
    exact closeWalk (by omega) t

end R6
