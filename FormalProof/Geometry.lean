import FormalProof.Basic

namespace R6

theorem point_bound {x l r u v : Label} (h : Sees x l r u v) :
    2 ≤ size l + 2 * size x + size r + size u + size v := by
  unfold Sees size at h
  unfold size
  omega

def Rows (a b c : Col) (P : Nat → Prop) : Prop :=
  P (size (a 0) + 2*size (b 0) + size (c 0) + size (b 5) + size (b 1)) ∧
  P (size (a 1) + 2*size (b 1) + size (c 1) + size (b 0) + size (b 2)) ∧
  P (size (a 2) + 2*size (b 2) + size (c 2) + size (b 1) + size (b 3)) ∧
  P (size (a 3) + 2*size (b 3) + size (c 3) + size (b 2) + size (b 4)) ∧
  P (size (a 4) + 2*size (b 4) + size (c 4) + size (b 3) + size (b 5)) ∧
  P (size (a 5) + 2*size (b 5) + size (c 5) + size (b 4) + size (b 0))

theorem rowsOfTriple {a b c : Col} (h : Triple a b c) :
    Rows a b c (2 ≤ ·) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  exact ⟨point_bound h0, point_bound h1, point_bound h2, point_bound h3,
    point_bound h4, point_bound h5⟩

theorem column_bound {a b c : Col} (h : Rows a b c (2 ≤ ·)) :
    12 ≤ mass a + 4 * mass b + mass c := by
  unfold Rows at h
  unfold mass
  omega

theorem tight {a b c : Col} (h : Rows a b c (2 ≤ ·))
    (ha : mass a = 2) (hb : mass b = 2) (hc : mass c = 2) :
    Rows a b c (· = 2) := by
  have six (i j k l m n : Nat)
      (hh : 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧ 2 ≤ l ∧ 2 ≤ m ∧ 2 ≤ n)
      (hs : i+j+k+l+m+n = 12) :
      i=2 ∧ j=2 ∧ k=2 ∧ l=2 ∧ m=2 ∧ n=2 := by
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  apply six _ _ _ _ _ _ h
  have hh : mass a + 4 * mass b + mass c = 12 := by rw [ha,hb,hc]
  rw [← hh]
  unfold mass
  omega

def pairMass (r : Fin 3) (b : Col) : Nat :=
  if r.val = 0 then size (b 0) + size (b 3)
  else if r.val = 1 then size (b 1) + size (b 4)
  else size (b 2) + size (b 5)

theorem pair_bound {a b c : Col} (h : Rows a b c (2 ≤ ·)) (hb : mass b = 2)
    (r : Fin 3) : 2 ≤ pairMass r a + pairMass r b + pairMass r c ∧
    pairMass r a + pairMass r b + pairMass r c + 2 ≤ mass a + mass c := by
  unfold Rows at h
  unfold mass at *
  unfold pairMass
  split
  · constructor <;> omega
  · split <;> constructor <;> omega

theorem antipodal {a b c d e : Col}
    (hL : Rows a b c (· = 2)) (hC : Rows b c d (· = 2))
    (hR : Rows c d e (· = 2)) (hc : mass c = 2) :
    ∃ r : Fin 3, pairMass r c = 2 := by
  obtain ⟨l0,l1,l2,l3,l4,l5⟩ := hL
  obtain ⟨m0,m1,m2,m3,m4,m5⟩ := hC
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := hR
  unfold mass at hc
  have t0 : 1 ≤ size (c 5) + size (c 0) + size (c 1) := by
    clear l1 l2 l3 l4 l5 m2 m3 m4 r1 r2 r3 r4 r5
    omega
  have t1 : 1 ≤ size (c 0) + size (c 1) + size (c 2) := by
    clear l0 l2 l3 l4 l5 m3 m4 m5 r0 r2 r3 r4 r5
    omega
  have t2 : 1 ≤ size (c 1) + size (c 2) + size (c 3) := by
    clear l0 l1 l3 l4 l5 m0 m4 m5 r0 r1 r3 r4 r5
    omega
  have t3 : 1 ≤ size (c 2) + size (c 3) + size (c 4) := by
    clear l0 l1 l2 l4 l5 m0 m1 m5 r0 r1 r2 r4 r5
    omega
  have t4 : 1 ≤ size (c 3) + size (c 4) + size (c 5) := by
    clear l0 l1 l2 l3 l5 m0 m1 m2 r0 r1 r2 r3 r5
    omega
  have t5 : 1 ≤ size (c 4) + size (c 5) + size (c 0) := by
    clear l0 l1 l2 l3 l4 m1 m2 m3 r0 r1 r2 r3 r4
    omega
  clear l0 l1 l2 l3 l4 l5 m0 m1 m2 m3 m4 m5 r0 r1 r2 r3 r4 r5
  by_cases h0 : size (c 0) = 1
  · refine ⟨0, ?_⟩
    change size (c 0) + size (c 3) = 2
    omega
  by_cases h1 : size (c 1) = 1
  · refine ⟨1, ?_⟩
    change size (c 1) + size (c 4) = 2
    omega
  refine ⟨2, ?_⟩
  change size (c 2) + size (c 5) = 2
  omega

theorem slide (s : Nat → Nat) (n : Nat) :
    total (fun i => s (i+1)) n + s 0 = total s n + s n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; omega

theorem rotate_sum {s : Nat → Nat} {n : Nat} (p : ∀ i, s (i+n) = s i) (j : Nat) :
    total (fun i => s (j+i)) n = total s n := by
  induction j with
  | zero => simp only [Nat.zero_add]
  | succ j ih =>
    have h := slide (fun i => s (j+i)) n
    simp only [p j, Nat.add_zero, ← Nat.add_assoc] at h
    have he : (fun i => s (j+1+i)) = (fun i => s (j+i+1)) := by
      funext i
      rw [show j+1+i = j+i+1 by omega]
    rw [he]
    omega

theorem floor_sum {s : Nat → Nat} (b : Nat) (h : ∀ i, b ≤ s i)
    {k n : Nat} (hk : k ≤ n) : total s k + b*(n-k) ≤ total s n := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    by_cases e : k = n+1
    · subst k; simp
    have h1 := ih (by omega)
    rw [show n+1-k = (n-k)+1 by omega, Nat.mul_succ, total]
    have := h n
    omega

def supply (s : Nat → Nat) (i : Nat) : Nat := s i + 4*s (i+1) + s (i+2)

theorem supply_sum {s : Nat → Nat} {n : Nat} (p : ∀ i, s (i+n) = s i) :
    total (supply s) n = 6 * total s n := by
  have eq (m : Nat) : total (supply s) m = total s m +
      4 * total (fun i => s (1+i)) m + total (fun i => s (2+i)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [total, Nat.add_comm 1 m, Nat.add_comm 2 m]
      unfold supply at *
      omega
  rw [eq, rotate_sum p 1, rotate_sum p 2]
  omega

theorem baseline {s : Nat → Nat} {n : Nat} (p : ∀ i, s (i+n) = s i)
    (h : ∀ i, 12 ≤ supply s i) : 2*n ≤ total s n := by
  have hh := floor_sum 12 h (k := 0) (n := n) (by omega)
  rw [supply_sum p] at hh
  omega

theorem no_thin {s : Nat → Nat} {n : Nat} (hn : 6 ≤ n)
    (p : ∀ i, s (i+n) = s i) (h : ∀ i, 12 ≤ supply s i)
    (hw : total s n ≤ 2*n+1) (i : Nat) : 2 ≤ s i := by
  have ps (j : Nat) : supply s (j+n) = supply s j := by
    unfold supply
    rw [show j+n+1 = j+1+n by omega, show j+n+2 = j+2+n by omega, p, p, p]
  have localBound (j : Nat) : 2 ≤ s (j+2) := by
    have hh := floor_sum 12 (s := fun k => supply s (j+k)) (fun k => h (j+k))
      (k := 3) (n := n) (by omega)
    rw [rotate_sum ps j, supply_sum p] at hh
    have mid := h (j+1)
    simp only [total, supply, Nat.add_zero, Nat.add_assoc, show 1+1 = (2 : Nat) from rfl,
      show 2+1 = (3 : Nat) from rfl] at hh mid
    omega
  have e := localBound (i+n-2)
  rw [show i+n-2+2 = i+n by omega, p] at e
  exact e

theorem normal_run {s : Nat → Nat} {n : Nat} (hn : 6 ≤ n)
    (p : ∀ i, s (i+n) = s i) (h : ∀ i, 12 ≤ supply s i)
    (hw : total s n ≤ 2*n+1) :
    ∃ j, s j ≤ 3 ∧ ∀ i, 1 ≤ i → i < n → s (j+i) = 2 := by
  have lo := no_thin hn p h hw
  by_cases ex : ∃ j, 3 ≤ s j
  · obtain ⟨j,hj⟩ := ex
    have bound (k : Nat) (hk : k ≤ n) :
        total (fun i => s (j+i)) k + 2*(n-k) ≤ 2*n+1 := by
      have a := floor_sum 2 (s := fun i => s (j+i)) (fun i => lo (j+i)) hk
      rw [rotate_sum p] at a
      omega
    have heavy := bound 1 (by omega)
    simp only [total, Nat.add_zero] at heavy
    refine ⟨j, by omega, ?_⟩
    intro i hi hin
    have eq (k : Nat) (hk : 1 ≤ k) : 2*k+1 ≤ total (fun u => s (j+u)) k := by
      have a := floor_sum 2 (s := fun u => s (j+u)) (fun u => lo (j+u)) hk
      simp only [total, Nat.add_zero] at a
      omega
    have left := eq i hi
    have right := bound (i+1) hin
    rw [total] at right
    have := lo (j+i)
    omega
  · refine ⟨0, ?_, ?_⟩
    · have h0 : ¬ 3 ≤ s 0 := fun h2 => ex ⟨_,h2⟩
      omega
    · intro i _ _
      have h0 := lo (0+i)
      have h1 : ¬ 3 ≤ s (0+i) := fun h2 => ex ⟨_,h2⟩
      omega

theorem end_obstruction {n : Nat} (hn : 6 ≤ n) (q : Nat → Nat)
    (q3 : q 3 = 2) (left : 2 ≤ q 0 + q 1 + q 2)
    (right : q (n-2) + q (n-1) + q 0 ≤ 3)
    (step : ∀ i, 1 ≤ i → i+2 < n → q i + q (i+1) + q (i+2) = 2) :
    n % 3 = 0 := by
  have start := step 1 (by omega) (by omega)
  change q 1 + q 2 + q 3 = 2 at start
  have seq (j : Nat) (hj : j+2 < n) :
      q (j+1) = (if (j+1)%3 = 0 then 2 else 0) ∧
      q (j+2) = (if (j+2)%3 = 0 then 2 else 0) := by
    induction j with
    | zero =>
      change q 1 = 0 ∧ q 2 = 0
      omega
    | succ j ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have h := step (j+1) (by omega) hj
      refine ⟨hb, ?_⟩
      change q (j+1) + q (j+2) + q (j+3) = 2 at h
      change q (j+3) = (if (j+3)%3 = 0 then 2 else 0)
      split at ha <;> split at hb <;> split <;> omega
  obtain ⟨ha,hb⟩ := seq (n-3) (by omega)
  rw [show n-3+1 = n-2 by omega] at ha
  rw [show n-3+2 = n-1 by omega] at hb
  split at ha <;> split at hb <;> omega

theorem strip {f : Nat → Col} {n : Nat} (hn : 6 ≤ n)
    (p : f n = f 0) (h : ∀ i, Rows (f i) (f (i+1)) (f (i+2)) (2 ≤ ·))
    (h0 : mass (f 0) ≤ 3) (hnorm : ∀ i, 1 ≤ i → i < n → mass (f i) = 2) :
    n % 3 = 0 := by
  have eq (i : Nat) (hi : 1 ≤ i) (hi' : i+2 < n) :=
    tight (h i) (hnorm i hi (by omega)) (hnorm (i+1) (by omega) (by omega))
      (hnorm (i+2) (by omega) hi')
  obtain ⟨r,hr⟩ := antipodal (eq 1 (by omega) (by omega))
    (eq 2 (by omega) (by omega)) (eq 3 (by omega) (by omega))
    (hnorm 3 (by omega) (by omega))
  apply end_obstruction hn (fun i => pairMass r (f i)) hr
  · exact (pair_bound (h 0) (hnorm 1 (by omega) (by omega)) r).1
  · have hr' := h (n-2)
    rw [show n-2+1 = n-1 by omega, show n-2+2 = n by omega, p] at hr'
    have hb := (pair_bound hr' (hnorm (n-1) (by omega) (by omega)) r).2
    have := hnorm (n-2) (by omega) (by omega)
    omega
  · intro i hi hi'
    obtain ⟨a,b⟩ := pair_bound (h i) (hnorm (i+1) (by omega) (by omega)) r
    rw [hnorm i hi (by omega), hnorm (i+2) (by omega) hi'] at b
    omega

def optimum (n : Nat) : Nat := 2*n + if n % 3 = 0 then 0 else 2

/-- This bound even allows any supply of two units, without distinguishing colours. -/
theorem weak_lower {f : Nat → Col} {n : Nat} (hn : 6 ≤ n)
    (p : ∀ i, f (i+n) = f i)
    (h : ∀ i, Rows (f i) (f (i+1)) (f (i+2)) (2 ≤ ·)) :
    optimum n ≤ weight f n := by
  have ps (i : Nat) : mass (f (i+n)) = mass (f i) := by rw [p]
  have hs (i : Nat) : 12 ≤ supply (fun j => mass (f j)) i := column_bound (h i)
  unfold optimum weight
  split
  · exact baseline ps hs
  · rename_i hmod
    by_cases he : total (fun i => mass (f i)) n ≤ 2*n+1
    · obtain ⟨j,hj,rest⟩ := normal_run hn ps hs he
      exfalso
      apply hmod
      apply strip (f := fun i => f (j+i)) hn (p j) _ hj rest
      intro i
      simp only [← Nat.add_assoc]
      exact h (j+i)
    · omega

theorem rainbow_lower {f : Nat → Col} {n : Nat} (hn : 6 ≤ n)
    (h : Legal f n) : optimum n ≤ weight f n :=
  weak_lower hn h.1 (fun i => rowsOfTriple (h.2 i))

/-- A strip with two specified columns at each end. The last two are outside the cost. -/
def Walk (a b x y : Col) (n e : Nat) : Prop :=
  ∃ f : Nat → Col, f 0 = a ∧ f 1 = b ∧ f n = x ∧ f (n+1) = y ∧
    (∀ i, i < n → Triple (f i) (f (i+1)) (f (i+2))) ∧ weight f n = 2*n+e

theorem emptyWalk (a b : Col) : Walk a b a b 0 0 := by
  exact ⟨fun i => if i = 0 then a else b, rfl, rfl, rfl, rfl, by intro i hi; omega, rfl⟩

theorem put (a : Col) (d : Nat) {b c x y : Col} {n e : Nat}
    (w : Walk b c x y n e) (ht : Triple a b c) (hm : mass a = 2+d) :
    Walk a b x y (n+1) (e+d) := by
  obtain ⟨f,hb,hc,hx,hy,h,hf⟩ := w
  let g : Nat → Col := fun i => match i with
    | 0 => a
    | j+1 => f j
  refine ⟨g, rfl, hb, hx, hy, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
      change Triple a (f 0) (f 1)
      rw [hb,hc]
      exact ht
    | succ i => exact h i (by omega)
  · have hs := slide (fun i => mass (g i)) n
    change weight f n + mass a = weight g n + mass (g n) at hs
    change weight g n + mass (g n) = _
    omega

theorem total_ext {s t : Nat → Nat} {n : Nat} (h : ∀ i, i < n → s i = t i) :
    total s n = total t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem closeWalk {a b : Col} {n e : Nat} (hn : 2 ≤ n) (w : Walk a b a b n e) :
    ∃ g, Legal g n ∧ weight g n = 2*n+e := by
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

/-- Decimal row codes, padded to six digits at the left. -/
def tile (t : Nat) (r : Fin 6) : Label :=
  let d := (t / 10^(5-r.val)) % 10
  if d = 1 then (1,0) else if d = 2 then (0,1) else if d = 3 then (1,1) else (0,0)

theorem phase_one_loop (t : Nat) :
    Walk (tile 200200) (tile 001001) (tile 020020) (tile 100120) (6*t+2) 0 := by
  induction t with
  | zero =>
    have w := emptyWalk (tile 020020) (tile 100120)
    have u0 := put (tile 001001) 0 w (by decide) (by decide)
    have u1 := put (tile 200200) 0 u0 (by decide) (by decide)
    exact u1
  | succ t w =>
    have u0 := put (tile 010010) 0 w (by decide) (by decide)
    have u1 := put (tile 002002) 0 u0 (by decide) (by decide)
    have u2 := put (tile 100100) 0 u1 (by decide) (by decide)
    have u3 := put (tile 020020) 0 u2 (by decide) (by decide)
    have u4 := put (tile 001001) 0 u3 (by decide) (by decide)
    have u5 := put (tile 200200) 0 u4 (by decide) (by decide)
    rw [Nat.mul_succ]
    exact u5

theorem phase_one_walk (t : Nat) :
    Walk (tile 020020) (tile 100120) (tile 020020) (tile 100120) (6*t+7) 2 := by
    have w := phase_one_loop t
    have u0 := put (tile 010010) 0 w (by decide) (by decide)
    have u1 := put (tile 002002) 0 u0 (by decide) (by decide)
    have u2 := put (tile 102100) 1 u1 (by decide) (by decide)
    have u3 := put (tile 100120) 1 u2 (by decide) (by decide)
    have u4 := put (tile 020020) 0 u3 (by decide) (by decide)
    exact u4

def bit (x : Bool) (p : Label) : Nat := if x then p.1.val else p.2.val

theorem complement (x : Bool) (p : Label) : bit x p + bit (!x) p = size p := by
  cases x <;> simp [bit, size, Nat.add_comm]

theorem demand {p a c u v : Label} (h : Sees p a c u v) (x : Bool) :
    1 ≤ size p + bit x a + bit x c + bit x u + bit x v := by
  unfold Sees at h
  cases x <;> simp [bit] <;> omega

def line (x y : Bool) (i : Nat) (a : Col) : Nat :=
  match i % 6 with
  | 0 => bit (!x) (a 1) + bit (!y) (a 4)
  | 1 => bit x (a 2) + bit y (a 5)
  | 2 => bit (!x) (a 3) + bit (!y) (a 0)
  | 3 => bit x (a 4) + bit y (a 1)
  | 4 => bit (!x) (a 5) + bit (!y) (a 2)
  | _ => bit x (a 0) + bit y (a 3)

theorem accounting {a b c : Col} (h : Triple a b c) (x y : Bool) (i : Nat) :
    2 + line x y i b + line x y (i+2) b ≤
      mass b + line x y (i+1) a + line x y (i+1) c := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have phases : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  unfold line mass
  rcases phases with h | h | h | h | h | h
  · simp only [h, show (i+1)%6 = 1 by omega, show (i+2)%6 = 2 by omega]
    have ha := demand h2 (x)
    have hc := demand h5 (y)
    have c1 := complement x (b 1)
    have c2 := complement x (b 3)
    have c3 := complement y (b 4)
    have c4 := complement y (b 0)
    clear h0 h1 h2 h3 h4 h5
    omega
  · simp only [h, show (i+1)%6 = 2 by omega, show (i+2)%6 = 3 by omega]
    have ha := demand h3 (!x)
    have hc := demand h0 (!y)
    have c1 := complement x (b 2)
    have c2 := complement x (b 4)
    have c3 := complement y (b 5)
    have c4 := complement y (b 1)
    clear h0 h1 h2 h3 h4 h5
    omega
  · simp only [h, show (i+1)%6 = 3 by omega, show (i+2)%6 = 4 by omega]
    have ha := demand h4 (x)
    have hc := demand h1 (y)
    have c1 := complement x (b 3)
    have c2 := complement x (b 5)
    have c3 := complement y (b 0)
    have c4 := complement y (b 2)
    clear h0 h1 h2 h3 h4 h5
    omega
  · simp only [h, show (i+1)%6 = 4 by omega, show (i+2)%6 = 5 by omega]
    have ha := demand h5 (!x)
    have hc := demand h2 (!y)
    have c1 := complement x (b 4)
    have c2 := complement x (b 0)
    have c3 := complement y (b 1)
    have c4 := complement y (b 3)
    clear h0 h1 h2 h3 h4 h5
    omega
  · simp only [h, show (i+1)%6 = 5 by omega, show (i+2)%6 = 0 by omega]
    have ha := demand h0 (x)
    have hc := demand h3 (y)
    have c1 := complement x (b 5)
    have c2 := complement x (b 1)
    have c3 := complement y (b 2)
    have c4 := complement y (b 4)
    clear h0 h1 h2 h3 h4 h5
    omega
  · simp only [h, show (i+1)%6 = 0 by omega, show (i+2)%6 = 1 by omega]
    have ha := demand h1 (!x)
    have hc := demand h4 (!y)
    have c1 := complement x (b 0)
    have c2 := complement x (b 2)
    have c3 := complement y (b 3)
    have c4 := complement y (b 5)
    clear h0 h1 h2 h3 h4 h5
    omega

theorem telescope {f : Nat → Col}
    (h : ∀ i, Triple (f i) (f (i+1)) (f (i+2))) (x y : Bool) (n : Nat) :
    2*n + line x y 0 (f 1) + line x y (n+1) (f n) ≤
    total (fun i => mass (f (i+1))) n + line x y 1 (f 0) + line x y n (f (n+1)) := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    have hh := accounting (h n) x y n
    rw [total]
    rw [show n.succ+1 = n+2 from rfl]
    omega

def Small (f : Nat → Col) (n : Nat) : Prop :=
  n % 6 = 4 ∧ Legal f n ∧ weight f n ≤ 2*n+3

theorem boundary {f : Nat → Col} {n : Nat} (h : Small f n) (j : Nat) (x y : Bool) :
    bit x (f j 0) + bit y (f j 3) + bit (!x) (f (j+1) 1) + bit (!y) (f (j+1) 4) ≤
    3 + bit x (f j 2) + bit y (f j 5) + bit (!x) (f (j+1) 5) + bit (!y) (f (j+1) 2) := by
  obtain ⟨hn,⟨p,t⟩,hw⟩ := h
  have tr (i : Nat) : Triple (f (j+i)) (f (j+(i+1))) (f (j+(i+2))) := by
    simp only [← Nat.add_assoc]
    exact t _
  have a := telescope (f := fun i => f (j+i)) tr x y n
  have ps (i : Nat) : mass (f (i+n)) = mass (f i) := by rw [p]
  have te : total (fun i => mass (f (j+(i+1)))) n = weight f n := by
    have eq : (fun i => mass (f (j+(i+1)))) = (fun i => mass (f (j+1+i))) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [eq]
    exact rotate_sum (s := fun i => mass (f i)) (n := n) ps (j+1)
  rw [te, show j+(n+1) = j+1+n by omega, p, p] at a
  simp only [line, hn, show (n+1)%6 = 5 by omega, Nat.add_zero] at a
  omega

theorem forced_bits {p a c u v : Label} (h : Sees p a c u v)
    (hp : size p = 0) (ha : size a = 0) (hu : size u = 1) (hv : size v = 0) :
    ∃ x, bit x u = 1 ∧ bit (!x) c = 1 := by
  unfold Sees at h
  unfold size at *
  by_cases red : u.1.val = 1
  · refine ⟨true, red, ?_⟩
    change c.2.val = 1
    omega
  · refine ⟨false, ?_, ?_⟩
    · change u.2.val = 1
      omega
    · change c.1.val = 1
      omega

theorem empty_bit {a : Label} (ha : size a = 0) (x : Bool) : bit x a = 0 := by
  have := complement x a
  omega

theorem aligned {f : Nat → Col} {n : Nat} (h : Small f n) (i : Nat)
    (ha : mass (f i) = 2) (hb : mass (f (i+1)) = 2) (hc : mass (f (i+2)) = 2)
    (b0 : size (f (i+1) 0) = 1) (b3 : size (f (i+1) 3) = 1)
    (c1 : size (f (i+2) 1) = 1) (c4 : size (f (i+2) 4) = 1) : False := by
  have ht := h.2.1.2 i
  obtain ⟨_,r1,_,_,r4,_⟩ := tight (rowsOfTriple ht) ha hb hc
  obtain ⟨_,t1,_,_,t4,_⟩ := ht
  unfold mass at hb hc
  obtain ⟨x,hx,kx⟩ := forced_bits t1 (by omega) (by omega) b0 (by omega)
  obtain ⟨y,hy,ky⟩ := forced_bits t4 (by omega) (by omega) b3 (by omega)
  have q := boundary h (i+1) x y
  rw [show i+1+1 = i+2 from rfl, hx, hy, kx, ky,
     empty_bit (a := f (i+1) 2) (by omega), empty_bit (a := f (i+1) 5) (by omega),
     empty_bit (a := f (i+2) 5) (by omega), empty_bit (a := f (i+2) 2) (by omega)] at q
  omega

theorem small_relabel {f : Nat → Col} {n : Nat} (h : Small f n) (g : Col → Col)
    (m : ∀ a, mass (g a) = mass a)
    (t : ∀ a b c, Triple a b c → Triple (g a) (g b) (g c)) :
    Small (fun i => g (f i)) n := by
  refine ⟨h.1, ⟨?_, fun i => t _ _ _ (h.2.1.2 i)⟩, ?_⟩
  · intro i
    simp only [h.2.1.1]
  · unfold weight
    simp only [m]
    exact h.2.2

def turn (a : Col) : Col := fun i => a (i+1)

theorem turn_mass (a : Col) : mass (turn a) = mass a := by
  change size (a 1) + size (a 2) + size (a 3) + size (a 4) + size (a 5) + size (a 0) = _
  unfold mass
  omega

theorem turn_small {f : Nat → Col} {n : Nat} (h : Small f n) :
    Small (fun i => turn (f i)) n := by
  apply small_relabel h turn turn_mass
  intro a b c hh
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := hh
  exact ⟨t1,t2,t3,t4,t5,t0⟩

def mirror (a : Col) : Col := fun i => a (0-i)

theorem mirror_mass (a : Col) : mass (mirror a) = mass a := by
  change size (a 0) + size (a 5) + size (a 4) + size (a 3) + size (a 2) + size (a 1) = _
  unfold mass
  omega

theorem mirror_small {f : Nat → Col} {n : Nat} (h : Small f n) :
    Small (fun i => mirror (f i)) n := by
  have swap {p x y u v : Label} (q : Sees p x y u v) : Sees p x y v u := by
    unfold Sees at *
    omega
  apply small_relabel h mirror mirror_mass
  intro a b c hh
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := hh
  exact ⟨swap t0,swap t5,swap t4,swap t3,swap t2,swap t1⟩

def Spaced (b : Col) : Prop :=
  size (b 0) + size (b 1) ≤ 1 ∧ size (b 1) + size (b 2) ≤ 1 ∧
  size (b 2) + size (b 3) ≤ 1 ∧ size (b 3) + size (b 4) ≤ 1 ∧
  size (b 4) + size (b 5) ≤ 1 ∧ size (b 5) + size (b 0) ≤ 1

theorem spaced {a b c : Col} (h : Rows a b c (2 ≤ ·))
    (hm : mass b = 2) (hh : mass a + mass c ≤ 5) : Spaced b := by
  have aux (u v w x y z : Nat)
      (p : 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ w ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z)
      (q : u+v+w+x+y+z ≤ 13) :
      u+v ≤ 5 ∧ v+w ≤ 5 ∧ w+x ≤ 5 ∧ x+y ≤ 5 ∧ y+z ≤ 5 ∧ z+u ≤ 5 :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have e : mass a + 4*mass b + mass c ≤ 13 := by omega
  have k := aux _ _ _ _ _ _ h (by
    have t : ∀ i, i = mass a + 4*mass b + mass c → i ≤ 13 := by intro i hi; omega
    apply t
    clear h hm hh e
    unfold mass
    omega)
  obtain ⟨k0,k1,k2,k3,k4,k5⟩ := k
  clear h hm hh e
  unfold Spaced
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem center_pair {a b c : Col} (h : Rows a b c (· = 2))
    (ha : Spaced a) (hc : Spaced c) (hb : mass b = 2) :
    (size (b 0) = 1 ∧ size (b 3) = 1) ∨
    (size (b 1) = 1 ∧ size (b 4) = 1) ∨ (size (b 2) = 1 ∧ size (b 5) = 1) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := ha
  obtain ⟨c0,c1,c2,c3,c4,c5⟩ := hc
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := h
  unfold mass at hb
  have t0 : 2 ≤ size (b 5) + 3*size (b 0) + 3*size (b 1) + size (b 2) := by
    clear a1 a2 a3 a4 a5 c1 c2 c3 c4 c5 r2 r3 r4 r5
    omega
  have t1 : 2 ≤ size (b 0) + 3*size (b 1) + 3*size (b 2) + size (b 3) := by
    clear a0 a2 a3 a4 a5 c0 c2 c3 c4 c5 r0 r3 r4 r5
    omega
  have t2 : 2 ≤ size (b 1) + 3*size (b 2) + 3*size (b 3) + size (b 4) := by
    clear a0 a1 a3 a4 a5 c0 c1 c3 c4 c5 r0 r1 r4 r5
    omega
  have t3 : 2 ≤ size (b 2) + 3*size (b 3) + 3*size (b 4) + size (b 5) := by
    clear a0 a1 a2 a4 a5 c0 c1 c2 c4 c5 r0 r1 r2 r5
    omega
  have t4 : 2 ≤ size (b 3) + 3*size (b 4) + 3*size (b 5) + size (b 0) := by
    clear a0 a1 a2 a3 a5 c0 c1 c2 c3 c5 r0 r1 r2 r3
    omega
  have t5 : 2 ≤ size (b 4) + 3*size (b 5) + 3*size (b 0) + size (b 1) := by
    clear a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 r1 r2 r3 r4
    omega
  have p0 : size (b 0) ≤ 1 := by omega
  have p1 : size (b 1) ≤ 1 := by omega
  have p2 : size (b 2) ≤ 1 := by omega
  have p3 : size (b 3) ≤ 1 := by omega
  have p4 : size (b 4) ≤ 1 := by omega
  have p5 : size (b 5) ≤ 1 := by omega
  clear a0 a1 a2 a3 a4 a5 c0 c1 c2 c3 c4 c5 r0 r1 r2 r3 r4 r5
  have v0 : 1 ≤ size (b 0) + size (b 1) + size (b 2) := by omega
  have v1 : 1 ≤ size (b 1) + size (b 2) + size (b 3) := by omega
  have v2 : 1 ≤ size (b 2) + size (b 3) + size (b 4) := by omega
  have v3 : 1 ≤ size (b 3) + size (b 4) + size (b 5) := by omega
  have v4 : 1 ≤ size (b 4) + size (b 5) + size (b 0) := by omega
  have v5 : 1 ≤ size (b 5) + size (b 0) + size (b 1) := by omega
  clear t0 t1 t2 t3 t4 t5
  omega

def Light (m y z : Nat) : Prop := m ≤ 2 ∨ (y = 2 ∧ z = 2)

theorem side_cost {b a m y z : Col}
    (ha : Rows b a m (2 ≤ ·)) (hm : Rows a m y (2 ≤ ·)) (hy : Rows m y z (2 ≤ ·))
    (b0 : size (b 0) = 1) (b3 : size (b 3) = 1) (hb : mass b = 2)
    (wa : mass a = 2) (wm : mass m ≤ 3)
    (bad : (size (a 1) = 1 ∧ size (a 5) = 1) ∨ (size (a 2) = 1 ∧ size (a 4) = 1)) :
    ¬ Light (mass m) (mass y) (mass z) := by
  intro light
  have forced : mass m = 3 ∧ (2 ≤ size (y 0) ∨ 2 ≤ size (y 3)) := by
    obtain ⟨a0,a1,a2,a3,a4,a5⟩ := ha
    obtain ⟨m0,_,_,m3,_,_⟩ := hm
    unfold mass at hb wa wm ⊢
    rcases bad with ⟨p,q⟩ | ⟨p,q⟩
    · clear a0 a1 a5 m3
      have e2 : 1 ≤ size (m 2) := by omega
      have e3 : 1 ≤ size (m 3) := by omega
      have e4 : 1 ≤ size (m 4) := by omega
      exact ⟨by omega, .inl (by omega)⟩
    · clear a2 a3 a4 m0
      have e0 : 1 ≤ size (m 0) := by omega
      have e1 : 1 ≤ size (m 1) := by omega
      have e5 : 1 ≤ size (m 5) := by omega
      exact ⟨by omega, .inr (by omega)⟩
  rcases light with low | ⟨ey,ez⟩
  · omega
  · have sp := spaced hy ey (by omega)
    unfold Spaced at sp
    omega

theorem reverse_rows {a b c : Col} (h : Rows a b c (2 ≤ ·)) :
    Rows c b a (2 ≤ ·) := by
  unfold Rows at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

def Window (s : Nat → Nat) (i : Nat) : Prop :=
  s (i+3) = 2 ∧ s (i+4) = 2 ∧ s (i+5) = 2 ∧ s (i+2) ≤ 3 ∧ s (i+6) ≤ 3 ∧
  (Light (s (i+2)) (s (i+1)) (s i) ∨ Light (s (i+6)) (s (i+7)) (s (i+8)))

theorem partition {a b c : Col} (h : Rows a b c (· = 2))
    (hb : mass b = 2) (hc : mass c = 2) (sc : Spaced c)
    (b0 : size (b 0) = 1) (b3 : size (b 3) = 1) :
    (size (c 1) = 1 ∧ size (c 4) = 1) ∨ (size (c 5) = 1 ∧ size (c 2) = 1) ∨
      (((size (a 1) = 1 ∧ size (a 5) = 1) ∨ (size (a 2) = 1 ∧ size (a 4) = 1)) ∧
       ((size (c 1) = 1 ∧ size (c 5) = 1) ∨ (size (c 2) = 1 ∧ size (c 4) = 1))) := by
  unfold Rows at h
  unfold Spaced at sc
  unfold mass at hb hc
  have first : size (c 1) + size (c 2) = 1 := by omega
  have second : size (c 4) + size (c 5) = 1 := by omega
  by_cases p : size (c 1) = 1
  · by_cases q : size (c 4) = 1
    · exact .inl ⟨p,q⟩
    · exact .inr (.inr ⟨.inr ⟨by omega, by omega⟩, .inl ⟨p, by omega⟩⟩)
  · by_cases q : size (c 5) = 1
    · exact .inr (.inl ⟨q,by omega⟩)
    · exact .inr (.inr ⟨.inl ⟨by omega, by omega⟩, .inr ⟨by omega, by omega⟩⟩)

theorem normalized_window {f : Nat → Col} {n i : Nat} (h : Small f n)
    (w : Window (fun j => mass (f j)) i)
    (b0 : size (f (i+4) 0) = 1) (b3 : size (f (i+4) 3) = 1) : False := by
  obtain ⟨ha,hb,hc,hl,hr,side⟩ := w
  dsimp only at ha hb hc hl hr
  have rows := fun j => rowsOfTriple (h.2.1.2 j)
  have eq := tight (rows (i+3)) ha hb hc
  have sc := spaced (rows (i+4)) hc (by
    change mass (f (i+4)) + mass (f (i+6)) ≤ 5
    omega)
  rcases partition eq hb hc sc b0 b3 with ⟨p,q⟩ | ⟨p,q⟩ | ⟨a,c⟩
  · exact aligned h (i+3) ha hb hc b0 b3 p q
  · exact aligned (mirror_small h) (i+3)
      (by rw [mirror_mass]; exact ha) (by rw [mirror_mass]; exact hb)
      (by rw [mirror_mass]; exact hc) b0 b3 p q
  · rcases side with l | r
    · exact side_cost (reverse_rows (rows (i+2))) (reverse_rows (rows (i+1)))
        (reverse_rows (rows i)) b0 b3 hb ha hl a l
    · exact side_cost (rows (i+4)) (rows (i+5)) (rows (i+6)) b0 b3 hb hc hr c r

theorem no_window {f : Nat → Col} {n i : Nat} (h : Small f n)
    (w : Window (fun j => mass (f j)) i) : False := by
  have rows := fun j => rowsOfTriple (h.2.1.2 j)
  have wt : Window (fun j => mass (turn (f j))) i := by simpa only [turn_mass] using w
  have wu : Window (fun j => mass (turn (turn (f j)))) i := by simpa only [turn_mass] using w
  have w' := w
  obtain ⟨ha,hb,hc,hl,hr,_⟩ := w'
  dsimp only at ha hb hc hl hr
  have sa := spaced (rows (i+2)) ha (by
    change mass (f (i+2)) + mass (f (i+4)) ≤ 5
    omega)
  have sc := spaced (rows (i+4)) hc (by
    change mass (f (i+4)) + mass (f (i+6)) ≤ 5
    omega)
  rcases center_pair (tight (rows (i+3)) ha hb hc) sa sc hb with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact normalized_window h w p q
  · exact normalized_window (turn_small h) wt p q
  · exact normalized_window (turn_small (turn_small h)) wu p q

end R6
