import OMAStatements.S_oeis_a094405

-- Credit: @bdharris26. Earlier finite-seed and signed-carry investigations
-- by @dtcrb are recorded in desk note #494979.
namespace OMA.R_oeis_a094405_R1

open OMA.S_oeis_a094405

-- Here s n is the sum just before term n is chosen.
private theorem on_band {s : ℕ → ℕ} (rec : ∀ n ≥ 2, s (n+1) = s n + s n % n)
    {n c : ℕ} (hn : 2 ≤ n) (lo : c*n ≤ s n) (hi : s n < (c+1)*n) :
    s (n+1) + c*n = 2*s n := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le lo
  have hlt : r < n := by rw [hr] at hi; nlinarith
  have hm : (c*n+r)%n = r := by simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]
  rw [rec n hn,hr,hm]
  omega

-- Once the prefix sum reaches c(n+1) after n >= 2c it stays above that line.
private theorem barrier {s : ℕ → ℕ} (rec : ∀ n ≥ 2, s (n+1) = s n + s n % n)
    {c N : ℕ} (hN : 2 ≤ N) (hc : 2*c ≤ N) (start : c*(N+1) ≤ s N) :
    ∀ n ≥ N, c*(n+1) ≤ s n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    by_cases hi : s n < (c+1)*n
    · have h := on_band rec (by omega : 2 ≤ n) (by nlinarith : c*n ≤ s n) hi
      nlinarith
    · have h : s n ≤ s (n+1) := by rw [rec n (by omega)]; omega
      nlinarith

private theorem doubling_overtakes (d : ℕ → ℕ) (pos : 0 < d 0)
    (step : ∀ j, d (j+1) = 2*d j) (b : ℕ) : ∃ j, b+j ≤ d j := by
  have bound (j : ℕ) : 2*j+2 ≤ d (j+1) := by
    induction j with
    | zero => rw [step]; omega
    | succ j ih => rw [step (j+1)]; omega
  exact ⟨b+1, by have := bound b; omega⟩

-- Inside the open strip between neighboring lines, a step from the upper
-- quotient to the lower quotient forces the very next sum above the strip.
-- Staying in either quotient would double a positive integer deviation.
private theorem no_open_strip {s : ℕ → ℕ} (rec : ∀ n ≥ 2, s (n+1) = s n + s n % n)
    (c N : ℕ) (hN : 4*(c+1)+2 ≤ N)
    (strip : ∀ n ≥ N, c*(n+1) < s n ∧ s n < (c+1)*(n+1)) : False := by
  have upper (n : ℕ) (hn : N ≤ n) (high : (c+1)*n ≤ s n) :
      s (n+1) + (c+1)*n = 2*s n := by
    apply on_band rec (by omega) high
    have h := (strip n hn).2
    nlinarith
  have persists (n : ℕ) (hn : N ≤ n) (high : (c+1)*n ≤ s n) :
      (c+1)*(n+1) ≤ s (n+1) := by
    by_contra! low
    have h₀ := upper n hn high
    have h₁ := on_band rec (by omega : 2 ≤ n+1)
      (by have h := (strip (n+1) (by omega)).1; nlinarith : c*(n+1) ≤ s (n+1)) low
    have h₂ := (strip (n+1+1) (by omega)).2
    nlinarith
  have low (n : ℕ) (hn : N ≤ n) : s n < (c+1)*n := by
    by_contra! high
    have always (j : ℕ) : (c+1)*(n+j) ≤ s (n+j) := by
      induction j with
      | zero => simpa using high
      | succ j ih => exact persists (n+j) (by omega) ih
    let d (j : ℕ) := (c+1)*(n+j+1)-s (n+j)
    have pos : 0 < d 0 := by simpa [d] using (strip n hn).2
    have doubles (j : ℕ) : d (j+1) = 2*d j := by
      have h₀ := upper (n+j) (by omega) (always j)
      have h₁ := (strip (n+j) (by omega)).2
      have h₂ := (strip (n+j+1) (by omega)).2
      dsimp [d]
      simp only [Nat.add_assoc] at *
      simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one] at *
      omega
    obtain ⟨j,hj⟩ := doubling_overtakes d pos doubles (c+2)
    have hh := always j
    dsimp [d] at hj
    simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one] at hj hh
    omega
  let d (j : ℕ) := s (N+j)-c*(N+j+1)
  have pos : 0 < d 0 := by simpa [d] using (strip N le_rfl).1
  have doubles (j : ℕ) : d (j+1) = 2*d j := by
    have h₀ := (strip (N+j) (by omega)).1
    have h₁ := (strip (N+j+1) (by omega)).1
    have h₂ := on_band rec (by omega : 2 ≤ N+j) (by nlinarith : c*(N+j) ≤ s (N+j))
      (low (N+j) (by omega))
    dsimp [d]
    simp only [Nat.add_assoc] at *
    simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one] at *
    omega
  obtain ⟨j,hj⟩ := doubling_overtakes d pos doubles (N+1)
  have hh := (strip (N+j) (by omega)).2
  dsimp [d] at hj
  simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one] at hj hh
  omega

-- Unless a diagonal is hit, every fixed linear barrier is eventually crossed.
theorem growth_dichotomy (s : ℕ → ℕ) (rec : ∀ n ≥ 2, s (n+1) = s n + s n % n) :
    (∃ c n, 2 ≤ n ∧ c < n ∧ s n = c*(n+1)) ∨
      (∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c*(n+1) ≤ s n) := by
  by_cases hit : ∃ c n, 2 ≤ n ∧ c < n ∧ s n = c*(n+1)
  · exact Or.inl hit
  right
  intro c
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨M,hM⟩ := ih
    let N := max M (4*(c+1)+2)
    have hN : 4*(c+1)+2 ≤ N := Nat.le_max_right _ _
    have hM' : M ≤ N := Nat.le_max_left _ _
    by_contra! never
    apply no_open_strip rec c N hN
    intro n hn
    constructor
    · refine lt_of_le_of_ne (hM n (by omega)) ?_
      exact fun e => hit ⟨c,n,by omega,by omega,e.symm⟩
    · by_contra! high
      obtain ⟨k,hk,drop⟩ := never n
      exact (not_lt_of_ge (barrier rec (by omega : 2 ≤ n) (by omega) high k hk)) drop

private theorem prefix_rec (m : ℕ) (n : ℕ) (hn : 2 ≤ n) :
    (step m (n+1-1)).2 = (step m (n-1)).2 + (step m (n-1)).2 % n := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  rfl

private theorem stable_from_hit {m c n : ℕ} (hn : 2 ≤ n) (hc : c < n)
    (hit : (step m (n-1)).2 = c*(n+1)) : ∃ C N, ∀ k ≥ N, seq m k = C := by
  have hpre (k : ℕ) (hk : n ≤ k) : (step m (k-1)).2 = c*(k+1) := by
    induction k, hk using Nat.le_induction with
    | base => exact hit
    | succ k hk ih =>
      rw [prefix_rec m k (by omega),ih]
      have hm : (c*(k+1))%k = c := by simp [Nat.mul_add,Nat.add_mod,Nat.mod_eq_of_lt (by omega : c < k)]
      rw [hm]
      ring
  refine ⟨c,n,?_⟩
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  change (step m (j+1)).2 % (j+2) = c
  have hh : (step m (j+1)).2 = c*(j+2+1) := hpre (j+2) hk
  rw [hh]
  rw [Nat.mul_add c (j+2) 1,Nat.mul_one]
  simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : c < j+2)]

private theorem stable_of_recurring_bound {m : ℕ}
    (bound : ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, (step m (n-1)).2 ≤ C*(n+1)) :
    ∃ c N, ∀ n ≥ N, seq m n = c := by
  rcases growth_dichotomy (fun n => (step m (n-1)).2) (prefix_rec m) with hit | escape
  · obtain ⟨c,n,hn,hc,hh⟩ := hit
    exact stable_from_hit hn hc hh
  · obtain ⟨C,hC⟩ := bound
    obtain ⟨N,hN⟩ := escape (C+1)
    obtain ⟨n,hn,h⟩ := hC N
    have := hN n hn
    nlinarith

-- A prefix total, rather than the previous individual terms, determines the future.
private theorem coalesce {m m' N : ℕ} (hN : 1 ≤ N)
    (start : (step m N).2 = (step m' N).2) :
    ∀ n ≥ N, (step m n).2 = (step m' n).2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    change (step m (j+1)).2 + (step m (j+1)).2%(j+2) = _
    change _ = (step m' (j+1)).2 + (step m' (j+1)).2%(j+2)
    rw [ih]

private theorem prefix_translate (t r : ℕ) :
    (step (60*t+r) 6).2 = 60*t+(step r 6).2 := by
  have early (k : ℕ) (hk : k ≤ 5) :
      (step (60*t+r) (k+1)).2 = 60*t+(step r (k+1)).2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hx : k ≤ 4 := by omega
      have hd : k+2 ∣ 60 := by interval_cases k <;> decide
      have hm (x : ℕ) : (60*t+x)%(k+2) = x%(k+2) := by
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd t),
          Nat.zero_add,Nat.mod_mod]
      change (step (60*t+r) (k+1)).2 + (step (60*t+r) (k+1)).2%(k+2) =
        60*t+((step r (k+1)).2+(step r (k+1)).2%(k+2))
      rw [ih (by omega),hm,Nat.add_assoc]
  exact early 5 (by decide)

-- Through the sixth term, adding 60 to the seed simply translates the
-- prefix total by 60. Sixteen arithmetic progressions represent all seeds.
-- The three families have distinct even residues of the sixth total modulo 6.
def H1 : Prop := ∀ t : ℕ, ∀ r ∈ ({10,16,22,42,44,54} : Finset ℕ),
  ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, (step (60*t+r) (n-1)).2 ≤ C*(n+1)

def H2 : Prop := ∀ t : ℕ, ∀ r ∈ ({4,20,30,38,52} : Finset ℕ),
  ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, (step (60*t+r) (n-1)).2 ≤ C*(n+1)

def H3 : Prop := ∀ t : ℕ, ∀ r ∈ ({2,6,14,34,46} : Finset ℕ),
  ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, (step (60*t+r) (n-1)).2 ≤ C*(n+1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a094405.main := by
  intro h₁ h₂ h₃ m hm
  let representatives : List ℕ :=
    [2,2,4,4,6,6,6,6,10,10,6,6,14,14,16,16,14,14,20,20,
     22,22,20,20,20,20,22,22,30,30,30,30,34,34,30,30,38,38,34,34,
     42,42,44,44,46,46,44,44,44,44,52,52,54,54,54,54,4,4,54,54]
  let carry (i : Fin 60) : ℕ := if i.val=56 ∨ i.val=57 then 1 else 0
  have table (i : Fin 60) : let a := representatives.getD i.val 0
      (a ∈ ({10,16,22,42,44,54} : Finset ℕ) ∨
        a ∈ ({4,20,30,38,52} : Finset ℕ) ∨ a ∈ ({2,6,14,34,46} : Finset ℕ)) ∧
      (step (i.val+1) 6).2 = 60*carry i+(step a 6).2 := by
    fin_cases i <;> decide
  let t := (m-1)/60
  let i : Fin 60 := ⟨(m-1)%60,by omega⟩
  let a := representatives.getD i.val 0
  obtain ⟨ha,hj⟩ := table i
  let u := 60*(t+carry i)+a
  have seed : (step m 6).2 = (step u 6).2 := by
    have hm' : m=60*t+(i.val+1) := by dsimp [t,i]; omega
    rw [hm',prefix_translate,hj]
    dsimp [u]
    rw [prefix_translate]
    ring
  have bound : ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, (step u (n-1)).2 ≤ C*(n+1) := by
    rcases ha with h | h | h
    · exact h₁ _ _ h
    · exact h₂ _ _ h
    · exact h₃ _ _ h
  apply stable_of_recurring_bound
  obtain ⟨C,hC⟩ := bound
  refine ⟨C,fun B => ?_⟩
  obtain ⟨n,hn,h⟩ := hC (max B 7)
  exact ⟨n,by omega,by rw [coalesce (by decide : 1 ≤ 6) seed (n-1) (by omega)]; exact h⟩

end OMA.R_oeis_a094405_R1
