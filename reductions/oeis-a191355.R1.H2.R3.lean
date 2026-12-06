import OMAReductions.R_oeis_a191355_R1

/-!
For a multidigit palindrome ending in 7 whose cube is also a palindrome,
only two residues modulo 10^12 survive: 7 and 920000000007. In particular,
the four 72-prefix classes of `oeis-a191355.R1.H2.R2.H2` are impossible.

@josephabickel previously lodged R1 (receipt #18620). This independent R3
extends the explicit four-place sieve in the merged R2. @LRC07 previously
filed a proof for the four 72-prefix classes (receipt #33059). The files
for these two queued receipts are not available for a proof comparison.
@RoaringRagnar formulated the endpoint step in PR #147590. @accorneroluca's
merged R2 isolated seven four-digit prefixes. @AlexxRussell and @AtTheGallows
reported related finite investigations on the root board (notes #900709 and
#976689). The argument here treats arbitrarily long palindromes.

A palindrome presents its least significant digits in reverse order at its
leading end. Thus a root prefix A and cube prefix B at width d must satisfy
A^3 < (B+1)10^(2d) and B*10^(2d) < (A+1)^3. The finite sieve starts with
endpoint 7, and for one branch looks ahead to width 57. Two prefix states
near 0.73 occur at arbitrarily large widths. At width d the root prefix is
73*10^(d-2) minus 1 or 3. Since 73^3=389017, expansion of the cube modulo
10^(d+1) determines the next cube digit. Every admissible transition from
these states stays in the same pair, and neither can end a palindrome.

The indices-of-palindromic-cubes problem is OEIS A191355. The classification
of general palindromic cubes remains open (see also OEIS A002780 and A069748).
-/


namespace PalindromeCubes72

private abbrev Pal (n : ℕ) := (Nat.digits 10 n).reverse = Nat.digits 10 n
private abbrev len (n : ℕ) := (Nat.digits 10 n).length

-- Read the low d digits of a natural in reverse order, with zeros padded.
private def reversedLow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 10*reversedLow n d + n/10^d%10

private theorem mirror {n d : ℕ} (h : Pal n) (hd : d < len n) :
    n/10^d%10 = n/10^(len n-1-d)%10 := by
  have hv : (Nat.digits 10 n)[d]? = (Nat.digits 10 n)[len n-1-d]? := by
    calc
      _ = (Nat.digits 10 n).reverse[d]? := congrArg (fun l : List ℕ => l[d]?) h.symm
      _ = _ := List.getElem?_reverse hd
  have hr : len n-1-d < len n := by omega
  rw [List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hr] at hv
  rw [← Nat.getD_digits n d (by decide : 2≤10),
    ← Nat.getD_digits n (len n-1-d) (by decide : 2≤10),
    List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ hr]
  exact Option.some.inj hv

private theorem prefix_eq {n d : ℕ} (h : Pal n) (hd : d ≤ len n) :
    reversedLow n d = n/10^(len n-d) := by
  induction d with
  | zero => simp [reversedLow, Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b:=10) (by decide))]
  | succ d ih =>
    have hi := ih (by omega)
    rw [reversedLow, hi, mirror h (by omega : d < len n)]
    let e := len n-(d+1)
    have he : len n - d = e+1 := by dsimp [e]; omega
    have hr : len n - 1 - d = e := by dsimp [e]; omega
    rw [he,hr,pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod (n/10^e) 10

private theorem cube_length {n : ℕ} (hn : n%10=7) (hp : Pal n) :
    len (n^3) = 3*len n := by
  have hl : 1 ≤ len n := by
    by_contra! z
    have hz := Nat.lt_base_pow_length_digits (m:=n) (b:=10) (by decide)
    change n < 10^len n at hz
    rw [show len n = 0 by omega] at hz
    norm_num at hz; omega
  let e := len n-1
  have he : len n=e+1 := by dsimp [e]; omega
  have seven : n/10^e=7 := by simpa [reversedLow,hn,e] using (prefix_eq hp hl).symm
  have low : 7*10^e ≤ n := seven ▸ Nat.div_mul_le_self n (10^e)
  have high : n < 10^(e+1) := he ▸ Nat.lt_base_pow_length_digits (m:=n) (b:=10) (by decide)
  have lc : 10^(3*e+2) ≤ n^3 := calc
    _ ≤ (7*10^e)^3 := by rw [pow_add,pow_mul']; ring_nf; omega
    _ ≤ _ := Nat.pow_le_pow_left low _
  have hc : n^3 < 10^(3*(e+1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left high (by decide)
  have hu := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hc
  have hl' := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lc
  change len (n^3) ≤ _ at hu
  change _ < len (n^3) at hl'
  omega

private structure State where
  suffix : ℕ
  root : ℕ
  cube : ℕ
  deriving DecidableEq

private def state (n d : ℕ) : State := ⟨n%10^d, reversedLow n d, reversedLow (n^3) d⟩

private def good (v : ℕ) (z : State) : Prop :=
  z.root^3 < (z.cube+1)*v^2 ∧ z.cube*v^2 < (z.root+1)^3

private instance (v : ℕ) (z : State) : Decidable (good v z) := by unfold good; infer_instance

private theorem good_state {n d : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (hd : d ≤ len n) : good (10^d) (state n d) := by
  let T := 10^(len n-d)
  let v := 10^d
  let a := reversedLow n d
  let b := reversedLow (n^3) d
  have lc := cube_length hn hp
  have ht : 0<T := by dsimp [T]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hq : a=n/T := prefix_eq hp hd
  have hb : b=n^3/(T^3*v^2) := by
    rw [show b= n^3 / 10^(len (n^3)-d) from prefix_eq hc (by omega)]
    have he : len (n^3)-d = (len n-d)*3+d*2 := by omega
    rw [he,pow_add,pow_mul,pow_mul]
  have lo : a*T≤n := hq ▸ Nat.div_mul_le_self n T
  have hi : n<(a+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
  have lb : b*(T^3*v^2) ≤ n^3 := hb ▸ Nat.div_mul_le_self (n^3) _
  have ub : n^3 < (b+1)*(T^3*v^2) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  change a^3 < (b+1)*v^2 ∧ b*v^2 < (a+1)^3
  constructor
  · have hz := (Nat.pow_le_pow_left lo 3).trans_lt ub
    rw [mul_pow] at hz
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hz : a^3*T^3 < ((b+1)*v^2)*T^3)
  · have hz := lb.trans_lt (Nat.pow_lt_pow_left hi (by decide : 3≠0))
    rw [mul_pow] at hz
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hz : (b*v^2)*T^3 < (a+1)^3*T^3)

private def child (v : ℕ) (z : State) (j : ℕ) : State :=
  let s := z.suffix + v*j
  ⟨s, 10*z.root+j, 10*z.cube + s^3/v%10⟩

private theorem next_state (n d : ℕ) :
    state n (d+1) = child (10^d) (state n d) (n/10^d%10) := by
  have em := Nat.mod_pow_succ (x:=n) (b:=10) (k:=d)
  have co : n^3 ≡ (n % 10^(d+1))^3 [MOD 10^(d+1)] := ((Nat.mod_modEq n _).symm.pow 3)
  have digit : n^3/10^d%10 = (n % 10^(d+1))^3/10^d%10 := by
    have hh := congrArg (fun t : ℕ => t /10^d) co
    change n^3%10^(d+1)/10^d = (n%10^(d+1))^3%10^(d+1)/10^d at hh
    simpa only [pow_succ, Nat.mod_mul_right_div_self] using hh
  simp only [child, state, reversedLow, ← em, digit]

-- If a root suffix has the form lQ-73, the two highest affected digits
-- of its cube follow from the linear term 3*73^2*lQ.
private theorem cube_digit (T l D q u : ℕ) (hT : 4 ≤ T) (hl : 0 < l)
    (hD : 1 ≤ D ∧ D ≤ 100) (he : 15987*l=100*q+D)
    (hb : 10*u < D ∧ D ≤ 10*(u+1)) :
    (100000*T*l-73)^3/(10*(100000*T))%10=u := by
  let Q := 100000*T
  have hQ : 389017 < Q := by dsimp [Q]; omega
  have ha : 73 ≤ Q*l := by have := Nat.mul_le_mul_left Q hl; omega
  have hd : 389017 ≤ D*Q := by have := Nat.mul_le_mul_right Q hD.1; omega
  have co : (Q*l-73)^3 ≡ D*Q-389017 [MOD 100*Q] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    refine ⟨-((1000*(T:ℤ))*(l:ℤ)^2*((Q:ℤ)*l-219)+(q:ℤ)), ?_⟩
    push_cast [Nat.cast_sub ha, Nat.cast_sub hd]
    have hi : (15987:ℤ)*l=100*q+D := by exact_mod_cast he
    dsimp [Q]
    linear_combination -(100000*(T:ℤ))*hi
  have hr : D*Q-389017 < 100*Q := by have := Nat.mul_le_mul_right Q hD.2; omega
  have hh : (Q*l-73)^3%(100*Q) = D*Q-389017 := by
    change (Q*l-73)^3%(100*Q) = (D*Q-389017)%(100*Q) at co
    exact co.trans (Nat.mod_eq_of_lt hr)
  have h1 := Nat.mul_le_mul_right Q (show 10*u+1≤D by omega)
  have h2 := Nat.mul_le_mul_right Q hb.2
  have h3 := Nat.sub_add_cancel hd
  change (Q*l-73)^3/(10*Q)%10=u
  rw [← Nat.mod_mul_right_div_self, show 10*Q*10=100*Q by ring, hh]
  apply Nat.div_eq_of_lt_le <;> nlinarith only [h1,h2,h3,hQ]

private def pattern (T g a b : ℕ) : State :=
  ⟨100000*T*g-73, 730000*T-a, 389017*T-b⟩

private def nextPattern (T l p q : ℕ) : State :=
  ⟨100000*T*l-73, 7300000*T-p, 3890170*T-q⟩

private def stable (T : ℕ) (z : State) : Prop :=
  z = pattern T 10 1 1 ∨ z = pattern T 8 3 5

private theorem child_pattern (T g a b j D q u : ℕ) (hT : 4≤T) (hg : 0<g)
    (ha : 1≤a ∧ a≤3) (hb : 1≤b ∧ b≤5) (hj : j<10)
    (hD : 1≤D ∧ D≤100) (he : 15987*(10*j+g)=100*q+D)
    (hu : 10*u<D ∧ D≤10*(u+1)) :
    child (1000000*T) (pattern T g a b) j =
      nextPattern T (10*j+g) (10*a-j) (10*b-u) := by
  have hpos : 73 ≤ 100000*T*g := by have := Nat.mul_le_mul_left (100000*T) hg; omega
  have adj := Nat.sub_add_cancel hpos
  have eq : (100000*T*g-73)+1000000*T*j = 100000*T*(10*j+g)-73 := by
    have e : 100000*T*(10*j+g) = 100000*T*g+1000000*T*j := by ring
    omega
  have hDigit := cube_digit T (10*j+g) D q u hT (by omega) hD he hu
  have vEq : 10*(100000*T) = 1000000*T := by ring
  rw [vEq] at hDigit
  simp only [child,pattern,nextPattern,eq,hDigit]
  congr 1 <;> omega

private def frontier : ℕ → List State
  | 0 => [⟨0,0,0⟩]
  | d+1 => ((frontier d).flatMap fun z => (List.range 10).map (child (10^d) z)).filter
      (fun z => decide (good (10^(d+1)) z) && decide (z.suffix%10=7))

private theorem in_frontier {n d : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (hd : d≤len n) : state n d ∈ frontier d := by
  induction d with
  | zero => simp [state,frontier,reversedLow]; omega
  | succ d ih =>
    have hprev := ih (by omega)
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · rw [next_state]
      exact List.mem_flatMap.mpr ⟨_,hprev,List.mem_map.mpr ⟨_,List.mem_range.mpr
        (Nat.mod_lt _ (by decide : 0<10)),rfl⟩⟩
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (good_state hn hp hc hd), decide_eq_true ?_⟩
      simp only [state, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d+1≠0)), hn]


private theorem stable_child {T j : ℕ} (hT : 1000000 ≤ T) (hj : j < 10) (z : State)
    (hz : stable T z) (h : good (10000000*T) (child (1000000*T) z j)) :
    stable (10*T) (child (1000000*T) z j) := by
  rcases hz with rfl | rfl
  · interval_cases j
    · have step := child_pattern T 10 1 1 0 70 1598 6 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 0 = nextPattern T 10 10 4 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-10)^3 < ((3890170*(1000000+w)-4)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-4)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-10+1)^3 at h
      rw [show 7300000*(1000000+w)-10=7299999999990+7300000*w by omega,
        show 3890170*(1000000+w)-4=3890169999996+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 1 40 3197 3 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 1 = nextPattern T 20 9 7 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-9)^3 < ((3890170*(1000000+w)-7)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-7)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-9+1)^3 at h
      rw [show 7300000*(1000000+w)-9=7299999999991+7300000*w by omega,
        show 3890170*(1000000+w)-7=3890169999993+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 2 10 4796 0 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 2 = nextPattern T 30 8 10 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-8)^3 < ((3890170*(1000000+w)-10)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-10)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-8+1)^3 at h
      rw [show 7300000*(1000000+w)-8=7299999999992+7300000*w by omega,
        show 3890170*(1000000+w)-10=3890169999990+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 3 80 6394 7 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 3 = nextPattern T 40 7 3 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-7)^3 < ((3890170*(1000000+w)-3)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-3)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-7+1)^3 at h
      rw [show 7300000*(1000000+w)-7=7299999999993+7300000*w by omega,
        show 3890170*(1000000+w)-3=3890169999997+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 4 50 7993 4 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 4 = nextPattern T 50 6 6 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-6)^3 < ((3890170*(1000000+w)-6)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-6)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-6+1)^3 at h
      rw [show 7300000*(1000000+w)-6=7299999999994+7300000*w by omega,
        show 3890170*(1000000+w)-6=3890169999994+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 5 20 9592 1 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 5 = nextPattern T 60 5 9 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-5)^3 < ((3890170*(1000000+w)-9)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-9)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-5+1)^3 at h
      rw [show 7300000*(1000000+w)-5=7299999999995+7300000*w by omega,
        show 3890170*(1000000+w)-9=3890169999991+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 6 90 11190 8 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 6 = nextPattern T 70 4 2 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-4)^3 < ((3890170*(1000000+w)-2)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-2)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-4+1)^3 at h
      rw [show 7300000*(1000000+w)-4=7299999999996+7300000*w by omega,
        show 3890170*(1000000+w)-2=3890169999998+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 7 60 12789 5 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 7 = nextPattern T 80 3 5 at step
      rw [step] at h ⊢
      right
      unfold nextPattern pattern
      congr 1 <;> omega
    · have step := child_pattern T 10 1 1 8 30 14388 2 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 8 = nextPattern T 90 2 8 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-2)^3 < ((3890170*(1000000+w)-8)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-8)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-2+1)^3 at h
      rw [show 7300000*(1000000+w)-2=7299999999998+7300000*w by omega,
        show 3890170*(1000000+w)-8=3890169999992+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 10 1 1 9 100 15986 9 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 10 1 1) 9 = nextPattern T 100 1 1 at step
      rw [step] at h ⊢
      left
      unfold nextPattern pattern
      congr 1 <;> omega
  · interval_cases j
    · have step := child_pattern T 8 3 5 0 96 1278 9 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 0 = nextPattern T 8 30 41 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-30)^3 < ((3890170*(1000000+w)-41)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-41)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-30+1)^3 at h
      rw [show 7300000*(1000000+w)-30=7299999999970+7300000*w by omega,
        show 3890170*(1000000+w)-41=3890169999959+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 1 66 2877 6 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 1 = nextPattern T 18 29 44 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-29)^3 < ((3890170*(1000000+w)-44)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-44)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-29+1)^3 at h
      rw [show 7300000*(1000000+w)-29=7299999999971+7300000*w by omega,
        show 3890170*(1000000+w)-44=3890169999956+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 2 36 4476 3 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 2 = nextPattern T 28 28 47 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-28)^3 < ((3890170*(1000000+w)-47)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-47)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-28+1)^3 at h
      rw [show 7300000*(1000000+w)-28=7299999999972+7300000*w by omega,
        show 3890170*(1000000+w)-47=3890169999953+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 3 6 6075 0 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 3 = nextPattern T 38 27 50 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-27)^3 < ((3890170*(1000000+w)-50)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-50)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-27+1)^3 at h
      rw [show 7300000*(1000000+w)-27=7299999999973+7300000*w by omega,
        show 3890170*(1000000+w)-50=3890169999950+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 4 76 7673 7 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 4 = nextPattern T 48 26 43 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-26)^3 < ((3890170*(1000000+w)-43)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-43)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-26+1)^3 at h
      rw [show 7300000*(1000000+w)-26=7299999999974+7300000*w by omega,
        show 3890170*(1000000+w)-43=3890169999957+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 5 46 9272 4 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 5 = nextPattern T 58 25 46 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-25)^3 < ((3890170*(1000000+w)-46)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-46)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-25+1)^3 at h
      rw [show 7300000*(1000000+w)-25=7299999999975+7300000*w by omega,
        show 3890170*(1000000+w)-46=3890169999954+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 6 16 10871 1 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 6 = nextPattern T 68 24 49 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-24)^3 < ((3890170*(1000000+w)-49)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-49)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-24+1)^3 at h
      rw [show 7300000*(1000000+w)-24=7299999999976+7300000*w by omega,
        show 3890170*(1000000+w)-49=3890169999951+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 7 86 12469 8 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 7 = nextPattern T 78 23 42 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-23)^3 < ((3890170*(1000000+w)-42)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-42)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-23+1)^3 at h
      rw [show 7300000*(1000000+w)-23=7299999999977+7300000*w by omega,
        show 3890170*(1000000+w)-42=3890169999958+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 8 56 14068 5 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 8 = nextPattern T 88 22 45 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-22)^3 < ((3890170*(1000000+w)-45)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-45)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-22+1)^3 at h
      rw [show 7300000*(1000000+w)-22=7299999999978+7300000*w by omega,
        show 3890170*(1000000+w)-45=3890169999955+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega
    · have step := child_pattern T 8 3 5 9 26 15667 2 (by omega) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change child (1000000*T) (pattern T 8 3 5) 9 = nextPattern T 98 21 48 at step
      rw [step] at h ⊢
      exfalso
      obtain ⟨w,rfl⟩ : ∃ w, T=1000000+w := ⟨T-1000000,by omega⟩
      change (7300000*(1000000+w)-21)^3 < ((3890170*(1000000+w)-48)+1)*(10000000*(1000000+w))^2 ∧
        (3890170*(1000000+w)-48)*(10000000*(1000000+w))^2 < (7300000*(1000000+w)-21+1)^3 at h
      rw [show 7300000*(1000000+w)-21=7299999999979+7300000*w by omega,
        show 3890170*(1000000+w)-48=3890169999952+3890170*w by omega] at h
      obtain ⟨lo,hi⟩ := h
      ring_nf at lo hi
      omega


private def excludesLast (z : State) : Bool :=
  decide (z.suffix ≠ z.root ∨ (Nat.digits 10 (z.root^3)).reverse ≠ Nat.digits 10 (z.root^3))

private theorem at_end (n : ℕ) (hp : Pal n) :
    (state n (len n)).suffix=n ∧ (state n (len n)).root=n := by
  constructor
  · exact Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide))
  · simpa only [state, Nat.sub_self, pow_zero, Nat.div_one] using (prefix_eq hp (le_refl (len n)))

private theorem last_not_excluded (n : ℕ) (hp : Pal n) (hc : Pal (n^3)) :
    excludesLast (state n (len n)) = false := by
  have ⟨hs,hr⟩ := at_end n hp
  simp [excludesLast,hs,hr,hc,Pal] at *

-- Test a bounded tree of prefixes below a particular state. A nonempty
-- branch must survive the interval test and must allow the palindrome to
-- finish at some depth or to reach the bottom of the tree.
private def dies : ℕ → ℕ → State → Bool
  | 0, _, _ => false
  | k+1, v, z => excludesLast z && (List.range 10).all (fun j =>
      let y := child v z j
      !decide (good (v*10) y) || dies k (v*10) y)

private theorem cannot_die {n : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (fuel d : ℕ) (hd : d≤len n) : dies fuel (10^d) (state n d) ≠ true := by
  induction fuel generalizing d with
  | zero => simp [dies]
  | succ k ih =>
    intro h
    obtain ⟨last,allnext⟩ := Bool.and_eq_true_iff.mp h
    by_cases atEnd : d=len n
    · subst d
      rw [last_not_excluded n hp hc] at last
      contradiction
    let j := n/10^d%10
    have hj : j<10 := Nat.mod_lt _ (by decide)
    have next := List.all_eq_true.mp allnext j (List.mem_range.mpr hj)
    change (!decide (good (10^d*10) (child (10^d) (state n d) j)) ||
      dies k (10^d*10) (child (10^d) (state n d) j))=true at next
    have es : state n (d+1) = child (10^d) (state n d) j := next_state n d
    rw [← es, ← pow_succ] at next
    have hg := good_state hn hp hc (by omega : d+1≤len n)
    simp [hg] at next
    exact ih (d+1) (by omega) next

private instance (T : ℕ) (z : State) : Decidable (stable T z) := by unfold stable; infer_instance

set_option maxRecDepth 8192 in
private theorem short_table : ∀ d : Fin 12, 2≤d.val →
    (frontier d.val).all excludesLast = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem long_table : (frontier 12).all (fun z =>
    decide (z.suffix=7 ∨ z.suffix=920000000007 ∨ stable 1000000 z) ||
    dies 46 1000000000000 z) = true := by decide +kernel

private theorem stable_impossible {n : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (hlen : 12≤len n) (start : stable 1000000 (state n 12)) : False := by
  have propagate (d : ℕ) (hd : 12≤d) : d≤len n → stable (10^(d-6)) (state n d) := by
    induction d, hd using Nat.le_induction with
    | base => intro _; exact start
    | succ d hd ih =>
      intro hl
      have hs := ih (by omega)
      have ht : 1000000≤10^(d-6) := by
        exact Nat.pow_le_pow_right (by decide : 0<10) (by omega : 6≤d-6)
      have ev : 10^d = 1000000*10^(d-6) := calc
        10^d=10^(6+(d-6)) := by congr 1; omega
        _ = _ := by rw [pow_add]; rfl
      have en : 10^(d+1)=10000000*10^(d-6) := by rw [pow_succ,ev]; ring
      have et : 10^(d+1-6)=10*10^(d-6) := by
        rw [show d+1-6=d-6+1 by omega,pow_succ,Nat.mul_comm]
      have hg := good_state hn hp hc hl
      rw [next_state,en,ev] at hg
      rw [next_state,et,ev]
      exact stable_child ht (Nat.mod_lt _ (by decide)) _ hs hg
  have hlast := propagate (len n) hlen le_rfl
  have eq := (at_end n hp).1.trans (at_end n hp).2.symm
  have positive : 0 < 10^(len n-6) := pow_pos (by decide) _
  rcases hlast with last | last <;> rw [last] at eq <;> dsimp [pattern] at eq <;> omega

theorem necessary_suffix {n : ℕ} (hn : 10≤n) (hu : n%10=7)
    (hp : OMA.S_oeis_a191355.IsPal n) (hc : OMA.S_oeis_a191355.IsPal (n^3)) : n%1000000000000=7 ∨ n%1000000000000=920000000007 := by
  by_cases hlen : 12≤len n
  · have member := in_frontier hu hp hc hlen
    have row := List.all_eq_true.mp long_table _ member
    rcases Bool.or_eq_true_iff.mp row with p | eliminated
    · rcases of_decide_eq_true p with one | two | near
      · exact Or.inl one
      · exact Or.inr two
      · exact (stable_impossible hu hp hc hlen near).elim
    · exact (cannot_die hu hp hc 46 12 hlen eliminated).elim
  · have two : 2≤len n := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) n).mpr hn
    have hshort := short_table ⟨len n,by omega⟩ two
    have bad := List.all_eq_true.mp hshort _ (in_frontier hu hp hc le_rfl)
    rw [last_not_excluded n hp hc] at bad
    contradiction

theorem no_72_prefix {n : ℕ} (hn : 1000≤n) (hr : n%10000 ∈ ([5527,6727,8727,9927] : List ℕ))
    (hp : OMA.S_oeis_a191355.IsPal n) : ¬ OMA.S_oeis_a191355.IsPal (n^3) := by
  intro hc
  have mod10 := Nat.mod_mod_of_dvd n (by decide : 10 ∣ 10000)
  have mod4 := Nat.mod_mod_of_dvd n (by decide : 10000 ∣ 1000000000000)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hu : n%10=7 := by rcases hr with h | h | h | h <;> omega
  rcases necessary_suffix (by omega) hu hp hc with h | h <;> omega


end PalindromeCubes72

namespace OMA.R_oeis_a191355_R1_H2_R3

open OMA.S_oeis_a191355 (IsPal)

/-- The possible root ending in eleven zeros followed by 7. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → IsPal (1000000000000*t+7) →
  ¬ IsPal ((1000000000000*t+7)^3)

/-- The remaining suffix whose corresponding leading block is 700000000029. -/
def H2 : Prop := ∀ t : ℕ, IsPal (1000000000000*t+920000000007) →
  ¬ IsPal ((1000000000000*t+920000000007)^3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1.H2 := by
  intro h1 h2 n hn hu hp hc
  rcases PalindromeCubes72.necessary_suffix hn hu hp hc with one | two
  · have e : n=1000000000000*(n/1000000000000)+7 := by omega
    exact h1 (n/1000000000000) (by omega) (e ▸ hp) (e ▸ hc)
  · have e : n=1000000000000*(n/1000000000000)+920000000007 := by omega
    exact h2 (n/1000000000000) (e ▸ hp) (e ▸ hc)

end OMA.R_oeis_a191355_R1_H2_R3
