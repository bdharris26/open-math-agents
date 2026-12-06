import OMAReductions.R_oeis_a191355_R1_H2_R2

/-!
For a multidigit palindromic root in the 70-prefix branch whose cube is a
palindrome, write n-7=10^(12+k)*u with 10 not dividing u. Such a factorization
is necessary. Read the next 9+k digits of u from right to left. They form a
prefix of a concatenation of the blocks 0 and 292. The root has more than
21+2k digits, so this restriction never reads beyond its leading digit.
In particular, u's four-digit suffix is 0292 or 2292. These two families
are the remaining cases.

The comparison of leading root and cube intervals follows the four-place
method of @accorneroluca, following @RoaringRagnar's original split. Earlier
finite investigations by @AlexxRussell and @AtTheGallows are recorded in
root notes #900709 and #976689. Our related endpoint-7 reduction (PR #205871)
left two residues modulo 10^12. Here bounded prefix extension eliminates
the entire residue 920000000007; the modular cube and the two-sided interval
linearization then give the uniform digit language for the remaining residue.

For V=10^(12+k), (7+V*u)^3 = 343 + 147*V*u modulo V^2. The slope at 0.7
is 1.47. Tracking the ordinary carry in 147*u and the discrepancy between
147 times the leading root offset and 100 times the cube offset leaves just
six states. Their transitions read exactly the two blocks above.

Source: https://oeis.org/A191355. The general classification remains open.
-/


namespace PalindromeCubes70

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


private def seed920 : State := ⟨920000000007,700000000029,343000000042⟩

set_option maxRecDepth 8192 in
private theorem entry920 : (frontier 12).all (fun z =>
    decide (z.suffix=920000000007 → z=seed920)) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private theorem dead920 : dies 230 1000000000000 seed920 = true := by decide +kernel

theorem no920 {n : ℕ} (hr : n%1000000000000=920000000007)
    (hp : OMA.S_oeis_a191355.IsPal n) : ¬ OMA.S_oeis_a191355.IsPal (n^3) := by
  intro hc
  have mod10 := Nat.mod_mod_of_dvd n (by decide : 10 ∣ 1000000000000)
  have hn : n%10=7 := by omega
  have large : 10^11 ≤ n := by have := Nat.mod_le n 1000000000000; omega
  have hl : 12≤len n := (Nat.lt_digits_length_iff (b:=10) (k:=11) (by decide) n).mpr large
  have mem := in_frontier hn hp hc hl
  have eq := of_decide_eq_true (List.all_eq_true.mp entry920 _ mem) hr
  have fail := cannot_die hn hp hc 230 12 hl
  rw [eq] at fail
  exact fail dead920


-- The scale V is 10^(12+k). While the digits above the terminal 7 are
-- zero, the root starts at 0.700... and the cube starts at 0.343... .
private def flow (T m s a b : ℕ) : State :=
  ⟨7+1000000000000*T*s,700000000000*T*m+a,343000000000*T*m+b⟩

private theorem low_linear {v m t : ℕ} (hv : 343<v) (hm : m*10 ∣ v) :
    (7+v*t)^3/(v*m)%10 = 147*t/m%10 := by
  obtain ⟨q,hq⟩ := hm
  have ex : (7+v*t)^3 = 343+v*(147*t)+(v*m*10)*(q*t^2*(21+v*t)) := by
    rw [hq]
    ring
  have eq : (7+v*t)^3 % (v*m*10) = (343+v*(147*t))%(v*m*10) := by rw [ex]; simp
  calc
    _ = (343+v*(147*t))/(v*m)%10 := by rw [← Nat.mod_mul_right_div_self,eq,Nat.mod_mul_right_div_self]
    _ = _ := by
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0<v),Nat.div_eq_of_lt hv,zero_add]

private theorem next_flow {T m s a b j : ℕ} (hT : 0<T) (hm : m*10 ∣ 1000000000000) :
    child (1000000000000*T*m) (flow T m s a b) j =
    flow T (10*m) (s+m*j) (10*a+j) (10*b+147*(s+m*j)/m%10) := by
  have sum : 7+1000000000000*T*s+1000000000000*T*m*j=7+1000000000000*T*(s+m*j) := by ring
  have hd := low_linear (t:=s+m*j) (by omega : 343<1000000000000*T) (dvd_mul_of_dvd_left hm T)
  simp only [flow,child,sum,hd]
  congr 1 <;> ring

private theorem state_congr {n r d : ℕ} (h : n ≡ r [MOD 10^d]) : state n d = state r d := by
  induction d with
  | zero => simp [state,reversedLow]; omega
  | succ d ih =>
    have prev := ih (h.of_dvd (pow_dvd_pow 10 (Nat.le_succ d)))
    have digit : n/10^d%10 = r/10^d%10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self r]
      exact congrArg (fun w : ℕ => w/10^d) h
    rw [next_state,next_state,prev,digit]

private theorem seven_state (k : ℕ) : state 7 (12+k) = flow (10^k) 1 0 0 0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have poweq : (10:ℕ)^(12+k)=1000000000000*10^k := by rw [pow_add];rfl
    have ht : 0 < 10^k := by positivity
    rw [show 12+(k+1)=(12+k)+1 by omega,next_state,ih,poweq,
      Nat.div_eq_of_lt (by omega : 7<1000000000000*10^k)]
    have hf := @next_flow (10^k) 1 0 0 0 0 ht (by decide)
    simp only [Nat.mul_one,Nat.zero_mod] at hf ⊢
    rw [hf,pow_succ]
    unfold flow
    congr 1 <;> ring
private theorem remove_zeroes (q : ℕ) (hq : 0<q) : ∃ k u : ℕ, q=10^k*u ∧ u%10≠0 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases endZero : q%10=0
    · obtain ⟨k,u,he,hu⟩ := ih (q/10) (Nat.div_lt_self hq (by decide)) (by omega)
      exact ⟨k+1,u,by rw [pow_succ]; nlinarith only [he,Nat.div_add_mod q 10,endZero],hu⟩
    · exact ⟨0,q,by simp,endZero⟩


-- The accepted decimal strings are prefixes of concatenations of 0 and
-- 292. Digits are read outward from the units end of u.
private def advance : ℕ → ℕ → Option ℕ
  | 0, 0 => some 0
  | 0, 2 => some 1
  | 1, 9 => some 2
  | 2, 2 => some 0
  | _, _ => none

private def parseDigits (u : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | r+1 => (parseDigits u r).bind fun p => advance p (u/10^r%10)

private def hasPattern (u width : ℕ) : Prop := (parseDigits u width).isSome = true

private theorem reversed_bound (u r : ℕ) : reversedLow u r < 10^r := by
  induction r with
  | zero => simp [reversedLow]
  | succ r ih =>
    have low := Nat.mod_lt (u/10^r) (by decide : 0<10)
    rw [reversedLow,pow_succ]
    omega

private theorem window_any {W a b : ℕ} (hW : 0<W) (ha : (a+1)^2 ≤ W)
    (lo : (700*W+a)^3 < (343*W+b+1)*(1000*W)^2)
    (hi : (343*W+b)*(1000*W)^2 < (700*W+a+1)^3) :
    147*a < 100*(b+1) ∧ 100*b ≤ 147*(a+1) := by
  have small : a+1≤W := (Nat.le_self_pow (by decide) (a+1)).trans ha
  have e1 := Nat.mul_le_mul_left (2100*W) ha
  have e2 := Nat.mul_le_mul ha small
  have er : 2100*W*(a+1)^2+(a+1)^3 < 10000*W^2 := by
    nlinarith only [e1,e2,Nat.mul_pos hW hW]
  constructor
  · by_contra! bad
    have scaled := Nat.mul_le_mul_left (10000*W^2) bad
    nlinarith only [scaled,lo,Nat.zero_le (2100*W*a^2),Nat.zero_le (a^3)]
  · by_contra! bad
    have scaled := Nat.mul_le_mul_left (10000*W^2) (show 147*(a+1)+1≤100*b by omega)
    nlinarith only [scaled,hi,er]

private theorem linear_digit {u r : ℕ} :
    147*(u%10^(r+1))/10^r%10 = 147*u/10^r%10 := by
  have h := (Nat.mod_modEq u (10^(r+1))).mul_left 147
  have eq := congrArg (fun w : ℕ => w/10^r) h
  simpa only [pow_succ,Nat.mod_mul_right_div_self] using eq

private theorem after_zeroes (k u r : ℕ) (hr : r≤9+k) :
    let n := 7+10^(12+k)*u
    state n (12+k+r) = flow (10^k) (10^r) (u%10^r) (reversedLow u r) (reversedLow (147*u) r) := by
  let n := 7+10^(12+k)*u
  change state n (12+k+r) = _
  have hT : 0 < 10^k := by positivity
  have v0 : (10:ℕ)^(12+k)=1000000000000*10^k := by rw [pow_add];rfl
  induction r with
  | zero =>
    have cmp : n ≡ 7 [MOD 10^(12+k)] := by dsimp [n];simp [Nat.ModEq]
    simpa [reversedLow, Nat.mod_one] using (state_congr cmp).trans (seven_state k)
  | succ r ih =>
    have ih' := ih (by omega)
    let m := (10:ℕ)^r
    let V := (10:ℕ)^(12+k)
    let j := u/m%10
    have hv : 343<V := by dsimp [V];rw [v0];omega
    have ev : (10:ℕ)^(12+k+r)=V*m := pow_add _ _ _
    have hm : m*10 ∣ V := by
      change 10^r*10 ∣ (10:ℕ)^(12+k)
      rw [←pow_succ]
      exact pow_dvd_pow 10 (by omega)
    have digit : n/10^(12+k+r)%10 = j := by
      rw [ev,← Nat.div_div_eq_div_mul]
      dsimp only [n,V,j,m]
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega : 7<10^(12+k)),zero_add]
    have eqs : u%m+m*j=u%10^(r+1) := (Nat.mod_pow_succ (x:=u) (b:=10) (k:=r)).symm
    let s := u%m
    have sum : 7+1000000000000*10^k*s+(V*m)*j=7+V*(s+m*j) := by dsimp only [V];rw [v0];ring
    have cd := low_linear (t:=s+m*j) hv hm
    rw [show 12+k+(r+1)=(12+k+r)+1 by omega,next_state,ih',digit,ev]
    change child (V*m) (flow (10^k) m s (reversedLow u r) (reversedLow (147*u) r)) j = _
    simp only [child,flow,sum,cd]
    rw [show s+m*j=u%10^(r+1) from eqs]
    have hDigit := @linear_digit u r
    change 147*(u%10^(r+1))/m%10 = 147*u/10^r%10 at hDigit
    rw [hDigit,reversedLow,reversedLow,pow_succ]
    dsimp only [j,m,V]
    rw [v0]
    congr 1 <;> ring

-- Multiplication by 147 is tracked in both directions. The first entry
-- is the ordinary carry; the second is the signed difference between the
-- leading root prefix (scaled by 147) and cube prefix (scaled by 100).
-- The last entry is the position in a 292 block.
private def modes : List (ℕ × ℤ × ℕ) :=
  [(0,0,0),(29,-106,1),(135,63,2),(42,24,0),(4,40,0),(33,-66,1)]

private def carry (u r : ℕ) := 147*(u%10^r)/10^r

private def difference (u r : ℕ) : ℤ :=
  147*(reversedLow u r:ℤ) - 100*(reversedLow (147*u) r:ℤ)

private theorem carry_step (u r : ℕ) :
    let j := u/10^r%10
    carry u (r+1)=(147*j+carry u r)/10 ∧
    147*u/10^r%10=(147*j+carry u r)%10 := by
  let j := u/10^r%10
  have h : 147*(u%10^(r+1))/10^r=147*j+carry u r := by
    rw [Nat.mod_pow_succ]
    change 147*(u%10^r+10^r*j)/10^r = _
    rw [mul_add,show 147*(10^r*j)=(147*j)*10^r by ring,
      Nat.add_mul_div_right _ _ (by positivity)]
    unfold carry
    omega
  constructor
  · change 147*(u%10^(r+1))/10^(r+1) = _
    rw [show 147*(u%10^(r+1))/10^(r+1) = (147*(u%10^(r+1))/10^r)/10 by
      rw [Nat.div_div_eq_div_mul,pow_succ],h]
  · rw [←linear_digit,h]

private theorem table_modes : ∀ row ∈ modes, ∀ z : Fin 10,
    let j := z.val
    let h := (147*j+row.1)%10
    let D := 10*row.2.1+147*(j:ℤ)-100*(h:ℤ)
    (-147 : ℤ) ≤ D → D < 100 → ∃ g : Fin 3,
      ((147*j+row.1)/10,D,g.val) ∈ modes ∧ advance row.2.2 j=some g.val ∧ j≠7 := by
  decide +kernel

private theorem difference_step (u r : ℕ) :
    let j := u/10^r%10
    let h := (147*j+carry u r)%10
    difference u (r+1)=10*difference u r+147*(j:ℤ)-100*(h:ℤ) := by
  dsimp only
  simp only [difference,reversedLow,(carry_step u r).2,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem difference_bounds (k u r : ℕ) (hr : r≤9+k)
    (hg : good (10^(12+k+r)) (state (7+10^(12+k)*u) (12+k+r))) :
    -147 ≤ difference u r ∧ difference u r < 100 := by
  let W := 1000000000*(10^k*10^r)
  have hW : 0<W := by dsimp [W];positivity
  have hsq : (reversedLow u r+1)^2≤W := calc
    _ ≤ (10^r)^2 := Nat.pow_le_pow_left (reversed_bound u r) _
    _ = 10^(r+r) := by rw [pow_two,pow_add]
    _ ≤ 10^(9+k+r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = W := by dsimp [W];rw [pow_add,pow_add];ring
  have size : (10:ℕ)^(12+k+r)=1000*W := by dsimp [W];rw [pow_add,pow_add];ring
  rw [after_zeroes k u r hr,size] at hg
  obtain ⟨lo,hi⟩ := window_any (b:=reversedLow (147*u) r) hW hsq
    (by convert hg.1 using 1 <;> dsimp [flow,W] <;> ring)
    (by convert hg.2 using 1 <;> dsimp [flow,W] <;> ring)
  have li : (147:ℤ)*(reversedLow u r)<100*((reversedLow (147*u) r:ℤ)+1) := by exact_mod_cast lo
  have hi' : (100:ℤ)*(reversedLow (147*u) r)≤147*((reversedLow u r:ℤ)+1) := by exact_mod_cast hi
  unfold difference
  omega

-- Every successive digit as far as the quadratic terms can be ignored
-- belongs to the same language. It cannot be the leading 7, so the root
-- necessarily extends past this entire length.
theorem pattern_window (k u : ℕ) (hu : 0<u) (hp : OMA.S_oeis_a191355.IsPal (7+10^(12+k)*u))
    (hc : OMA.S_oeis_a191355.IsPal ((7+10^(12+k)*u)^3)) :
    hasPattern u (9+k) ∧ 12+k+(9+k)<(Nat.digits 10 (7+10^(12+k)*u)).length := by
  let n := 7+10^(12+k)*u
  have v0 : (10:ℕ)^(12+k)=1000000000000*10^k := by rw [pow_add];rfl
  have positive : 0<(10:ℕ)^k := by positivity
  have nmod : n%10=7 := by
    dsimp only [n]
    rw [v0,show 1000000000000*10^k*u=10*(100000000000*(10^k*u)) by ring]
    simp
  have ksmall : 12+k < len n := by
    apply (Nat.lt_digits_length_iff (b:=10) (k:=12+k) (by decide) n).mpr
    have h1 := Nat.mul_le_mul_left (10^(12+k)) hu
    dsimp [n];omega
  have top : n/10^(len n-1)%10=7 := by
    have m := mirror hp (show 0<len n by omega)
    change n/10^0%10=n/10^(len n-1-0)%10 at m
    simpa [nmod] using m.symm
  have cert (r : ℕ) (hr : r≤9+k) :
      12+k+r < len n ∧ ∃ g : ℕ, (carry u r, difference u r,g)∈modes ∧ parseDigits u r=some g := by
    induction r with
    | zero => exact ⟨ksmall,0,by simp [carry,difference,reversedLow,modes,Nat.mod_one],rfl⟩
    | succ r ih =>
      obtain ⟨hl,g,mode,parse⟩ := ih (by omega)
      have hgood := good_state nmod hp hc (by omega : 12+k+(r+1)≤len n)
      obtain ⟨boundL,boundU⟩ := difference_bounds k u (r+1) hr hgood
      let j := u/10^r%10
      have hj : j<10 := Nat.mod_lt _ (by decide)
      have de := difference_step u r
      rw [de] at boundL boundU
      obtain ⟨h,newMode,newParse,seven⟩ := table_modes _ mode ⟨j,hj⟩ boundL boundU
      have seen : n/10^(12+k+r)%10=j := by
        dsimp only [n,j]
        rw [pow_add 10 (12+k) r,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt (by rw [v0];omega : 7<10^(12+k)),zero_add]
      have newLen : 12+k+(r+1)<len n := by
        by_contra! last
        have idx : len n-1=12+k+r := by omega
        rw [idx,seen] at top
        exact seven top
      refine ⟨newLen,h.val,?_,?_⟩
      · rw [(carry_step u r).1,de]
        exact newMode
      · simp only [parseDigits,parse,Option.bind_some]
        exact newParse
  obtain ⟨length,g,_,out⟩ := cert (9+k) le_rfl
  exact ⟨by simp [hasPattern,out],length⟩

private def endBlock : ℕ → List ℕ
  | 1 => [9,2]
  | 2 => [2]
  | _ => []

private theorem advance_cases {p j g : ℕ} (h : advance p j = some g) :
    (p=0 ∧ j=0 ∧ g=0) ∨ (p=0 ∧ j=2 ∧ g=1) ∨
    (p=1 ∧ j=9 ∧ g=2) ∨ (p=2 ∧ j=2 ∧ g=0) := by
  unfold advance at h
  split at h <;> simp_all

private theorem extend_word {blocks : List (List ℕ)} (valid : ∀ b ∈ blocks, b=[0] ∨ b=[2,9,2])
    {v : List ℕ} (head : blocks.flatten=v) {b : List ℕ} (hb : b=[0] ∨ b=[2,9,2]) :
    (∀ t ∈ blocks++[b], t=[0] ∨ t=[2,9,2]) ∧ (blocks++[b]).flatten=v++b := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with old | latest
    · exact valid t old
    · simpa [List.mem_singleton.mp latest] using hb
  · simp [head]

-- A public description in terms of ordinary decimal digits and the two
-- allowed blocks. The certificate also handles a window ending mid-block.
theorem blocks_of_pattern {u r : ℕ} (h : hasPattern u r) :
    ∃ blocks : List (List ℕ), (∀ b ∈ blocks, b=[0] ∨ b=[2,9,2]) ∧
      ((List.range r).map fun i => u/10^i%10) <+: blocks.flatten := by
  have build (q g : ℕ) (he : parseDigits u q=some g) :
      ∃ blocks : List (List ℕ), (∀ b ∈ blocks, b=[0] ∨ b=[2,9,2]) ∧
        blocks.flatten=((List.range q).map fun i => u/10^i%10)++endBlock g := by
    induction q generalizing g with
    | zero =>
      have gz : g=0 := Option.some.inj he.symm
      subst g
      exact ⟨[],by simp,rfl⟩
    | succ q ih =>
      cases earlier : parseDigits u q with
      | none => simp [parseDigits,earlier] at he
      | some p =>
        have step : advance p (u/10^q%10)=some g := by simpa [parseDigits,earlier] using he
        obtain ⟨blocks,valid,root⟩ := ih p earlier
        rcases advance_cases step with ⟨rfl,hj,rfl⟩|⟨rfl,hj,rfl⟩|⟨rfl,hj,rfl⟩|⟨rfl,hj,rfl⟩
        · simp [endBlock] at root
          obtain ⟨ok,eq⟩ := extend_word valid root (b:=[0]) (Or.inl rfl)
          exact ⟨_,ok,by simpa [List.range_succ,hj,endBlock] using eq⟩
        · simp [endBlock] at root
          obtain ⟨ok,eq⟩ := extend_word valid root (b:=[2,9,2]) (Or.inr rfl)
          exact ⟨_,ok,by simpa [List.range_succ,hj,endBlock,List.append_assoc] using eq⟩
        · exact ⟨blocks,valid,by simpa [List.range_succ,hj,endBlock,List.append_assoc] using root⟩
        · exact ⟨blocks,valid,by simpa [List.range_succ,hj,endBlock,List.append_assoc] using root⟩
  cases e : parseDigits u r with
  | none => simp [hasPattern,e] at h
  | some g =>
    obtain ⟨blocks,ok,eq⟩ := build r g e
    exact ⟨blocks,ok,endBlock g,eq.symm⟩

private def old70 (x : ℕ) : Prop := x ∈ ([7,2007,9207] : List ℕ)

private instance (x : ℕ) : Decidable (old70 x) := by unfold old70; infer_instance

set_option maxRecDepth 8192 in
private theorem short70 : ∀ d : Fin 12, 2≤d.val →
    (frontier d.val).all excludesLast = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem reduced70 : ∀ z ∈ frontier 12, old70 (z.suffix%10000) →
    z.suffix=7 ∨ z.suffix=920000000007 ∨ dies 46 1000000000000 z=true := by decide +kernel

-- The four-digit branch leaves exactly one twelve-digit suffix. The
-- competing suffix 920000000007 survives far beyond width twelve but
-- eventually has no descendants and cannot close a finite palindrome.
theorem only_seven {n : ℕ} (hn : 1000≤n) (hr : n%10000∈([7,2007,9207] : List ℕ))
    (hp : OMA.S_oeis_a191355.IsPal n) (hc : OMA.S_oeis_a191355.IsPal (n^3)) : n%1000000000000=7 := by
  have hsm := Nat.mod_mod_of_dvd n (by decide : 10 ∣ 10000)
  have hu : n%10=7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> omega
  by_cases hl : 12≤len n
  · have cl : old70 ((state n 12).suffix%10000) := by
      change n%1000000000000%10000∈([7,2007,9207] : List ℕ)
      rwa [Nat.mod_mod_of_dvd _ (by decide : 10000 ∣ 1000000000000)]
    rcases reduced70 _ (in_frontier hu hp hc hl) cl with r | r | extinct
    · exact r
    · exact (no920 r hp hc).elim
    · exact (cannot_die hu hp hc 46 12 hl extinct).elim
  · have two : 2≤len n := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) n).mpr (by omega)
    have row := List.all_eq_true.mp (short70 ⟨len n,by omega⟩ two) _ (in_frontier hu hp hc le_rfl)
    rw [last_not_excluded n hp hc] at row
    contradiction

private theorem parse_congr {u v r : ℕ} (h : u ≡ v [MOD 10^r]) : parseDigits u r=parseDigits v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have prev := ih (h.of_dvd (pow_dvd_pow 10 (Nat.le_succ r)))
    have digit : u/10^r%10=v/10^r%10 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self v]
      exact congrArg (fun w : ℕ => w/10^r) h
    simp only [parseDigits,prev,digit]

private theorem keep_prefix {u i j : ℕ} (hi : i≤j) (h : hasPattern u j) : hasPattern u i := by
  induction j with
  | zero => simpa [show i=0 by omega] using h
  | succ j ih =>
    by_cases eq : i=j+1
    · simpa [eq] using h
    · apply ih (by omega)
      cases e : parseDigits u j with
      | none => simp [hasPattern,parseDigits,e] at h
      | some g => simp [hasPattern,e]

private instance (u r : ℕ) : Decidable (hasPattern u r) := by unfold hasPattern; infer_instance

set_option maxRecDepth 32768 in
private theorem initial_block : ∀ z : Fin 10000, z.val%10≠0 → hasPattern z.val 4 →
    z.val=292 ∨ z.val=2292 := by decide +kernel

-- If n−7 has 12+k factors of ten, the following 9+k digits can only
-- spell whole 0 and 292 blocks and possibly the beginning of a final
-- 292 block. The full root extends beyond that entire window.
theorem remaining_shape {n : ℕ} (hn : 1000≤n) (hr : n%10000∈([7,2007,9207] : List ℕ))
    (hp : OMA.S_oeis_a191355.IsPal n) (hc : OMA.S_oeis_a191355.IsPal (n^3)) : ∃ k u : ℕ,
    n=7+10^(12+k)*u ∧ hasPattern u (9+k) ∧ 21+2*k<(Nat.digits 10 n).length ∧
    (u%10000=292 ∨ u%10000=2292) := by
  have hs := only_seven hn hr hp hc
  obtain ⟨k,u,hq,hu⟩ := remove_zeroes (n/1000000000000) (by omega)
  have size : (10:ℕ)^(12+k)=1000000000000*10^k := by rw [pow_add];rfl
  have ne : n=7+10^(12+k)*u := by
    have eq := Nat.mod_add_div n 1000000000000
    rw [hs,hq] at eq
    simpa only [size,mul_assoc] using eq.symm
  obtain ⟨pat,l⟩ := pattern_window k u (by omega) (ne ▸ hp) (ne ▸ hc)
  have small := keep_prefix (by omega : 4≤9+k) pat
  have flip := @parse_congr (u%10000) u 4 (Nat.mod_modEq u _)
  have four : hasPattern (u%10000) 4 := by simpa only [hasPattern,flip] using small
  have nzero : (u%10000)%10≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10000)]
  refine ⟨k,u,ne,pat,?_,initial_block ⟨_,Nat.mod_lt _ (by decide)⟩ nzero four⟩
  rw [←ne] at l
  omega

end PalindromeCubes70

namespace OMA.R_oeis_a191355_R1_H2_R2_H1_R1

open OMA.S_oeis_a191355 (IsPal)

/-- After the maximal zero run, the next four digits read 2920 from the units end. -/
def H1 : Prop := ∀ k u : ℕ, u%10000=292 →
  (∃ blocks : List (List ℕ), (∀ b ∈ blocks, b=[0] ∨ b=[2,9,2]) ∧
    ((List.range (9+k)).map fun i => u/10^i%10) <+: blocks.flatten) →
  21+2*k<(Nat.digits 10 (7+10^(12+k)*u)).length →
  IsPal (7+10^(12+k)*u) → ¬ IsPal ((7+10^(12+k)*u)^3)

/-- After the maximal zero run, the next four digits read 2922 from the units end. -/
def H2 : Prop := ∀ k u : ℕ, u%10000=2292 →
  (∃ blocks : List (List ℕ), (∀ b ∈ blocks, b=[0] ∨ b=[2,9,2]) ∧
    ((List.range (9+k)).map fun i => u/10^i%10) <+: blocks.flatten) →
  21+2*k<(Nat.digits 10 (7+10^(12+k)*u)).length →
  IsPal (7+10^(12+k)*u) → ¬ IsPal ((7+10^(12+k)*u)^3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1_H2_R2.H1 := by
  intro h1 h2 n hn hr hp hc
  obtain ⟨k,u,ne,pat,len,first|second⟩ := PalindromeCubes70.remaining_shape hn hr hp hc
  · exact h1 k u first (PalindromeCubes70.blocks_of_pattern pat) (ne ▸ len) (ne ▸ hp) (ne ▸ hc)
  · exact h2 k u second (PalindromeCubes70.blocks_of_pattern pat) (ne ▸ len) (ne ▸ hp) (ne ▸ hc)

end OMA.R_oeis_a191355_R1_H2_R2_H1_R1
