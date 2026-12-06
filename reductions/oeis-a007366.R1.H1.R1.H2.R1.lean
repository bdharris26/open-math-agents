import OMAReductions.R_oeis_a007366_R1_H1_R1

/-!
# A one-exception prime-square rule for an exact two-point totient fiber

If x<y are the only preimages of k, a prime p with (p-1)² dividing x must
either have its square dividing x or satisfy (p-1)y=px. The latter equation
determines p uniquely because p(y-x)=y.

In the registered branch 8 and 9 divide x. When 5² divides x, two disjoint
lists of primes can be built from the seed squares 2²,3²,5². At most one
list can contain the exceptional prime, so one whole list is forced. When
5² does not divide x, inserting 5 fixes the exceptional ratio 5/4. Inserting
13 would give the different ratio 13/12, so 13² must divide x. The given
7² and these seed squares allow another list of forced primes. For each list
the product of the totients of the new prime squares exceeds 10^1000.

The starting case and its elementary exchanges are due to @xJayyman.
The prime-square method for a singleton fiber is classical, see Ford,
The Distribution of Totients, section 7.3, Lemma 7.2.
https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf
The Lucas verifier comes from @BulletproofXXII's merged A067874 reduction.
The 2,3,7,13 certificate is shared with our complementary four-divisibility
branch. The disjoint chains and the one-exception conclusion are specific
to this reduction.
-/

namespace TwoTotientEight

private def onlyPair (x y : ℕ) : Prop :=
  ∀ z, Nat.totient z = Nat.totient x → z = x ∨ z = y

private theorem totient_of_dvd {a b : ℕ} (ha : 0 < a) (h : a ∣ b) :
    (a*b).totient = a*b.totient := by
  have e := Nat.totient_gcd_mul_totient_mul a b
  rw [Nat.gcd_eq_left h, mul_assoc] at e
  simpa [(Nat.totient_pos.2 ha).ne', mul_comm] using e

private theorem exclude_small {x y z : ℕ} (h : onlyPair x y) (hxy : x<y)
    (he : z.totient = x.totient) (hz : z<x) : False := by
  rcases h z he with h|h <;> omega

/-- Removing a prime of exponent one in the smaller preimage gives a smaller
preimage whenever its predecessor divides the remaining cofactor. -/
private theorem square_of_dvd {x y p : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hp : Nat.Prime p) (hp1 : p-1 ∣ x) (hpx : p ∣ x) : p*p ∣ x := by
  by_contra hn
  obtain ⟨c,hc⟩ := hpx
  have hpc : ¬ p ∣ c := by
    rintro ⟨d,hd⟩
    exact hn ⟨d, by rw [hc,hd,mul_assoc]⟩
  have hpred : Nat.Coprime (p-1) p := by
    have he : p-1+1=p := by have := hp.two_le; omega
    nth_rw 2 [←he]
    simp
  have hac : p-1 ∣ c := hpred.dvd_of_dvd_mul_left (hc ▸ hp1)
  have pcpos : 0 < c := by
    by_contra hh
    have : c = 0 := by omega
    simp [this] at hpc
  have ep : Nat.totient x = (p-1)*c.totient := by
    rw [hc,Nat.totient_mul_of_prime_of_not_dvd hp hpc]
  apply exclude_small pair hxy ((totient_of_dvd (by have := hp.two_le; omega) hac).trans ep.symm)
  rw [hc]
  exact Nat.mul_lt_mul_of_pos_right (by have := hp.two_le; omega) pcpos

/-- This is the only possible larger preimage produced by inserting p in x. -/
private def exceptional (x y p : ℕ) : Prop := 0<p ∧ (p-1)*y = p*x

private theorem exceptional_unique {x y p q : ℕ} (hxy : x<y)
    (hp : exceptional x y p) (hq : exceptional x y q) : p=q := by
  have eqn {n : ℕ} (h : exceptional x y n) : n*(y-x)=y := by
    obtain ⟨hpos,he⟩ := h
    have add : (n-1)*y+y=n*y := by
      rw [←Nat.succ_mul, show (n-1).succ=n by omega]
    rw [Nat.mul_sub]
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<y-x) ((eqn hp).trans (eqn hq).symm)

private theorem exchange {x y p c : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hx : 0<x) (hp : Nat.Prime p) (hc : x=(p-1)*c)
    (he : x.totient=(p-1)*c.totient) : p*p ∣ x ∨ exceptional x y p := by
  by_cases prime_in : p∣x
  · exact Or.inl (square_of_dvd pair hxy hp ⟨c,hc⟩ prime_in)
  right
  have hpc : ¬p∣c := fun h => prime_in (hc ▸ dvd_mul_of_dvd_right h _)
  have hcpos : 0<c := by
    by_contra! h
    simp [show c=0 by omega] at hc
    omega
  have larger : x<p*c := hc ▸ Nat.mul_lt_mul_of_pos_right (by have := hp.two_le; omega) hcpos
  have val : (p*c).totient=x.totient := (Nat.totient_mul_of_prime_of_not_dvd hp hpc).trans he.symm
  have eqy := (pair _ val).resolve_left (by omega)
  refine ⟨hp.pos,?_⟩
  rw [←eqy,hc]
  ring

private theorem square_or_ratio {x y p : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hx : 0<x) (hp : p.Prime) (hdiv : (p-1)*(p-1) ∣ x) :
    p*p ∣ x ∨ exceptional x y p := by
  obtain ⟨d,hd⟩ := hdiv
  have hc : x=(p-1)*((p-1)*d) := by simpa [mul_assoc] using hd
  apply exchange pair hxy hx hp hc
  rw [hc]
  exact totient_of_dvd (by have := hp.two_le; omega) (dvd_mul_right _ _)

/-- With an extra factor of 2 inside p-1, a single extra power of 2 beyond
the square of b suffices. This gives the exchanges 5/4 and 13/12. -/
private theorem extra_two {x y p b : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hx : 0<x) (hp : p.Prime) (he : p-1=2*b) (hb : 0<b) (h2 : 2∣b)
    (hd : 2*b*b ∣ x) : p*p ∣ x ∨ exceptional x y p := by
  obtain ⟨d,hd⟩ := hd
  have hc : x=(p-1)*(b*d) := by simpa [he,mul_assoc] using hd
  apply exchange pair hxy hx hp hc
  rw [hc,he,mul_assoc,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_left h2 _),
    totient_of_dvd hb (dvd_mul_right _ _),mul_assoc]

private theorem grow {x y p d : ℕ} (pair : onlyPair x y) (hxy : x<y) (hx : 0<x)
    (hp : p.Prime) (hc : Nat.Coprime d p) (hpred : p-1∣d) (hd : d*d∣x)
    (clear : ¬ exceptional x y p) : (p*d)*(p*d) ∣ x := by
  have hs := (square_or_ratio pair hxy hx hp ((Nat.mul_dvd_mul hpred hpred).trans hd)).resolve_right clear
  have cop : Nat.Coprime (p*p) (d*d) :=
    (hc.symm.mul_right hc.symm).mul_left (hc.symm.mul_right hc.symm)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using cop.mul_dvd_of_dvd_of_dvd hs hd

private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)

private def ladderCheck : List ℕ → List PrimeEntry → Bool
  | _, [] => true
  | known, e::es =>
    verifyPrimeEntry known e &&
      decide (Nat.Coprime known.prod e.p ∧ e.p-1 ∣ known.prod) &&
      ladderCheck (e.p::known) es

private theorem totient_square_mul {p d : ℕ} (hp : p.Prime) (hc : Nat.Coprime d p) :
    ((p*d)^2).totient = p*(p-1)*(d^2).totient := by
  rw [mul_pow, Nat.totient_mul ((hc.symm.pow_left 2).pow_right 2),
    Nat.totient_prime_pow hp (by decide : 0<2)]
  simp

private theorem ladder_sound {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hx : 0<x) {known : List ℕ} {es : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (clear : ∀ p ∈ es.map PrimeEntry.p, ¬ exceptional x y p)
    (valid : ladderCheck known es = true) :
    ((es.map PrimeEntry.p).prod*known.prod)^2 ∣ x ∧
    (((es.map PrimeEntry.p).prod*known.prod)^2).totient =
      (es.map (fun e => e.p*(e.p-1))).prod * (known.prod^2).totient := by
  induction es generalizing known with
  | nil => simpa [pow_two] using hd
  | cons e es ih =>
    simp only [ladderCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    have prime := verifyPrimeEntry_sound known e hk valid.1.1
    obtain ⟨hcop,hpred⟩ := valid.1.2
    have next := grow pair hxy hx prime hcop hpred hd (clear e.p (by simp))
    have primes : ∀ p ∈ e.p::known, Nat.Prime p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact prime
      · exact hk p h
    obtain ⟨divisor,totient⟩ := ih primes (by simpa using next) (fun p h => clear p (List.mem_cons_of_mem _ h)) valid.2
    constructor
    · simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using divisor
    · simp only [List.prod_cons,totient_square_mul prime hcop] at totient
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using totient

private theorem bound_value {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (hx : 0<x) {known : List ℕ} {es : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (clear : ∀ p ∈ es.map PrimeEntry.p, ¬ exceptional x y p)
    (valid : ladderCheck known es = true)
    (size : 10^1000 < (es.map (fun e => e.p*(e.p-1))).prod) : 10^1000 < x.totient := by
  obtain ⟨divisor,totient⟩ := ladder_sound pair hxy hx hk hd clear valid
  have h := Nat.totient_dvd_of_dvd divisor
  rw [totient] at h
  exact size.trans_le (Nat.le_of_dvd (Nat.totient_pos.mpr hx) ((dvd_mul_right _ _).trans h))


private def leftLadder : List PrimeEntry := [
  ⟨31, 3, [2, 5, 3]⟩,
  ⟨311, 17, [2, 31, 5]⟩,
  ⟨57847, 3, [2, 311, 3, 31]⟩,
  ⟨1867, 2, [2, 311, 3]⟩,
  ⟨18671, 7, [2, 1867, 5]⟩,
  ⟨5400213331, 7, [2, 18671, 3, 5, 31, 311]⟩,
  ⟨18753893257176787, 2, [2, 5400213331, 3, 31, 18671]⟩,
  ⟨1874316843350143, 3, [2, 5400213331, 3, 57847]⟩,
  ⟨32401279987, 2, [2, 5400213331, 3]⟩,
  ⟨1881438968761931471, 7, [2, 32401279987, 5, 311, 18671]⟩,
  ⟨10044396795971, 2, [2, 32401279987, 5, 31]⟩,
  ⟨1875389325775745411, 6, [2, 10044396795971, 5, 18671]⟩,
  ⟨968380295099564111, 7, [2, 10044396795971, 5, 31, 311]⟩,
  ⟨9341289020253031, 3, [2, 10044396795971, 3, 5, 31]⟩,
  ⟨622752601350203, 2, [2, 10044396795971, 31]⟩,
  ⟨20088793591943, 5, [2, 10044396795971]⟩,
  ⟨75011555272315163, 2, [2, 20088793591943, 1867]⟩,
  ⟨150023110544630327, 5, [2, 75011555272315163]⟩,
  ⟨602663807758291, 10, [2, 20088793591943, 3, 5]⟩,
  ⟨374856888425657003, 2, [2, 602663807758291, 311]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨1237756955011868743, 22, [2, 11, 3, 31, 18671, 32401279987]⟩,
  ⟨618524558324636371, 7, [2, 11, 3, 5, 57847, 32401279987]⟩,
  ⟨412342577268222019, 2, [2, 11, 3, 311, 20088793591943]⟩,
  ⟨344912003465903171, 6, [2, 11, 5, 311, 1867, 5400213331]⟩,
  ⟨205508358445566991, 3, [2, 11, 3, 5, 622752601350203]⟩,
  ⟨199638218550301411, 2, [2, 11, 3, 5, 18671, 32401279987]⟩,
  ⟨102754179222783331, 2, [2, 11, 3, 5, 31, 10044396795971]⟩,
  ⟨13796718639696719, 11, [2, 11, 311, 1867, 18671, 57847]⟩,
  ⟨2209767295113731, 10, [2, 11, 5, 20088793591943]⟩,
  ⟨662930188534087, 6, [2, 11, 3, 10044396795971]⟩,
  ⟨184741298053511, 11, [2, 11, 5, 311, 5400213331]⟩,
  ⟨171809407189765231, 3, [2, 184741298053511, 3, 5, 31]⟩,
  ⟨12192925671531727, 3, [2, 184741298053511, 3, 11]⟩,
  ⟨1108447788321067, 2, [2, 184741298053511, 3]⟩,
  ⟨1030856443138592311, 3, [2, 1108447788321067, 3, 5, 31]⟩,
  ⟨22169339003263, 6, [2, 11, 3, 311, 18671, 57847]⟩]

private theorem leftLadder_valid : ladderCheck [2, 3, 5] leftLadder = true := by decide +kernel

private theorem leftLadder_size : 10^1000 < (leftLadder.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private def rightLadder : List PrimeEntry := [
  ⟨7, 3, [2, 3]⟩,
  ⟨211, 2, [2, 7, 3, 5]⟩,
  ⟨14771, 2, [2, 211, 5, 7]⟩,
  ⟨93500431, 3, [2, 14771, 3, 5, 211]⟩,
  ⟨12239262705159463, 3, [2, 93500431, 3, 7, 211, 14771]⟩,
  ⟨856748389361162411, 2, [2, 12239262705159463, 5, 7]⟩,
  ⟨3927018103, 6, [2, 93500431, 3, 7]⟩,
  ⟨1740179531982391, 3, [2, 3927018103, 3, 5, 14771]⟩,
  ⟨116011968798827, 2, [2, 3927018103, 14771]⟩,
  ⟨34801234428787, 5, [2, 3927018103, 3, 7, 211]⟩,
  ⟨824673801631, 6, [2, 3927018103, 3, 5, 7]⟩,
  ⟨5220185164324231, 3, [2, 824673801631, 3, 5, 211]⟩,
  ⟨173181498342511, 3, [2, 824673801631, 3, 5, 7]⟩,
  ⟨57727166114171, 2, [2, 824673801631, 5, 7]⟩,
  ⟨39270181031, 7, [2, 3927018103, 5]⟩,
  ⟨235621086187, 2, [2, 39270181031, 3]⟩,
  ⟨298296295112743, 5, [2, 235621086187, 3, 211]⟩,
  ⟨2356210861871, 11, [2, 235621086187, 5]⟩,
  ⟨2436251344848757871, 7, [2, 2356210861871, 5, 7, 14771]⟩,
  ⟨494804280992911, 6, [2, 2356210861871, 3, 5, 7]⟩,
  ⟨935004311, 13, [2, 93500431, 5]⟩,
  ⟨966766407444671, 11, [2, 935004311, 5, 7, 14771]⟩,
  ⟨138109486777811, 2, [2, 935004311, 5, 14771]⟩,
  ⟨41430041020411, 3, [2, 935004311, 3, 5, 7, 211]⟩,
  ⟨414300410204111, 13, [2, 41430041020411, 5]⟩,
  ⟨620383, 3, [2, 14771, 3, 7]⟩,
  ⟨2923506326240233187, 2, [2, 620383, 2356210861871]⟩,
  ⟨1713499542557667803, 2, [2, 620383, 7, 211, 935004311]⟩,
  ⟨877051897871697727, 5, [2, 620383, 3, 235621086187]⟩,
  ⟨341075738059768223, 7, [2, 620383, 7, 39270181031]⟩,
  ⟨102322721415324859, 7, [2, 620383, 3, 7, 3927018103]⟩,
  ⟨2436255271173067, 2, [2, 620383, 3, 7, 93500431]⟩,
  ⟨1924372231531, 3, [2, 620383, 3, 5, 7, 14771]⟩,
  ⟨18327354587, 2, [2, 620383, 14771]⟩,
  ⟨130280431, 3, [2, 620383, 3, 5, 7]⟩,
  ⟨1924241965871, 7, [2, 130280431, 5, 7, 211]⟩,
  ⟨1193765079270982723, 2, [2, 1924241965871, 3, 7, 14771]⟩,
  ⟨12180451643963431, 3, [2, 1924241965871, 3, 5, 211]⟩,
  ⟨852631615077440171, 2, [2, 12180451643963431, 5, 7]⟩]

private theorem rightLadder_valid : ladderCheck [2, 3, 5] rightLadder = true := by decide +kernel

private theorem rightLadder_size : 10^1000 < (rightLadder.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private def noFiveLadder : List PrimeEntry := [
  ⟨547, 2, [2, 13, 3, 7]⟩,
  ⟨42667, 7, [2, 547, 3, 13]⟩,
  ⟨79, 3, [2, 13, 3]⟩,
  ⟨1840398379, 3, [2, 79, 3, 7, 13, 42667]⟩,
  ⟨1804016754427682383, 6, [2, 1840398379, 3, 7, 547, 42667]⟩,
  ⟨141569107, 3, [2, 79, 3, 7, 42667]⟩,
  ⟨37220507842529779, 10, [2, 141569107, 3, 13, 79, 42667]⟩,
  ⟨36705754924747, 2, [2, 141569107, 3, 79, 547]⟩,
  ⟨6106441861339, 2, [2, 141569107, 3, 7, 13, 79]⟩,
  ⟨1823762139191228419, 2, [2, 6106441861339, 3, 7, 13, 547]⟩,
  ⟨77296732423, 5, [2, 141569107, 3, 7, 13]⟩,
  ⟨3297942385559719, 3, [2, 77296732423, 3, 13, 547]⟩,
  ⟨20224159, 3, [2, 79, 3, 42667]⟩,
  ⟨120250877437152547, 3, [2, 20224159, 3, 7, 141569107]⟩,
  ⟨68167833463627, 2, [2, 20224159, 3, 13, 79, 547]⟩,
  ⟨2908448782559109583, 5, [2, 68167833463627, 3, 13, 547]⟩,
  ⟨226180871432314387, 3, [2, 68167833463627, 3, 7, 79]⟩,
  ⟨36241976066227, 5, [2, 20224159, 3, 7, 42667]⟩,
  ⟨872348874307, 2, [2, 20224159, 3, 7, 13, 79]⟩,
  ⟨1583266100027992423, 3, [2, 872348874307, 3, 7, 79, 547]⟩,
  ⟨464629828867, 2, [2, 20224159, 3, 7, 547]⟩,
  ⟨6163, 3, [2, 79, 3, 13]⟩,
  ⟨2520710145817999207, 3, [2, 6163, 3, 68167833463627]⟩,
  ⟨1357305405607294567, 3, [2, 6163, 3, 36705754924747]⟩,
  ⟨414810125778565843, 2, [2, 6163, 3, 13, 42667, 20224159]⟩,
  ⟨2488860754671395059, 2, [2, 414810125778565843, 3]⟩,
  ⟨260579728069416799, 3, [2, 6163, 3, 7, 547, 1840398379]⟩,
  ⟨225804007151477827, 7, [2, 6163, 3, 79, 77296732423]⟩,
  ⟨11185512199, 3, [2, 6163, 3, 7, 79, 547]⟩,
  ⟨141588763, 2, [2, 6163, 3, 7, 547]⟩,
  ⟨257752463260795387, 2, [2, 141588763, 3, 13, 547, 42667]⟩,
  ⟨19827112558522723, 2, [2, 141588763, 3, 547, 42667]⟩,
  ⟨832738727457954367, 3, [2, 19827112558522723, 3, 7]⟩,
  ⟨477241066810483, 3, [2, 141588763, 3, 13, 79, 547]⟩,
  ⟨6107289703243, 3, [2, 141588763, 3, 7, 13, 79]⟩,
  ⟨1824015357349960867, 2, [2, 6107289703243, 3, 7, 13, 547]⟩,
  ⟨37633119151383367, 3, [2, 6107289703243, 3, 13, 79]⟩]

private theorem noFiveLadder_valid : ladderCheck [2, 3, 7, 13] noFiveLadder = true := by decide +kernel

private theorem noFiveLadder_size : 10^1000 < (noFiveLadder.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private theorem disjoint_ladders : ∀ p ∈ leftLadder.map PrimeEntry.p,
    ∀ q ∈ rightLadder.map PrimeEntry.p, p≠q := by decide +kernel

private theorem avoids_five : ∀ p ∈ noFiveLadder.map PrimeEntry.p, p≠5 := by decide +kernel

private theorem get_pair {k x y : ℕ} (hxy : x<y) (fiber : {m : ℕ | m.totient=k}={x,y}) :
    onlyPair x y ∧ 0<x ∧ x.totient=k := by
  have mem : ∀ m : ℕ, m.totient=k ↔ m=x ∨ m=y := fun m => by
    simpa using Set.ext_iff.1 fiber m
  have hx := (mem x).2 (Or.inl rfl)
  have hy := (mem y).2 (Or.inr rfl)
  refine ⟨fun z hz => (mem z).1 (hz.trans hx),?_,hx⟩
  by_contra! hh
  rw [show x=0 by omega,Nat.totient_zero] at hx
  rw [←hx,Nat.totient_eq_zero] at hy
  omega

end TwoTotientEight

namespace OMA.R_oeis_a007366_R1_H1_R1_H2_R1

/-- The 5² branch, with at most one exceptional prime for the square rule. -/
def H1 : Prop := ∀ k x y : ℕ, x<y → 8∣x → 4∣y → 9∣x → 25∣x → 10^1000<k →
    (∀ p : ℕ, p.Prime → (p-1)^2∣x → p^2∣x ∨ (p-1)*y=p*x) →
    {m : ℕ | m.totient=k} ≠ {x,y}

/-- If 5 is missing, y=5x/4 fixes the exception, and 13² divides x. -/
def H2 : Prop := ∀ k x y : ℕ, x<y → 8∣x → 4∣y → ¬5∣x → (2*3*7*13)^2∣x →
    4*y=5*x → 10^1000<k →
    (∀ p : ℕ, p.Prime → p≠5 → (p-1)^2∣x → p^2∣x) →
    {m : ℕ | m.totient=k} ≠ {x,y}

open TwoTotientEight

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H1_R1.H2 := by
  intro one two k x y hxy h8 h4y h9 seeds fiber
  obtain ⟨pair,hx,hvalue⟩ := get_pair hxy fiber
  have h4 : 4∣x := dvd_trans (by decide : 4∣8) h8
  have h36 : 36∣x := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
  have rule {p : ℕ} (hp : p.Prime) (hd : (p-1)^2∣x) : p^2∣x ∨ exceptional x y p := by
    simpa only [pow_two] using square_or_ratio pair hxy hx hp (by simpa only [pow_two] using hd)
  by_cases h25 : 25∣x
  · have hd := (show Nat.Coprime 36 25 by decide).mul_dvd_of_dvd_of_dvd h36 h25
    have hk : ∀ p ∈ ([2,3,5] : List ℕ), p.Prime := by decide
    have lower : 10^1000 < x.totient := by
      by_cases clear : ∀ p ∈ leftLadder.map PrimeEntry.p, ¬ exceptional x y p
      · exact bound_value pair hxy hx hk hd clear leftLadder_valid leftLadder_size
      · push Not at clear
        obtain ⟨p,hp,er⟩ := clear
        have remaining : ∀ q ∈ rightLadder.map PrimeEntry.p, ¬ exceptional x y q :=
          fun q hq eqr => disjoint_ladders p hp q hq (exceptional_unique hxy er eqr)
        exact bound_value pair hxy hx hk hd remaining rightLadder_valid rightLadder_size
    apply one k x y hxy h8 h4y h9 h25 (hvalue ▸ lower) _ fiber
    exact fun p hp hd => (rule hp hd).imp_right And.right
  · have h49 := seeds.resolve_left h25
    have h5 : ¬ 5∣x := fun h => h25 (square_of_dvd (p:=5) pair hxy (by decide) h4 h)
    have er5 : exceptional x y 5 :=
      (extra_two (p:=5) (b:=2) pair hxy hx (by decide) (by decide) (by decide) (by decide) h8).resolve_left h25
    have other {p} (hp : p≠5) : ¬ exceptional x y p := fun er => hp (exceptional_unique hxy er er5)
    have h72 := (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd h8 h9
    have h13 := (extra_two (p:=13) (b:=6) pair hxy hx (by decide) (by decide)
      (by decide) (by decide) h72).resolve_right (other (by decide))
    have hd1 := (show Nat.Coprime 36 49 by decide).mul_dvd_of_dvd_of_dvd h36 h49
    have hd := (show Nat.Coprime (36*49) (13*13) by decide).mul_dvd_of_dvd_of_dvd hd1 h13
    have hk : ∀ p ∈ ([2,3,7,13] : List ℕ), p.Prime := by decide
    have lower := bound_value pair hxy hx hk hd (fun p h => other (avoids_five p h)) noFiveLadder_valid noFiveLadder_size
    apply two k x y hxy h8 h4y h5 hd er5.2 (hvalue ▸ lower) _ fiber
    exact fun p hp ne hd => (rule hp hd).resolve_right (other ne)

end OMA.R_oeis_a007366_R1_H1_R1_H2_R1
