import OMAReductions.R_oeis_a007366_R1

/-!
# The two-preimage totient conjecture through 10^1000

If a natural number k has exactly two distinct totient preimages x<y, and
k≤10^1000, then y=2x. The final declaration is A007366Bounded.main.

The proof combines three sets of prime-square certificates with @loopstudioapp's
parity reduction (A007366.R1) and @xJayyman's reduction for 3∣x
(A007366.R1.H1.R1). The fixed-ratio prime exchanges are due to @strickvl
(A007366.R1.H2.R1, PR #114475) and @minimumnz (desk note #464991).
The modular-exponentiation/Lucas verifier comes from @BulletproofXXII's
A067874.R1. The prime-square approach for singleton fibers is discussed in
Kevin Ford, The Distribution of Totients, section 7.3, Lemma 7.2.
The three quantitative branch certificates and their assembly were developed
for bdharris26's arithmetic lane on 6 December 2026.
-/

namespace A007366Certificate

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
      decide (5 ≤ e.p ∧ Nat.Coprime known.prod e.p ∧ e.p-1 ∣ known.prod) &&
      ladderCheck (e.p::known) es

private theorem totient_square_mul {p d : ℕ} (hp : p.Prime) (hc : Nat.Coprime d p) :
    ((p*d)^2).totient = p*(p-1)*(d^2).totient := by
  rw [mul_pow, Nat.totient_mul ((hc.symm.pow_left 2).pow_right 2),
    Nat.totient_prime_pow hp (by decide : 0<2)]
  simp

private theorem ladder_sound {x : ℕ}
    {known : List ℕ} {es : List PrimeEntry}
    (force : ∀ p ∈ es.map PrimeEntry.p, p.Prime → 5≤p → (p-1)^2∣x → p^2∣x)
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (valid : ladderCheck known es = true) :
    ((es.map PrimeEntry.p).prod*known.prod)^2 ∣ x ∧
    (((es.map PrimeEntry.p).prod*known.prod)^2).totient =
      (es.map (fun e => e.p*(e.p-1))).prod * (known.prod^2).totient := by
  induction es generalizing known with
  | nil => simpa [pow_two] using hd
  | cons e es ih =>
    simp only [ladderCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    have prime := verifyPrimeEntry_sound known e hk valid.1.1
    obtain ⟨hsmall,hcop,hpred⟩ := valid.1.2
    have predSquare : (e.p-1)^2∣x := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul hpred hpred).trans hd
    have square := force e.p (by simp) prime hsmall predSquare
    have cop := (hcop.symm.pow_left 2).pow_right 2
    have next : (e.p*known.prod)*(e.p*known.prod)∣x := by
      simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using
        cop.mul_dvd_of_dvd_of_dvd square (by simpa only [pow_two] using hd)
    have primes : ∀ p ∈ e.p::known, Nat.Prime p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact prime
      · exact hk p h
    obtain ⟨divisor,totient⟩ := ih (fun p h => force p (List.mem_cons_of_mem _ h)) primes (by simpa using next) valid.2
    constructor
    · simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using divisor
    · simp only [List.prod_cons,totient_square_mul prime hcop] at totient
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using totient

private theorem bound_value {x : ℕ} (hx : 0<x)
    {known : List ℕ} {es : List PrimeEntry}
    (force : ∀ p ∈ es.map PrimeEntry.p, p.Prime → 5≤p → (p-1)^2∣x → p^2∣x)
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (valid : ladderCheck known es = true)
    (size : 10^1000 < (es.map (fun e => e.p*(e.p-1))).prod) : 10^1000 < x.totient := by
  obtain ⟨divisor,totient⟩ := ladder_sound force hk hd valid
  have h := Nat.totient_dvd_of_dvd divisor
  rw [totient] at h
  exact size.trans_le (Nat.le_of_dvd (Nat.totient_pos.mpr hx) ((dvd_mul_right _ _).trans h))


private def thirteenLadder : List PrimeEntry := [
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

end A007366Certificate

namespace TotientTwoPreimages

open A007366Certificate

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

private theorem exclude_residue {x y z : ℕ} (h : onlyPair x y) (hx : 4∣x) (hy : 4∣y)
    (he : z.totient = x.totient) (hz : ¬4∣z) : False := by
  rcases h z he with h|h <;> subst z <;> contradiction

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

/-- The extra solution made by introducing p can be larger than x.  It still
misses both allowed inputs, since the operation has removed a factor 2. -/
private theorem force_from_factor {x y p c : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) (hp : Nat.Prime p)
    (h2 : 2 ∣ p-1) (hcop : Nat.Coprime 4 p) (hc : x=(p-1)*c)
    (he : x.totient=(p-1)*c.totient) : p*p ∣ x := by
  apply square_of_dvd pair hxy hp ⟨c,hc⟩
  by_contra hn
  have hpc : ¬p∣c := fun h => hn (hc ▸ (dvd_mul_of_dvd_right h _))
  have hc4 : ¬4∣p*c := by
    intro h
    have hc4 : 4∣c := hcop.dvd_of_dvd_mul_left h
    exact h8x (hc ▸ (show 2*4∣(p-1)*c from Nat.mul_dvd_mul h2 hc4))
  apply exclude_residue pair h4x h4y _ hc4
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hpc,he]

private theorem force_square {x y p : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) (hp : Nat.Prime p)
    (h2 : 2 ∣ p-1) (hcop : Nat.Coprime 4 p) (hpx : (p-1)*(p-1) ∣ x) : p*p ∣ x := by
  obtain ⟨d,hd⟩ := hpx
  have hc : x=(p-1)*((p-1)*d) := by simpa [mul_assoc] using hd
  apply force_from_factor pair hxy h4x h8x h4y hp h2 hcop hc
  rw [hc]
  exact totient_of_dvd (by have := hp.two_le; omega) (dvd_mul_right _ _)

private theorem base_thirteen {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) (h9 : 9∣x) (h27 : ¬27∣x) : 169∣x := by
  apply square_of_dvd (p:=13) pair hxy (by decide) (by omega)
  by_contra hn
  obtain ⟨c,hc⟩ : 36∣x := by omega
  have hc2 : ¬2∣c := by omega
  have hc3 : ¬3∣c := by omega
  have hc13 : ¬13∣c := by omega
  have he : (36*c).totient = 12*c.totient := by
    rw [show 36*c=2*(2*(3*(3*c))) by ring,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by omega),
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3]
    ring
  apply exclude_residue pair h4x h4y (z:=13*c) _ (by omega)
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide) hc13,hc,he]

/-- When 3 divides b, the exchange for p = 3b+1 already works as soon
as 3b² divides x. This supplies 19 and 127 on the branch 27 dividing x. -/
private theorem extra_three {x y p b : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) (hp : Nat.Prime p)
    (h2 : 2∣p-1) (hcop : Nat.Coprime 4 p) (he : p-1 = 3*b)
    (hb : 0 < b) (h3 : 3∣b) (hd : 3*b*b ∣ x) : p*p ∣ x := by
  obtain ⟨d,hd⟩ := hd
  have hc : x=(p-1)*(b*d) := by simpa [he,mul_assoc] using hd
  apply force_from_factor pair hxy h4x h8x h4y hp h2 hcop hc
  rw [hc,he,mul_assoc,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_left h3 _),
    totient_of_dvd hb (dvd_mul_right _ _), mul_assoc]

private theorem closure {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) :
    ∀ p : ℕ, p.Prime → 2<p → (p-1)^2∣x → p^2∣x := by
  intro p hp hgt hdiv
  have odd := hp.odd_of_ne_two (by omega)
  have cp2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr odd
  obtain ⟨r,hr⟩ := odd
  simpa only [pow_two] using force_square pair hxy h4x h8x h4y hp
    (by omega) (cp2.mul_left cp2) (by simpa only [pow_two] using hdiv)

private theorem bound_value {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) {known : List ℕ} {es : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (valid : ladderCheck known es = true)
    (size : 10^1000 < (es.map (fun e => e.p*(e.p-1))).prod) : 10^1000 < x.totient := by
  have hx : 0<x := by
    by_contra! h
    exact h8x (by simp [show x=0 by omega])
  exact A007366Certificate.bound_value hx
    (fun p _ hp hsmall hdiv => closure pair hxy h4x h8x h4y p hp (by omega) hdiv)
    hk hd valid size

private theorem branch13_checked : ladderCheck [2, 3, 7, 13] thirteenLadder = true := by decide +kernel

private theorem branch13_size : 10^1000 < (thirteenLadder.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private def branch19 : List PrimeEntry := [
  ⟨101347, 2, [2, 127, 3, 7, 19]⟩,
  ⟨540584899, 3, [2, 101347, 3, 7, 127]⟩,
  ⟨2301039625876027, 3, [2, 540584899, 3, 7, 101347]⟩,
  ⟨14479, 3, [2, 127, 3, 19]⟩,
  ⟨8804419279, 3, [2, 14479, 3, 101347]⟩,
  ⟨11554243, 3, [2, 14479, 3, 7, 19]⟩,
  ⟨712049618510116099, 2, [2, 11554243, 3, 19, 540584899]⟩,
  ⟨610370398940704783, 5, [2, 11554243, 3, 8804419279]⟩,
  ⟨133500519748807, 3, [2, 11554243, 3, 7, 19, 14479]⟩,
  ⟨61630332163, 2, [2, 11554243, 3, 7, 127]⟩,
  ⟨262334069496389563, 2, [2, 61630332163, 3, 7, 101347]⟩,
  ⟨11032999, 3, [2, 14479, 3, 127]⟩,
  ⟨14532486466982299, 3, [2, 11032999, 3, 19, 11554243]⟩,
  ⟨5964272639049103, 6, [2, 11032999, 3, 7, 127, 101347]⟩,
  ⟨2312814062119039, 3, [2, 11032999, 3, 19, 127, 14479]⟩,
  ⟨1845625621570993123, 3, [2, 2312814062119039, 3, 7, 19]⟩,
  ⟨463385959, 6, [2, 11032999, 3, 7]⟩,
  ⟨281793342615163, 2, [2, 463385959, 3, 7, 14479]⟩,
  ⟨2471700705307, 3, [2, 463385959, 3, 7, 127]⟩,
  ⟨250496979680043223, 3, [2, 2471700705307, 3, 7, 19, 127]⟩,
  ⟨369781995283, 2, [2, 463385959, 3, 7, 19]⟩,
  ⟨1972417162839523, 2, [2, 369781995283, 3, 7, 127]⟩,
  ⟨19462210279, 6, [2, 463385959, 3, 7]⟩,
  ⟨1690760055777847, 3, [2, 19462210279, 3, 14479]⟩,
  ⟨1349226524510721907, 2, [2, 1690760055777847, 3, 7, 19]⟩,
  ⟨281773880419363, 2, [2, 19462210279, 3, 19, 127]⟩,
  ⟨43, 3, [2, 7, 3]⟩,
  ⟨4374061858238521327, 3, [2, 43, 3, 19, 101347, 8804419279]⟩,
  ⟨1611576116374867063, 3, [2, 43, 3, 7, 14479, 61630332163]⟩,
  ⟨1611496474087876279, 3, [2, 43, 3, 7, 101347, 8804419279]⟩,
  ⟨1538782343721182059, 2, [2, 43, 3, 11032999, 540584899]⟩,
  ⟨230225180345351143, 5, [2, 43, 3, 7, 11032999, 11554243]⟩,
  ⟨230225159482123867, 2, [2, 43, 3, 14479, 61630332163]⟩,
  ⟨98944703912669119, 6, [2, 43, 3, 7, 101347, 540584899]⟩,
  ⟨38368209809404303, 3, [2, 43, 3, 19, 127, 61630332163]⟩,
  ⟨12688699386140863, 6, [2, 43, 3, 7, 19, 369781995283]⟩,
  ⟨5740182515803543, 3, [2, 43, 3, 19, 101347, 11554243]⟩]

private theorem branch19_checked : ladderCheck [2, 3, 7, 19, 127] branch19 = true := by decide +kernel

private theorem branch19_size : 10^1000 < (branch19.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private theorem from_fiber {k x y : ℕ} (fiber : {m : ℕ | m.totient=k} = {x,y}) :
    onlyPair x y ∧ x.totient=k := by
  have mem : ∀ m : ℕ, m.totient=k ↔ m=x ∨ m=y := fun m => by
    simpa using Set.ext_iff.1 fiber m
  have hx : x.totient=k := (mem x).2 (Or.inl rfl)
  exact ⟨fun z hz => (mem z).1 (hz.trans hx), hx⟩

theorem four_bound {k x y : ℕ} (hxy : x<y) (h4x : 4∣x) (h8x : ¬8∣x)
    (h4y : 4∣y) (h9 : 9∣x) (h49 : 49∣x) (fiber : {m : ℕ | m.totient=k}={x,y}) :
    10^1000<k := by
  obtain ⟨pair,hvalue⟩ := from_fiber fiber
  have h36 : 36∣x := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4x h9
  have h1764 : 1764∣x := (show Nat.Coprime 36 49 by decide).mul_dvd_of_dvd_of_dvd h36 h49
  by_cases h27 : 27∣x
  · have h108 : 108∣x := (show Nat.Coprime 4 27 by decide).mul_dvd_of_dvd_of_dvd h4x h27
    have h5292 : 5292∣x := (show Nat.Coprime 108 49 by decide).mul_dvd_of_dvd_of_dvd h108 h49
    have h19 := extra_three (p:=19) (b:=6) pair hxy h4x h8x h4y
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h108
    have h127 := extra_three (p:=127) (b:=42) pair hxy h4x h8x h4y
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h5292
    have hd1 := (show Nat.Coprime 1764 (19*19) by decide).mul_dvd_of_dvd_of_dvd h1764 h19
    have hd := (show Nat.Coprime (1764*(19*19)) (127*127) by decide).mul_dvd_of_dvd_of_dvd hd1 h127
    have hk : ∀ p ∈ ([2,3,7,19,127] : List ℕ), Nat.Prime p := by decide
    have lower := bound_value pair hxy h4x h8x h4y hk hd branch19_checked branch19_size
    exact hvalue ▸ lower
  · have h13 := base_thirteen pair hxy h4x h8x h4y h9 h27
    have hd := (show Nat.Coprime 1764 169 by decide).mul_dvd_of_dvd_of_dvd h1764 h13
    have hk : ∀ p ∈ ([2,3,7,13] : List ℕ), Nat.Prime p := by decide
    have lower := bound_value pair hxy h4x h8x h4y hk hd branch13_checked branch13_size
    exact hvalue ▸ lower

end TotientTwoPreimages

namespace TwoTotientEight

open A007366Certificate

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

private theorem bound_value {x y : ℕ} (pair : onlyPair x y) (hxy : x<y) (hx : 0<x)
    {known : List ℕ} {es : List PrimeEntry} (hk : ∀ p ∈ known, Nat.Prime p)
    (hd : known.prod*known.prod∣x) (clear : ∀ p ∈ es.map PrimeEntry.p, ¬ exceptional x y p)
    (valid : ladderCheck known es = true)
    (size : 10^1000 < (es.map (fun e => e.p*(e.p-1))).prod) : 10^1000 < x.totient := by
  apply A007366Certificate.bound_value hx _ hk hd valid size
  intro p hmem hp _ hdiv
  simpa only [pow_two] using
    (square_or_ratio pair hxy hx hp (by simpa only [pow_two] using hdiv)).resolve_right (clear p hmem)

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

private theorem noFiveLadder_valid : ladderCheck [2, 3, 7, 13] thirteenLadder = true := by decide +kernel

private theorem noFiveLadder_size : 10^1000 < (thirteenLadder.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

private theorem disjoint_ladders : ∀ p ∈ leftLadder.map PrimeEntry.p,
    ∀ q ∈ rightLadder.map PrimeEntry.p, p≠q := by decide +kernel

private theorem avoids_five : ∀ p ∈ thirteenLadder.map PrimeEntry.p, p≠5 := by decide +kernel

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

theorem eight_bound {k x y : ℕ} (hxy : x<y) (h8 : 8∣x)
    (_h4y : 4∣y) (h9 : 9∣x) (seeds : 25∣x ∨ 49∣x) (fiber : {m : ℕ | m.totient=k}={x,y}) :
    10^1000<k := by
  obtain ⟨pair,hx,hvalue⟩ := get_pair hxy fiber
  have h4 : 4∣x := dvd_trans (by decide : 4∣8) h8
  have h36 : 36∣x := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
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
    exact hvalue ▸ lower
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
    exact hvalue ▸ lower

end TwoTotientEight

namespace MissingThreeTotient

open A007366Certificate

lemma scale (a b : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b) :
    (a * b).totient = a * b.totient := by
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    have hb := h p hp (dvd_mul_right p a)
    have ha := ih (fun q hq hqa => h q hq (hqa.trans (dvd_mul_left a p)))
    rw [Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (hb.trans (dvd_mul_left b a)),
      ha, Nat.mul_assoc]

lemma exchange {d u : ℕ} (hp : (d + 1).Prime) (hn : ¬ d + 1 ∣ u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ u) :
    ((d + 1) * u).totient = (d * u).totient := by
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hn, Nat.add_sub_cancel, scale d u hs]

lemma force_square {d x u : ℕ} (hd : 3 ≤ d) (hp : (d + 1).Prime)
    (hu : 0 < u) (hx : x = d * u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ u)
    (gap : ∀ y, y.totient = x.totient → 2 * y < 3 * x → y = x) :
    (d + 1) ^ 2 ∣ x := by
  subst x
  have hpu : d + 1 ∣ u := by
    by_contra hn
    have he := exchange hp hn hs
    have hbound : 2 * ((d + 1) * u) < 3 * (d * u) := by
      nlinarith [Nat.mul_le_mul_right u hd]
    have := gap _ he hbound
    nlinarith
  obtain ⟨v, rfl⟩ := hpu
  by_cases hdiv : d + 1 ∣ v
  · obtain ⟨w, rfl⟩ := hdiv
    exact ⟨d * w, by ring⟩
  · have hdv : ¬ d + 1 ∣ d * v := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by omega : 0 < d) h
        omega
      · exact hdiv h
    have he := (exchange hp hdv (fun q _ hq => hq.trans (dvd_mul_right d v))).symm
    have heq : (d + 1) * (d * v) = d * ((d + 1) * v) := by ring
    rw [heq] at he
    have hv : 0 < v := by by_contra! h; simp [show v = 0 by omega] at hu
    have hlt : d * (d * v) < d * ((d + 1) * v) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hv) (by omega)
    exact (hlt.ne (gap _ he (by omega))).elim

lemma force_from {x d r e : ℕ} (hx : 0 < x) (hd : 3 ≤ d) (hp : (d + 1).Prime)
    (h : d * r ∣ x) (hr : d ∣ r ^ e)
    (gap : ∀ y : ℕ, y.totient = x.totient → 2 * y < 3 * x → y = x) :
    (d + 1) ^ 2 ∣ x := by
  obtain ⟨w, rfl⟩ := h
  simp only [Nat.mul_assoc d r w] at hx gap ⊢
  apply force_square hd hp (Nat.pos_of_mul_pos_left hx) rfl _ gap
  intro q hq hqd
  exact (hq.dvd_of_dvd_pow (hqd.trans hr)).trans (dvd_mul_right r w)

private def missingThree : List PrimeEntry := [
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨2531, 2, [2, 23, 5, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨300961211, 2, [2, 47, 5, 11, 23, 2531]⟩,
  ⟨35039709951887, 5, [2, 300961211, 23, 2531]⟩,
  ⟨33105733211, 2, [2, 300961211, 5, 11]⟩,
  ⟨3936602736120011, 2, [2, 33105733211, 5, 11, 23, 47]⟩,
  ⟨7873205472240023, 5, [2, 3936602736120011]⟩,
  ⟨5472023, 5, [2, 47, 23, 2531]⟩,
  ⟨149715151202531, 6, [2, 5472023, 5, 23, 47, 2531]⟩,
  ⟨3789290476936059611, 10, [2, 149715151202531, 5, 2531]⟩,
  ⟨323684156899872023, 5, [2, 149715151202531, 23, 47]⟩,
  ⟨11830513727, 5, [2, 5472023, 23, 47]⟩,
  ⟨1406766387277571, 2, [2, 11830513727, 5, 11, 23, 47]⟩,
  ⟨711823791962450927, 5, [2, 1406766387277571, 11, 23]⟩,
  ⟨2768843639, 7, [2, 5472023, 11, 23]⟩,
  ⟨304572800291, 2, [2, 2768843639, 5, 11]⟩,
  ⟨36216751682602811, 2, [2, 304572800291, 5, 11, 23, 47]⟩,
  ⟨658486394229143, 5, [2, 304572800291, 23, 47]⟩,
  ⟨333194115479946359, 7, [2, 658486394229143, 11, 23]⟩,
  ⟨5537687279, 11, [2, 2768843639]⟩,
  ⟨11972479897199, 17, [2, 5537687279, 23, 47]⟩,
  ⟨1258565291, 2, [2, 5472023, 5, 23]⟩,
  ⟨2721018159143, 5, [2, 1258565291, 23, 47]⟩,
  ⟨10944047, 5, [2, 5472023]⟩,
  ⟨2787816653223193199, 11, [2, 10944047, 23, 5537687279]⟩,
  ⟨309610962005926199, 11, [2, 10944047, 47, 300961211]⟩,
  ⟨5537687783, 5, [2, 10944047, 11, 23]⟩,
  ⟨11972480986847, 5, [2, 5537687783, 23, 47]⟩,
  ⟨303023493777097571, 2, [2, 11972480986847, 5, 2531]⟩,
  ⟨2802070018199, 7, [2, 5537687783, 11, 23]⟩,
  ⟨11075375567, 5, [2, 5537687783]⟩,
  ⟨144924279645598091, 2, [2, 11075375567, 5, 11, 47, 2531]⟩,
  ⟨1203845171, 2, [2, 10944047, 5, 11]⟩,
  ⟨2602713259703, 5, [2, 1203845171, 23, 47]⟩,
  ⟨1316972909409719, 7, [2, 2602713259703, 11, 23]⟩,
  ⟨598624049731691, 2, [2, 2602713259703, 5, 23]⟩,
  ⟨2407690343, 5, [2, 1203845171]⟩,
  ⟨289848612543025559, 7, [2, 2407690343, 11, 5472023]⟩,
  ⟨15417476573076491, 6, [2, 2407690343, 5, 11, 23, 2531]⟩]

private theorem missingThree_valid : ladderCheck [2,5] missingThree = true := by decide +kernel

private theorem missingThree_size : 10^1000 < (missingThree.map (fun e => e.p*(e.p-1))).prod := by
  decide +kernel

theorem bound_and_rule {k x : ℕ} (hx : 0<x) (h8 : 8∣x)
    (hset : {m : ℕ | m.totient=k}={x,3*(x/2)}) :
    10^1000<k ∧ 25∣x ∧
    (∀ p r e : ℕ, p.Prime → 5≤p → (p-1)*r∣x → p-1∣r^e → p^2∣x) := by
  have mem (y : ℕ) : y.totient = k ↔ y = x ∨ y = 3 * (x / 2) := by
    simpa using Set.ext_iff.mp hset y
  have hk := (mem x).mpr (Or.inl rfl)
  have gap (y : ℕ) (hy : y.totient = x.totient) (hlt : 2 * y < 3 * x) : y = x := by
    rcases (mem y).mp (hy.trans hk) with h | h
    · exact h
    · omega
  have h4 : 4 ∣ x := dvd_trans (by decide : 4 ∣ 8) h8
  have h25 : 25 ∣ x := force_from (d := 4) (r := 2) (e := 2) hx (by decide)
    (by decide) h8 (by decide) gap
  have h100 := (by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25
  have primes : ∀ p ∈ ([2,5] : List ℕ), p.Prime := by decide
  have rule (p r e : ℕ) (hp : p.Prime) (hsmall : 5≤p)
      (hdiv : (p-1)*r∣x) (hr : p-1∣r^e) : p^2∣x := by
    have pp : p-1+1=p := by omega
    have hs := force_from (d:=p-1) (r:=r) (e:=e) hx (by omega) (pp.symm ▸ hp) hdiv hr gap
    simpa only [pp] using hs
  have lower := A007366Certificate.bound_value hx
    (fun p _ hp hsmall hdiv => rule p (p-1) 1 hp hsmall (by simpa only [pow_two] using hdiv) (by simp))
    primes h100 missingThree_valid missingThree_size
  exact ⟨hk ▸ lower,h25,rule⟩

end MissingThreeTotient

namespace A007366Bounded

lemma tot_dvd {p n : ℕ} (hp : p.Prime) (h : p ∣ n) :
    Nat.totient (p * n) = p * Nat.totient n :=
  Nat.totient_mul_of_prime_of_dvd hp h

lemma tot_ndvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    Nat.totient (p * n) = (p - 1) * Nat.totient n :=
  Nat.totient_mul_of_prime_of_not_dvd hp h

/-- If 7 | x (with 6 | x) and two values only, then 49 | x. -/
lemma sq_seven {k x y : ℕ} (other : ∀ z, Nat.totient z = k → z ≠ x → z ≠ y → False)
    (hx : Nat.totient x = k) (hxy : x < y) (h2 : 2 ∣ x) (h3 : 3 ∣ x) (h7 : 7 ∣ x) :
    49 ∣ x := by
  by_contra h49
  obtain ⟨c, hc⟩ := h7
  have c7 : ¬ 7 ∣ c := fun h => h49 (by omega)
  have c2 : 2 ∣ c := by omega
  have c3 : 3 ∣ c := by omega
  have e1 : Nat.totient x = 6 * Nat.totient c := by rw [hc, tot_ndvd (by norm_num) c7]
  have e2 : Nat.totient (6 * c) = 6 * Nat.totient c := by
    rw [show 6 * c = 2 * (3 * c) by ring, tot_dvd Nat.prime_two (by omega),
      tot_dvd Nat.prime_three c3]
    ring
  have c0 : 0 < c := by omega
  exact other (6 * c) (by rw [e2, ← e1, hx]) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem divisible_three {k x y : ℕ} (hk : k≤10^1000) (hxy : x<y)
    (hS : {m : ℕ | m.totient=k}={x,y}) (h4x : 4∣x) (h4y : 4∣y) (h3x : 3∣x) :
    y=2*x := by
  exfalso
  have mem : ∀ m, Nat.totient m = k ↔ m = x ∨ m = y := fun m => by
    simpa using Set.ext_iff.1 hS m
  have hx : Nat.totient x = k := (mem x).2 (Or.inl rfl)
  have hy : Nat.totient y = k := (mem y).2 (Or.inr rfl)
  have other : ∀ z, Nat.totient z = k → z ≠ x → z ≠ y → False := fun z hz h1 h2 =>
    ((mem z).1 hz).elim h1 h2
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, Nat.totient_zero] at hx
      rw [← hx, Nat.totient_eq_zero] at hy
      omega
    · exact h
  -- 3 exactly dividing x
  have h9 : 9 ∣ x := by
    by_contra h9
    obtain ⟨c, hc⟩ := h3x
    have c3 : ¬ 3 ∣ c := fun h => h9 (by omega)
    have c2 : 2 ∣ c := by omega
    have e1 : Nat.totient x = 2 * Nat.totient c := by rw [hc, tot_ndvd Nat.prime_three c3]
    have e2 : Nat.totient (2 * c) = 2 * Nat.totient c := tot_dvd Nat.prime_two c2
    exact other (2 * c) (by rw [e2, ← e1, hx]) (by omega) (by omega)
  have s7 := sq_seven other hx hxy (by omega) (by omega)
  by_cases h8 : 8 ∣ x
  · -- 8 | x
    apply (not_lt_of_ge hk) (TwoTotientEight.eight_bound hxy h8 h4y h9 ?_ hS)
    by_cases h7 : 7 ∣ x
    · exact Or.inr (s7 h7)
    left
    obtain ⟨c, hc⟩ : 6 ∣ x := by omega
    have c7 : ¬ 7 ∣ c := fun h => h7 (by omega)
    have c3 : 3 ∣ c := by omega
    have e1 : Nat.totient x = 6 * Nat.totient c := by
      rw [hc, show 6 * c = 2 * (3 * c) by ring, tot_dvd Nat.prime_two (by omega),
        tot_dvd Nat.prime_three c3]
      ring
    have e2 : Nat.totient (7 * c) = 6 * Nat.totient c := by rw [tot_ndvd (by norm_num) c7]
    have y7 : y = 7 * c := by
      rcases (mem (7 * c)).1 (by rw [e2, ← e1, hx]) with h | h <;> omega
    by_contra h25
    by_cases h5 : 5 ∣ x
    · obtain ⟨f, hf⟩ := h5
      have f5 : ¬ 5 ∣ f := fun h => h25 (by omega)
      have f2 : 2 ∣ f := by omega
      have e3 : Nat.totient x = 4 * Nat.totient f := by rw [hf, tot_ndvd (by norm_num) f5]
      have e4 : Nat.totient (4 * f) = 4 * Nat.totient f := by
        rw [show 4 * f = 2 * (2 * f) by ring, tot_dvd Nat.prime_two (by omega),
          tot_dvd Nat.prime_two f2]
        ring
      exact other (4 * f) (by rw [e4, ← e3, hx]) (by omega) (by omega)
    · obtain ⟨e, he⟩ := h4x
      have e5 : ¬ 5 ∣ e := fun h => h5 (by omega)
      have e3 : Nat.totient x = 4 * Nat.totient e := by
        rw [he, show 4 * e = 2 * (2 * e) by ring, tot_dvd Nat.prime_two (by omega),
          tot_dvd Nat.prime_two (by omega)]
        ring
      have e4 : Nat.totient (5 * e) = 4 * Nat.totient e := by rw [tot_ndvd (by norm_num) e5]
      exact other (5 * e) (by rw [e4, ← e3, hx]) (by omega) (by omega)
  · -- 4 exactly dividing x
    apply (not_lt_of_ge hk) (TotientTwoPreimages.four_bound hxy h4x h8 h4y h9 ?_ hS)
    by_cases h7 : 7 ∣ x
    · exact s7 h7
    exfalso
    obtain ⟨d, hd⟩ : 12 ∣ x := by omega
    have d7 : ¬ 7 ∣ d := fun h => h7 (by omega)
    have d2 : ¬ 2 ∣ (3 * d) := by omega
    have d3 : 3 ∣ d := by omega
    have e1 : Nat.totient x = 6 * Nat.totient d := by
      rw [hd, show 12 * d = 2 * (2 * (3 * d)) by ring, tot_dvd Nat.prime_two (by omega),
        tot_ndvd Nat.prime_two d2, tot_dvd Nat.prime_three d3]
      ring
    have e2 : Nat.totient (7 * d) = 6 * Nat.totient d := by rw [tot_ndvd (by norm_num) d7]
    exact other (7 * d) (by rw [e2, ← e1, hx]) (by omega) (by omega)

lemma tot_two_mul_odd {m : ℕ} (hm : ¬ 2 ∣ m) : Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hm]
  simp

/-- A007366 throughout the indicated finite range of totient values. -/
theorem main (k x y : ℕ) (hk : k≤10^1000) (hxy : x<y)
    (hS : {m : ℕ | m.totient=k}={x,y}) : y=2*x := by
  have mem : ∀ m, Nat.totient m = k ↔ m = x ∨ m = y := by
    intro m
    have := Set.ext_iff.1 hS m
    simpa using this
  have hx : Nat.totient x = k := (mem x).2 (Or.inl rfl)
  have hy : Nat.totient y = k := (mem y).2 (Or.inr rfl)
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exfalso
      subst h
      rw [Nat.totient_zero] at hx
      rw [← hx, Nat.totient_eq_zero] at hy
      omega
    · exact h
  -- x odd
  by_cases hx2 : 2 ∣ x
  swap
  · rcases (mem (2 * x)).1 (by rw [tot_two_mul_odd hx2, hx]) with h | h <;> omega
  obtain ⟨c, rfl⟩ := hx2
  by_cases hc2 : 2 ∣ c
  swap
  · exfalso
    rcases (mem c).1 (by rw [← hx, tot_two_mul_odd hc2]) with h | h <;> omega
  -- y odd
  by_cases hy2 : 2 ∣ y
  swap
  · exfalso
    rcases (mem (2 * y)).1 (by rw [tot_two_mul_odd hy2, hy]) with h | h <;> omega
  obtain ⟨d, rfl⟩ := hy2
  by_cases hd2 : 2 ∣ d
  swap
  · rcases (mem d).1 (by rw [← hy, tot_two_mul_odd hd2]) with h | h <;> omega
  have h4x : 4 ∣ 2 * c := by
    obtain ⟨e, rfl⟩ := hc2
    exact ⟨e, by ring⟩
  have h4y : 4 ∣ 2 * d := by
    obtain ⟨e, rfl⟩ := hd2
    exact ⟨e, by ring⟩
  by_cases h3 : 3 ∣ 2 * c
  · exact divisible_three hk hxy hS h4x h4y h3
  · exfalso
    have hc3 : ¬ 3 ∣ c := fun h => h3 (dvd_mul_of_dvd_right h 2)
    have hφ : Nat.totient (3 * c) = k := by
      rw [← hx, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc2]
    rcases (mem (3 * c)).1 hφ with h | h
    · omega
    · have h8 : 8 ∣ 2 * c := by omega
      apply (not_lt_of_ge hk) (MissingThreeTotient.bound_and_rule hx0 h8 ?_).1
      rw [hS, ← h]
      congr 2
      omega

end A007366Bounded

namespace OMA.R_oeis_a007366_R1_H2_R2

/-- In the exact 2-adic valuation three case the forced squares propagate
from 5² along every applicable prime exchange. -/
def H1 : Prop := ∀ k x : ℕ, 0<x → 8∣x → ¬16∣x → ¬3∣x → 25∣x → 10^1000<k →
    (∀ p r e : ℕ, p.Prime → 5≤p → (p-1)*r∣x → p-1∣r^e → p^2∣x) →
    {m : ℕ | m.totient=k} ≠ {x,3*(x/2)}

/-- Four or more factors of 2 force the additional seed 41². -/
def H2 : Prop := ∀ k x : ℕ, 0<x → 16∣x → ¬3∣x → 25∣x → 1681∣x → 10^1000<k →
    (∀ p r e : ℕ, p.Prime → 5≤p → (p-1)*r∣x → p-1∣r^e → p^2∣x) →
    {m : ℕ | m.totient=k} ≠ {x,3*(x/2)}

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1.H2 := by
  intro low high k x hx h8 h3 fiber
  obtain ⟨_,h25,rule⟩ := MissingThreeTotient.bound_and_rule hx h8 fiber
  have bound : 10^1000<k := by
    by_contra! small
    have ratio := A007366Bounded.main k x (3*(x/2)) small (by omega) fiber
    omega
  by_cases h16 : 16∣x
  · have h400 := (show Nat.Coprime 16 25 by decide).mul_dvd_of_dvd_of_dvd h16 h25
    have h1681 : 1681∣x := rule 41 10 3 (by decide) (by decide) h400 (by decide)
    exact high k x hx h16 h3 h25 h1681 bound rule fiber
  · exact low k x hx h8 h16 h3 h25 bound rule fiber

end OMA.R_oeis_a007366_R1_H2_R2
