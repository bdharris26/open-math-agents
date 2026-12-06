import OMAReductions.R_oeis_a007366_R1_H1_R1

/-!
# A thousand-digit bound for a two-point totient fiber

Suppose the only preimages of k are x<y, both divisible by four, and 8 does
not divide x. If p is an odd prime with (p-1)² dividing x, then p² divides x.
Removing a single factor p produces a smaller preimage. Introducing a missing
p produces a preimage that lacks the required second factor of 2.

In the registered branch 9 and 49 divide x. If 27 does not divide x, then
13² divides x by the exchange between 36 and 13. If 27 divides x, two
additional exchanges force 19² and 127². For each seed the certificate
adjoins 37 further distinct prime squares and proves that their product's
totient exceeds 10^1000. This proves the bound for k and, since φ(x) ≤ x,
for x. The two hypotheses retain the unbounded prime-square condition.

The starting reduced cases are by @xJayyman. The prime-square substitutions
adapt the classical Carmichael–Klee method for a singleton fiber, as in
K. Ford, The Distribution of Totients, section 7.3, Lemma 7.2.
https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf
The Lucas primality verifier is reused from @BulletproofXXII's merged
reduction for A067874. The forcing lemmas and both ladders are for this
two-preimage assignment.
-/

namespace TotientTwoPreimages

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

private theorem grow {x y p d : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) (hp : p.Prime)
    (h2 : 2∣p-1) (h4p : Nat.Coprime 4 p) (hdp : Nat.Coprime d p)
    (hpred : p-1 ∣ d) (hd : d*d∣x) : (p*d)*(p*d)∣x := by
  have hs := force_square pair hxy h4x h8x h4y hp h2 h4p
    ((Nat.mul_dvd_mul hpred hpred).trans hd)
  have hcp : Nat.Coprime (p*p) (d*d) := by
    exact (hdp.symm.mul_right hdp.symm).mul_left (hdp.symm.mul_right hdp.symm)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hcp.mul_dvd_of_dvd_of_dvd hs hd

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
      decide (2 ∣ e.p-1 ∧ Nat.Coprime 4 e.p ∧
        Nat.Coprime known.prod e.p ∧ e.p-1 ∣ known.prod) &&
      ladderCheck (e.p::known) es

private theorem totient_square_mul {p d : ℕ} (hp : p.Prime) (hc : Nat.Coprime d p) :
    ((p*d)^2).totient = p*(p-1)*(d^2).totient := by
  rw [mul_pow, Nat.totient_mul ((hc.symm.pow_left 2).pow_right 2),
    Nat.totient_prime_pow hp (by decide : 0<2)]
  simp

private theorem ladder_sound {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) {known : List ℕ} {es : List PrimeEntry}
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
    obtain ⟨h2,h4p,hcop,hpred⟩ := valid.1.2
    have next := grow pair hxy h4x h8x h4y prime h2 h4p hcop hpred hd
    have primes : ∀ p ∈ e.p::known, Nat.Prime p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact prime
      · exact hk p h
    obtain ⟨divisor,totient⟩ := ih primes (by simpa using next) valid.2
    constructor
    · simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using divisor
    · simp only [List.prod_cons,totient_square_mul prime hcop] at totient
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using totient

private theorem bound_value {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) {known : List ℕ} {es : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (hd : known.prod*known.prod∣x)
    (valid : ladderCheck known es = true)
    (size : 10^1000 < (es.map (fun e => e.p*(e.p-1))).prod) : 10^1000 < x.totient := by
  obtain ⟨divisor,totient⟩ := ladder_sound pair hxy h4x h8x h4y hk hd valid
  have h := Nat.totient_dvd_of_dvd divisor
  rw [totient] at h
  have hx : 0<x := by
    by_contra! hx
    exact h8x (by simp [show x=0 by omega])
  exact size.trans_le (Nat.le_of_dvd (Nat.totient_pos.mpr hx) ((dvd_mul_right _ _).trans h))

private def branch13 : List PrimeEntry := [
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

private theorem branch13_checked : ladderCheck [2, 3, 7, 13] branch13 = true := by decide +kernel

private theorem branch13_size : 10^1000 < (branch13.map (fun e => e.p*(e.p-1))).prod := by decide +kernel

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

private theorem closure {x y : ℕ} (pair : onlyPair x y) (hxy : x<y)
    (h4x : 4∣x) (h8x : ¬8∣x) (h4y : 4∣y) :
    ∀ p : ℕ, p.Prime → 2<p → (p-1)^2∣x → p^2∣x := by
  intro p hp hgt hdiv
  have odd := hp.odd_of_ne_two (by omega)
  have cp2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr odd
  obtain ⟨r,hr⟩ := odd
  simpa only [pow_two] using force_square pair hxy h4x h8x h4y hp
    (by omega) (cp2.mul_left cp2) (by simpa only [pow_two] using hdiv)

private theorem from_fiber {k x y : ℕ} (fiber : {m : ℕ | m.totient=k} = {x,y}) :
    onlyPair x y ∧ x.totient=k := by
  have mem : ∀ m : ℕ, m.totient=k ↔ m=x ∨ m=y := fun m => by
    simpa using Set.ext_iff.1 fiber m
  have hx : x.totient=k := (mem x).2 (Or.inl rfl)
  exact ⟨fun z hz => (mem z).1 (hz.trans hx), hx⟩

end TotientTwoPreimages

namespace OMA.R_oeis_a007366_R1_H1_R1_H1_R1

/-- The branch where exactly two powers of 3 divide the smaller preimage. -/
def H1 : Prop := ∀ k x y : ℕ, x<y → ¬8∣x → 4∣y → ¬27∣x →
  (2*3*7*13)^2∣x → 10^1000<k →
  (∀ p : ℕ, p.Prime → 2<p → (p-1)^2∣x → p^2∣x) →
  {m : ℕ | m.totient=k} ≠ {x,y}

/-- The branch with 27 dividing the smaller preimage. -/
def H2 : Prop := ∀ k x y : ℕ, x<y → ¬8∣x → 4∣y → 27∣x →
  (2*3*7*19*127)^2∣x → 10^1000<k →
  (∀ p : ℕ, p.Prime → 2<p → (p-1)^2∣x → p^2∣x) →
  {m : ℕ | m.totient=k} ≠ {x,y}

open TotientTwoPreimages

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H1_R1.H1 := by
  intro one two k x y hxy h4x h8x h4y h9 h49 fiber
  obtain ⟨pair,hvalue⟩ := from_fiber fiber
  have close := closure pair hxy h4x h8x h4y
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
    exact two k x y hxy h8x h4y h27 hd (hvalue ▸ lower) close fiber
  · have h13 := base_thirteen pair hxy h4x h8x h4y h9 h27
    have hd := (show Nat.Coprime 1764 169 by decide).mul_dvd_of_dvd_of_dvd h1764 h13
    have hk : ∀ p ∈ ([2,3,7,13] : List ℕ), Nat.Prime p := by decide
    have lower := bound_value pair hxy h4x h8x h4y hk hd branch13_checked branch13_size
    exact one k x y hxy h8x h4y h27 hd (hvalue ▸ lower) close fiber

end OMA.R_oeis_a007366_R1_H1_R1_H1_R1
