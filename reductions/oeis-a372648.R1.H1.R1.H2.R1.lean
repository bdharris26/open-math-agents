import OMAReductions.R_oeis_a372648_R1_H1_R1
import Mathlib

/-!
# Six explicit primorial-prime witnesses for A372648

The two remaining tasks ask for ordinary prime constellations at the explicit
primorial offsets for lengths 17–20 and 21–25. The prime counting function
turns such a constellation into a witness in the registered convention, which
skips the chosen prime. Lengths 11–16 are proved here without any hypothesis.
The checks establish existence; no search up to the least index is needed.

The six indices are taken from OEIS A372648 by Sudharsan Rajendiran,
https://oeis.org/A372648 and https://oeis.org/A372648/b372648.txt .
OEIS credits Michael S. Branicky for entries 12, 13, 15 and 16, and Daniel
Suteu for entry 14. primecount converts the indices to candidate prime values.
The kernel certifies all these prime values, the intermediate sums, and a
proper divisor of each final sum. The skip-prime and counting arguments adapt
@YouXiangyu's merged A372648.R2. @connoranderson certified the preceding
range 1–10 with the same counting-index convention (signed receipt 33423).
The modular-power and Lucas certificate verifier is adapted from
@BulletproofXXII's merged A067874.R1.
-/

namespace OMA.R_oeis_a372648_R1_H1_R1_H2_R1

open OMA.S_oeis_a372648

private theorem skip_larger_prime {i k : ℕ} (hi : Nat.nth Nat.Prime i < prime k) :
    Nat.nth (fun p => p.Prime ∧ p ≠ prime k) i = Nat.nth Nat.Prime i := by
  let u := Nat.nth Nat.Prime i
  have hu : u.Prime := Nat.prime_nth_prime i
  have hcount : Nat.count (fun p => p.Prime ∧ p ≠ prime k) u = i := by
    have heq : (Finset.range u).filter (fun p => p.Prime ∧ p ≠ prime k) =
        (Finset.range u).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hp, h, _⟩
        exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, h, (hp.trans hi).ne⟩
    rw [Nat.count_eq_card_filter_range, heq, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simpa only [hcount] using
    (Nat.nth_count (p := fun v : ℕ => v.Prime ∧ v ≠ prime k) (n := u) ⟨hu, hi.ne⟩)

private theorem product_agrees {n k j : ℕ} (large : Nat.nth Nat.Prime n < prime k)
    (hj : j ≤ n) : Q k j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
  unfold Q
  apply Finset.prod_congr rfl
  intro i hi
  apply skip_larger_prime
  exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime)
    ((Finset.mem_range.mp hi).le.trans hj)).trans_lt large



private def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def plain (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, small.getD i 0

private theorem small_eq (i : Fin 26) : Nat.nth Nat.Prime i.val = small.getD i.val 0 := by
  have h : ∀ i : Fin 26, (small.getD i.val 0).Prime ∧
      Nat.count Nat.Prime (small.getD i.val 0) = i.val := by decide +kernel
  obtain ⟨hp, hc⟩ := h i
  calc
    _ = Nat.nth Nat.Prime (Nat.count Nat.Prime (small.getD i.val 0)) := congrArg _ hc.symm
    _ = _ := Nat.nth_count hp

private theorem agree {n k j : ℕ} (hn : n ≤ 25) (hbig : 101 < prime k) (hj : j ≤ n) :
    Q k j = plain j := by
  have hb : ∀ i : Fin 26, small.getD i.val 0 ≤ 101 := by decide +kernel
  have hlarge : Nat.nth Nat.Prime n < prime k := by
    rw [small_eq ⟨n, by omega⟩]
    exact (hb ⟨n, by omega⟩).trans_lt hbig
  rw [product_agrees hlarge hj]
  unfold plain
  apply Finset.prod_congr rfl
  intro i hi
  exact small_eq ⟨i, by have := Finset.mem_range.mp hi; omega⟩

private def constellation (n p : ℕ) : Prop :=
  101 < p ∧ p.Prime ∧ (∀ j : ℕ, 1 ≤ j → j < n → (p + plain j).Prime) ∧
  ¬ (p + plain n).Prime

private theorem from_constellation {n p : ℕ} (hn : 1 ≤ n) (h25 : n ≤ 25)
    (hw : constellation n p) : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  obtain ⟨hbig, hp, hprefix, hfinal⟩ := hw
  let k := Nat.count Nat.Prime p + 1
  have hk : prime k = p := by simp [prime, k, Nat.nth_count hp]
  have hlarge : 101 < prime k := hk ▸ hbig
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  unfold A237196
  have hmember : n ∈ {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime} := by
    refine ⟨hn, ?_⟩
    simpa only [agree h25 hlarge (j := n) le_rfl, hk, Nat.add_comm] using hfinal
  apply le_antisymm (Nat.sInf_le hmember)
  apply le_csInf ⟨n, hmember⟩
  rintro j ⟨hpos,hbad⟩
  by_contra! hj
  apply hbad
  rw [agree h25 hlarge hj.le, hk, Nat.add_comm]
  exact hprefix j hpos hj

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



private def verifyAll : List ℕ → List PrimeEntry → Bool
  | _, [] => true
  | known, e :: es => verifyPrimeEntry known e && verifyAll (e.p :: known) es

private theorem verifyAll_sound {es : List PrimeEntry} {known : List ℕ}
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyAll known es = true) :
    ∀ p ∈ es.map PrimeEntry.p, Nat.Prime p := by
  induction es generalizing known with
  | nil => simp
  | cons e es ih =>
    simp only [verifyAll, Bool.and_eq_true] at hv
    have hp := verifyPrimeEntry_sound known e hk hv.1
    have hknown : ∀ p ∈ e.p :: known, Nat.Prime p := by
      intro p h
      rcases List.mem_cons.mp h with rfl | hm
      · exact hp
      · exact hk p hm
    intro p h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hp
    · exact ih hknown hv.2 p hm

private def certs : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨11, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨13, 0, []⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨86351, 13, [2, 5, 5, 11, 157]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨7, 0, []⟩,
  ⟨86353, 10, [2, 2, 2, 2, 3, 7, 257]⟩,
  ⟨21589, 2, [2, 2, 3, 7, 257]⟩,
  ⟨86357, 2, [2, 2, 21589]⟩,
  ⟨617, 3, [2, 2, 2, 7, 11]⟩,
  ⟨86381, 3, [2, 2, 5, 7, 617]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨86561, 3, [2, 2, 2, 2, 2, 5, 541]⟩,
  ⟨31, 0, []⟩,
  ⟨88661, 2, [2, 2, 5, 11, 13, 31]⟩,
  ⟨23, 0, []⟩,
  ⟨116381, 3, [2, 2, 5, 11, 23, 23]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨2713, 5, [2, 2, 2, 3, 113]⟩,
  ⟨596861, 2, [2, 2, 5, 11, 2713]⟩,
  ⟨967, 5, [2, 3, 7, 23]⟩,
  ⟨9786041, 3, [2, 2, 2, 5, 11, 23, 967]⟩,
  ⟨6763, 2, [2, 3, 7, 7, 23]⟩,
  ⟨1014451, 2, [2, 3, 5, 5, 6763]⟩,
  ⟨223179221, 2, [2, 2, 5, 11, 1014451]⟩,
  ⟨17, 0, []⟩,
  ⟨2347, 3, [2, 3, 17, 23]⟩,
  ⟨164291, 2, [2, 5, 7, 2347]⟩,
  ⟨89, 0, []⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨6469779581, 3, [2, 2, 5, 11, 179, 164291]⟩,
  ⟨1459, 3, [2, 3, 3, 3, 3, 3, 3]⟩,
  ⟨61, 0, []⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨235313357, 2, [2, 2, 61, 661, 1459]⟩,
  ⟨37, 0, []⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨94961, 3, [2, 2, 2, 2, 5, 1187]⟩,
  ⟨59, 0, []⟩,
  ⟨235313359, 6, [2, 3, 7, 59, 94961]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨5437, 5, [2, 2, 3, 3, 151]⟩,
  ⟨117656681, 3, [2, 2, 2, 5, 541, 5437]⟩,
  ⟨235313363, 2, [2, 117656681]⟩,
  ⟨67, 0, []⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨218287, 5, [2, 3, 3, 67, 181]⟩,
  ⟨235313387, 5, [2, 7, 7, 11, 218287]⟩,
  ⟨53, 0, []⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨182981, 3, [2, 2, 5, 7, 1307]⟩,
  ⟨235313567, 5, [2, 643, 182981]⟩,
  ⟨79, 0, []⟩,
  ⟨6163, 3, [2, 3, 13, 79]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨235315667, 2, [2, 17, 1123, 6163]⟩,
  ⟨73, 0, []⟩,
  ⟨43, 0, []⟩,
  ⟨19, 0, []⟩,
  ⟨29, 0, []⟩,
  ⟨1973, 2, [2, 2, 17, 29]⟩,
  ⟨235343387, 2, [2, 19, 43, 73, 1973]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨71, 0, []⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨3186809, 3, [2, 2, 2, 467, 853]⟩,
  ⟨235823867, 2, [2, 37, 3186809]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨245013047, 5, [2, 293, 293, 1427]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨122503, 5, [2, 3, 17, 1201]⟩,
  ⟨1871, 14, [2, 5, 11, 17]⟩,
  ⟨458406227, 2, [2, 1871, 122503]⟩,
  ⟨41, 0, []⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨26309, 2, [2, 2, 6577]⟩,
  ⟨81768373, 6, [2, 2, 3, 7, 37, 26309]⟩,
  ⟨6705006587, 2, [2, 41, 81768373]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨47, 0, []⟩,
  ⟨10843277, 2, [2, 2, 47, 137, 421]⟩,
  ⟨200795803487, 5, [2, 47, 197, 10843277]⟩,
  ⟨977, 3, [2, 2, 2, 2, 61]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨729457511, 17, [2, 5, 197, 379, 977]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨729457513, 10, [2, 2, 2, 3, 7, 7, 23, 149, 181]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨21523, 2, [2, 3, 17, 211]⟩,
  ⟨729457517, 2, [2, 2, 37, 229, 21523]⟩,
  ⟨83, 0, []⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨521041, 14, [2, 2, 2, 2, 3, 5, 13, 167]⟩,
  ⟨5210411, 6, [2, 5, 521041]⟩,
  ⟨729457541, 3, [2, 2, 5, 7, 5210411]⟩,
  ⟨434201, 6, [2, 2, 2, 5, 5, 13, 167]⟩,
  ⟨18236443, 2, [2, 3, 7, 434201]⟩,
  ⟨729457721, 3, [2, 2, 2, 5, 18236443]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨136093, 5, [2, 2, 3, 11, 1031]⟩,
  ⟨544373, 2, [2, 2, 136093]⟩,
  ⟨729459821, 2, [2, 2, 5, 67, 544373]⟩,
  ⟨499649, 3, [2, 2, 2, 2, 2, 2, 37, 211]⟩,
  ⟨729487541, 2, [2, 2, 5, 73, 499649]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨37783, 3, [2, 3, 3, 2099]⟩,
  ⟨1586887, 5, [2, 3, 7, 37783]⟩,
  ⟨729968021, 2, [2, 2, 5, 23, 1586887]⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨2521, 17, [2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨739157201, 3, [2, 2, 2, 2, 5, 5, 733, 2521]⟩,
  ⟨7297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 19]⟩,
  ⟨952550381, 2, [2, 2, 5, 61, 107, 7297]⟩,
  ⟨1877, 2, [2, 2, 7, 67]⟩,
  ⟨15017, 3, [2, 2, 2, 1877]⟩,
  ⟨7658671, 11, [2, 3, 5, 17, 15017]⟩,
  ⟨7199150741, 7, [2, 2, 5, 47, 7658671]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨3119807, 5, [2, 17, 89, 1031]⟩,
  ⟨201289947641, 3, [2, 2, 2, 5, 1613, 3119807]⟩,
  ⟨1543, 5, [2, 3, 257]⟩,
  ⟨6173, 2, [2, 2, 1543]⟩,
  ⟨12347, 2, [2, 6173]⟩,
  ⟨469589, 2, [2, 2, 7, 31, 541]⟩,
  ⟨939179, 2, [2, 469589]⟩,
  ⟨7421467592321, 3, [2, 2, 2, 2, 2, 2, 2, 5, 12347, 939179]⟩,
  ⟨187303, 10, [2, 3, 19, 31, 53]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨99445156397, 2, [2, 2, 23, 29, 199, 187303]⟩,
  ⟨97, 0, []⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨9337, 5, [2, 2, 2, 3, 389]⟩,
  ⟨99445156399, 6, [2, 3, 3, 7, 137, 617, 9337]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨11863, 3, [2, 3, 3, 659]⟩,
  ⟨49722578201, 3, [2, 2, 2, 5, 5, 19, 1103, 11863]⟩,
  ⟨99445156403, 2, [2, 49722578201]⟩,
  ⟨587, 2, [2, 293]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨149099, 2, [2, 127, 587]⟩,
  ⟨99445156427, 2, [2, 7, 11, 61, 71, 149099]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨2220551, 7, [2, 5, 5, 89, 499]⟩,
  ⟨159879673, 10, [2, 2, 2, 3, 3, 2220551]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨99445156607, 5, [2, 311, 159879673]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨6521, 6, [2, 2, 2, 5, 163]⟩,
  ⟨1433, 3, [2, 2, 2, 179]⟩,
  ⟨99445158707, 2, [2, 17, 313, 1433, 6521]⟩,
  ⟨7001, 3, [2, 2, 2, 5, 5, 5, 7]⟩,
  ⟨859, 2, [2, 3, 11, 13]⟩,
  ⟨7102213, 2, [2, 2, 3, 13, 53, 859]⟩,
  ⟨99445186427, 2, [2, 7001, 7102213]⟩,
  ⟨1193, 3, [2, 2, 2, 149]⟩,
  ⟨41678821, 6, [2, 2, 3, 3, 3, 5, 79, 977]⟩,
  ⟨99445666907, 2, [2, 1193, 41678821]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨813443, 2, [2, 7, 97, 599]⟩,
  ⟨1626887, 5, [2, 813443]⟩,
  ⟨49727428043, 2, [2, 17, 29, 31, 1626887]⟩,
  ⟨99454856087, 5, [2, 49727428043]⟩,
  ⟨50388397, 2, [2, 2, 3, 73, 97, 593]⟩,
  ⟨99668249267, 2, [2, 23, 43, 50388397]⟩,
  ⟨23893, 5, [2, 2, 3, 11, 181]⟩,
  ⟨3323, 2, [2, 11, 151]⟩,
  ⟨105914849627, 2, [2, 23, 29, 3323, 23893]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨300005646527, 5, [2, 23, 29, 271, 467, 1777]⟩,
  ⟨15031, 3, [2, 3, 3, 5, 167]⟩,
  ⟨90187, 2, [2, 3, 15031]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨31253, 2, [2, 2, 13, 601]⟩,
  ⟨62507, 2, [2, 31253]⟩,
  ⟨7520183291207, 5, [2, 23, 29, 62507, 90187]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨28619, 2, [2, 41, 349]⟩,
  ⟨1033, 5, [2, 2, 2, 3, 43]⟩,
  ⟨6199, 3, [2, 3, 1033]⟩,
  ⟨354818363, 2, [2, 6199, 28619]⟩,
  ⟨304349708683607, 5, [2, 23, 29, 643, 354818363]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨101051, 2, [2, 5, 5, 43, 47]⟩,
  ⟨1818919, 6, [2, 3, 3, 101051]⟩,
  ⟨9512946371, 2, [2, 5, 523, 1818919]⟩,
  ⟨818113387907, 2, [2, 43, 9512946371]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨7393, 5, [2, 2, 2, 2, 2, 3, 7, 11]⟩,
  ⟨29573, 2, [2, 2, 7393]⟩,
  ⟨625468951, 3, [2, 3, 3, 5, 5, 47, 29573]⟩,
  ⟨818113387909, 2, [2, 2, 3, 109, 625468951]⟩,
  ⟨232081, 14, [2, 2, 2, 2, 3, 5, 967]⟩,
  ⟨62661871, 3, [2, 3, 3, 3, 5, 232081]⟩,
  ⟨6015539617, 7, [2, 2, 2, 2, 2, 3, 62661871]⟩,
  ⟨818113387913, 3, [2, 2, 2, 17, 6015539617]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨6691, 2, [2, 3, 5, 223]⟩,
  ⟨1966618721, 3, [2, 2, 2, 2, 2, 5, 11, 167, 6691]⟩,
  ⟨818113387937, 3, [2, 2, 2, 2, 2, 13, 1966618721]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨293440957, 5, [2, 2, 3, 101, 197, 1229]⟩,
  ⟨818113388117, 2, [2, 2, 17, 41, 293440957]⟩,
  ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨3229, 6, [2, 2, 3, 269]⟩,
  ⟨368107, 2, [2, 3, 19, 3229]⟩,
  ⟨818113390217, 3, [2, 2, 2, 353, 787, 368107]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨18521, 3, [2, 2, 2, 5, 463]⟩,
  ⟨111127, 3, [2, 3, 18521]⟩,
  ⟨818113417937, 3, [2, 2, 2, 2, 19, 61, 397, 111127]⟩,
  ⟨23029, 2, [2, 2, 3, 19, 101]⟩,
  ⟨56374993, 15, [2, 2, 2, 2, 3, 3, 17, 23029]⟩,
  ⟨907, 2, [2, 3, 151]⟩,
  ⟨818113898417, 3, [2, 2, 2, 2, 907, 56374993]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨10181, 2, [2, 2, 5, 509]⟩,
  ⟨461, 2, [2, 2, 5, 23]⟩,
  ⟨204530771899, 2, [2, 3, 3, 3, 3, 269, 461, 10181]⟩,
  ⟨818123087597, 2, [2, 2, 204530771899]⟩,
  ⟨7177, 10, [2, 2, 2, 3, 13, 23]⟩,
  ⟨68468581, 10, [2, 2, 3, 3, 5, 53, 7177]⟩,
  ⟨1232434459, 2, [2, 3, 3, 68468581]⟩,
  ⟨818336480777, 3, [2, 2, 2, 83, 1232434459]⟩,
  ⟨2633, 3, [2, 2, 2, 7, 47]⟩,
  ⟨7509317, 2, [2, 2, 23, 31, 2633]⟩,
  ⟨6863, 5, [2, 47, 73]⟩,
  ⟨824583081137, 3, [2, 2, 2, 2, 6863, 7509317]⟩,
  ⟨166849, 17, [2, 2, 2, 2, 2, 2, 3, 11, 79]⟩,
  ⟨25439, 7, [2, 7, 23, 79]⟩,
  ⟨1526341, 2, [2, 2, 3, 5, 25439]⟩,
  ⟨1018673878037, 2, [2, 2, 166849, 1526341]⟩,
  ⟨83585459, 2, [2, 11, 47, 229, 353]⟩,
  ⟨2059712880679, 3, [2, 3, 3, 37, 37, 83585459]⟩,
  ⟨8238851522717, 2, [2, 2, 2059712880679]⟩,
  ⟨4691, 2, [2, 5, 7, 67]⟩,
  ⟨506629, 2, [2, 2, 3, 3, 3, 4691]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨53269, 7, [2, 2, 3, 23, 193]⟩,
  ⟨958843, 3, [2, 3, 3, 53269]⟩,
  ⟨305068376915117, 2, [2, 2, 157, 506629, 958843]⟩,
  ⟨1153, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨1523, 2, [2, 761]⟩,
  ⟨569, 3, [2, 2, 2, 71]⟩,
  ⟨44383, 3, [2, 3, 13, 569]⟩,
  ⟨177533, 2, [2, 2, 44383]⟩,
  ⟨13083579445057937, 3, [2, 2, 2, 2, 43, 61, 1153, 1523, 177533]⟩,
  ⟨637423, 3, [2, 3, 23, 31, 149]⟩,
  ⟨28477, 2, [2, 2, 3, 3, 7, 113]⟩,
  ⟨113909, 2, [2, 2, 28477]⟩,
  ⟨7986903815771, 10, [2, 5, 11, 113909, 637423]⟩,
  ⟨9791, 11, [2, 5, 11, 89]⟩,
  ⟨19583, 5, [2, 9791]⟩,
  ⟨117499, 2, [2, 3, 19583]⟩,
  ⟨7986903815773, 2, [2, 2, 3, 3, 3, 3, 7, 17, 41, 43, 117499]⟩,
  ⟨127301, 2, [2, 2, 5, 5, 19, 67]⟩,
  ⟨3309827, 2, [2, 13, 127301]⟩,
  ⟨7986903815777, 3, [2, 2, 2, 2, 2, 73, 1033, 3309827]⟩,
  ⟨1619339, 2, [2, 7, 23, 47, 107]⟩,
  ⟨7986903815801, 6, [2, 2, 2, 5, 5, 7, 13, 271, 1619339]⟩,
  ⟨4003, 2, [2, 3, 23, 29]⟩,
  ⟨21760309, 2, [2, 2, 3, 3, 151, 4003]⟩,
  ⟨12882102929, 3, [2, 2, 2, 2, 37, 21760309]⟩,
  ⟨7986903815981, 2, [2, 2, 5, 31, 12882102929]⟩,
  ⟨87269491, 2, [2, 3, 3, 5, 7, 7, 7, 11, 257]⟩,
  ⟨4538013533, 2, [2, 2, 13, 87269491]⟩,
  ⟨7986903818081, 3, [2, 2, 2, 2, 2, 5, 11, 4538013533]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨2399, 11, [2, 11, 109]⟩,
  ⟨4799, 7, [2, 2399]⟩,
  ⟨633469, 2, [2, 2, 3, 11, 4799]⟩,
  ⟨7986903845801, 3, [2, 2, 2, 5, 5, 11, 11, 521, 633469]⟩,
  ⟨2351, 13, [2, 5, 5, 47]⟩,
  ⟨14107, 2, [2, 3, 2351]⟩,
  ⟨2141, 2, [2, 2, 5, 107]⟩,
  ⟨7986904326281, 3, [2, 2, 2, 5, 11, 601, 2141, 14107]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨4373, 2, [2, 2, 1093]⟩,
  ⟨8747, 2, [2, 4373]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨25463, 5, [2, 29, 439]⟩,
  ⟨7986913515461, 2, [2, 2, 5, 11, 163, 8747, 25463]⟩,
  ⟨2861, 2, [2, 2, 5, 11, 13]⟩,
  ⟨57221, 2, [2, 2, 5, 2861]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨79309, 2, [2, 2, 3, 3, 2203]⟩,
  ⟨7987126908641, 6, [2, 2, 2, 2, 2, 5, 11, 57221, 79309]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨7883, 2, [2, 7, 563]⟩,
  ⟨15767, 5, [2, 7883]⟩,
  ⟨882953, 3, [2, 2, 2, 7, 15767]⟩,
  ⟨823, 3, [2, 3, 137]⟩,
  ⟨7993373509001, 6, [2, 2, 2, 5, 5, 5, 11, 823, 882953]⟩,
  ⟨9151, 3, [2, 3, 5, 5, 61]⟩,
  ⟨14916131, 6, [2, 5, 163, 9151]⟩,
  ⟨8187464305901, 2, [2, 2, 5, 5, 11, 499, 14916131]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨7759, 3, [2, 3, 3, 431]⟩,
  ⟨220929767, 5, [2, 23, 619, 7759]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨15407641950581, 2, [2, 2, 5, 11, 317, 220929767]⟩,
  ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩,
  ⟨1697, 3, [2, 2, 2, 2, 2, 53]⟩,
  ⟨33941, 2, [2, 2, 5, 1697]⟩,
  ⟨4057, 5, [2, 2, 2, 3, 13, 13]⟩,
  ⟨312237167342981, 2, [2, 2, 5, 11, 11, 937, 4057, 33941]⟩,
  ⟨1129, 11, [2, 2, 2, 3, 47]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨10096651, 2, [2, 3, 3, 3, 3, 3, 3, 5, 5, 277]⟩,
  ⟨5950340107039, 6, [2, 3, 3, 29, 1129, 10096651]⟩,
  ⟨13090748235485801, 3, [2, 2, 2, 5, 5, 11, 5950340107039]⟩,
  ⟨3767, 5, [2, 7, 269]⟩,
  ⟨30137, 3, [2, 2, 2, 3767]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨1367, 5, [2, 683]⟩,
  ⟨164789117, 2, [2, 2, 1367, 30137]⟩,
  ⟨5601182086831, 13, [2, 3, 5, 11, 103, 164789117]⟩,
  ⟨614897769492307181, 3, [2, 2, 5, 11, 499, 5601182086831]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem all_valid : verifyAll [] certs = true := by decide +kernel

private theorem listed_prime {p : ℕ} (h : p ∈ certs.map PrimeEntry.p) : p.Prime :=
  verifyAll_sound (by simp) all_valid p h

private def base (i : ℕ) : ℕ := ([86351, 235313357, 729457511, 99445156397, 818113387907, 7986903815771] : List ℕ).getD i 0

private def divisor (i : ℕ) : ℕ := ([392807, 848429, 35171, 2856863, 71323471, 306827] : List ℕ).getD i 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem data_valid : ∀ i : Fin 6, 101 < base i ∧ base i ∈ certs.map PrimeEntry.p ∧
    (∀ j : Fin 16, 1 ≤ j.val → j.val < 11+i.val → base i + plain j.val ∈ certs.map PrimeEntry.p) ∧
    2 ≤ divisor i ∧ divisor i < base i + plain (11+i.val) ∧
    divisor i ∣ base i + plain (11+i.val) := by decide +kernel

private theorem six {n : ℕ} (h11 : 11 ≤ n) (h16 : n ≤ 16) :
    ∃ p, constellation n p := by
  let i : Fin 6 := ⟨n-11, by omega⟩
  have he : 11+i.val=n := by dsimp [i]; omega
  obtain ⟨hbig,hp,hpr,h2,hlt,hd⟩ := data_valid i
  rw [he] at hpr hlt hd
  refine ⟨base i, hbig, listed_prime hp, ?_, Nat.not_prime_of_dvd_of_lt hd h2 hlt⟩
  intro j hj hjn
  exact listed_prime (hpr ⟨j, by omega⟩ hj hjn)

/-- A237196 assumes every value from 11 through 16. -/
theorem lengths_eleven_to_sixteen {n : ℕ} (h11 : 11 ≤ n) (h16 : n ≤ 16) :
    ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  obtain ⟨p, hp⟩ := six h11 h16
  exact from_constellation (by omega) (by omega) hp

/-- Find prime translates of the first primorials for the four lengths 17 through 20. -/
def H1 : Prop :=
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
  let P (m : ℕ) := ∏ i ∈ Finset.range m, primes.getD i 0
  ∀ n : ℕ, 17 ≤ n → n ≤ 20 → ∃ p : ℕ, 101 < p ∧ p.Prime ∧
    (∀ j : ℕ, 1 ≤ j → j < n → (p+P j).Prime) ∧ ¬ (p+P n).Prime

/-- Find prime translates of the first primorials for the five lengths 21 through 25. -/
def H2 : Prop :=
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
  let P (m : ℕ) := ∏ i ∈ Finset.range m, primes.getD i 0
  ∀ n : ℕ, 21 ≤ n → n ≤ 25 → ∃ p : ℕ, 101 < p ∧ p.Prime ∧
    (∀ j : ℕ, 1 ≤ j → j < n → (p+P j).Prime) ∧ ¬ (p+P n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a372648_R1_H1_R1.H2 := by
  intro lower upper n h11 h25
  by_cases h16 : n ≤ 16
  · exact lengths_eleven_to_sixteen h11 h16
  have h : ∃ p, constellation n p := by
    by_cases h20 : n ≤ 20
    · exact lower n (by omega) h20
    · exact upper n (by omega) h25
  obtain ⟨p, hp⟩ := h
  exact from_constellation (by omega) h25 hp

end OMA.R_oeis_a372648_R1_H1_R1_H2_R1
