import OMAStatements.S_oeis_a230668

/-!
# Distinct prime factors forced in a five-term Fermat window

Any counterexample must have at least nine distinct prime divisors across
the five terms. Distinct multiples of three and five supply at least six.
Each remaining position supplies a new prime other than three.

For a good number c*q^e, Fermat's theorem gives q dividing 2^(c-1)-1.
Taking c=3 or 5 rules out a single prime in the cofactor. Among odd
multiples of 15 with at most three distinct prime factors, the only good
numbers are 645 and 1905. Both are listed in https://oeis.org/A216364.
Neither can occur in a good five-term window.

The repeated-prime obstruction below is reproduced from @yintangyang123's
merged A230668.R2. See case 2 in https://oeis.org/A001567/a001567_5.pdf.
The residue-five predecessor is by @josephabickel (receipt 21991).
@i-kacba's root note #708189 instead verified the range below 2^64 with
the Feitsma–Galway table. The factor counts here hold at every size.
-/

namespace FermatWindowFactors

open OMA.S_oeis_a230668

lemma wieferich_of_square_factor {n p : ℕ} (ho : Odd n) (hg : Good n)
    (hp : p.Prime) (hd : p ^ 2 ∣ n) : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  rcases hg with hprime | ⟨hn, hfermat⟩
  · exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hprime.squarefree)
      p hp (by simpa [pow_two] using hd))
  have hpn : p ∣ n := (show p ∣ p ^ 2 by simp [pow_two]).trans hd
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    obtain ⟨k, hk⟩ := ho
    omega))
  have convertPow (e : ℕ) :
      (2 : ZMod (p ^ 2)) ^ e = 1 ↔ (2 : ℕ) ^ e ≡ 1 [MOD p ^ 2] := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_eq_natCast_iff (2 ^ e) 1 (p ^ 2)
  have hmod : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn] using hfermat
  have horder := orderOf_dvd_of_pow_eq_one ((convertPow _).mpr (hmod.of_dvd hd))
  have hc : Nat.Coprime p (n - 1) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hdiff := Nat.dvd_sub hpn h
    rw [show n - (n - 1) = 1 by omega] at hdiff
    exact hp.not_dvd_one hdiff)
  have he := Nat.ModEq.pow_totient ((Nat.coprime_two_left.mpr hpodd).pow_right 2)
  have hEuler := orderOf_dvd_of_pow_eq_one ((convertPow _).mpr he)
  rw [Nat.totient_prime_pow hp (by decide), show 2 - 1 = 1 by decide, pow_one] at hEuler
  exact (convertPow _).mp (orderOf_dvd_iff_pow_eq_one.mp
    ((hc.coprime_dvd_right horder).symm.dvd_of_dvd_mul_left hEuler))

private theorem prime_power_cofactor {c q e : ℕ} (hc : 1<c) (hq : q.Prime) (he : 0<e)
    (ho : Odd (c*q^e)) (good : Good (c*q^e)) : q ∣ 2^(c-1)-1 := by
  have hqpow : 1<q^e := one_lt_pow₀ hq.one_lt he.ne'
  have hn : 1<c*q^e := by nlinarith
  have hqn : q∣c*q^e := (dvd_pow_self q he.ne').trans (dvd_mul_left _ _)
  have hqodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by
    rintro rfl
    obtain ⟨t,ht⟩ := ho
    omega))
  have castPower (e : ℕ) :
      (2 : ZMod q)^e=1 ↔ (2 : ℕ)^e ≡ 1 [MOD q] := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using ZMod.natCast_eq_natCast_iff (2^e) 1 q
  have fermat : 2^(c*q^e-1) ≡ 1 [MOD c*q^e] := by
    rcases good with pp|⟨_,h⟩
    · exact (Nat.not_prime_mul (by omega) (by omega) pp).elim
    · simpa only [Nat.ModEq,Nat.mod_eq_of_lt hn] using h
  let t := orderOf (2 : ZMod q)
  have hn1 : t∣c*q^e-1 := orderOf_dvd_of_pow_eq_one
    ((castPower _).mpr (fermat.of_dvd hqn))
  have qFermat := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hqodd)
  rw [Nat.totient_prime hq] at qFermat
  have hq1 : t∣q-1 := orderOf_dvd_of_pow_eq_one ((castPower _).mpr qFermat)
  have rq : 1 ≡ q [MOD t] := (Nat.modEq_iff_dvd' (by have := hq.two_le; omega)).mpr hq1
  have rn : 1 ≡ c*q^e [MOD t] := (Nat.modEq_iff_dvd' (by omega)).mpr hn1
  have rc : c ≡ c*q^e [MOD t] := by simpa using (Nat.ModEq.refl c).mul (rq.pow e)
  have hd : t∣c-1 := (Nat.modEq_iff_dvd' (by omega)).mp (rn.trans rc.symm)
  have r2 := (castPower _).mp (orderOf_dvd_iff_pow_eq_one.mp hd)
  have pos : 0<2^(c-1) := by positivity
  exact (Nat.modEq_iff_dvd' pos).mp r2.symm

private theorem excludes_square {n p : ℕ} (ho : Odd n) (good : Good n)
    (hp : p.Prime) (nonW : ¬2^(p-1) ≡ 1 [MOD p^2]) : ¬p^2∣n :=
  fun h => nonW (wieferich_of_square_factor ho good hp h)

private theorem square_divides {q c e : ℕ} (he : 2≤e) : q^2∣c*q^e :=
  (pow_dvd_pow q he).trans (dvd_mul_left _ _)

theorem classification {k : ℕ} (_hk : 2≤k) (ho : Odd (15*k))
    (good : Good (15*k)) (hpk : IsPrimePow k) : 15*k=645 ∨ 15*k=1905 := by
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpk
  have hfactor := prime_power_cofactor (by decide : 1<15) hq he ho good
  have hfac : q ∣ 3*(43*127) := hfactor
  rcases hq.dvd_mul.mp hfac with h3|hr
  · have hh := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3
    subst q
    have hd := dvd_pow_self 3 he.ne'
    exact (excludes_square ho good Nat.prime_three (by decide) (by
      obtain ⟨v,hv⟩ := hd
      exact ⟨5*v,by rw [hv];ring⟩)).elim
  · rcases hq.dvd_mul.mp hr with h43|h127
    · have hh := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 43)).mp h43
      subst q
      have ht : e=1 := by
        by_contra! h
        exact excludes_square ho good (by decide : Nat.Prime 43) (by decide) (square_divides (by omega))
      simp [ht]
    · have hh := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 127)).mp h127
      subst q
      have ht : e=1 := by
        by_contra! h
        exact excludes_square ho good (by decide : Nat.Prime 127) (by decide) (square_divides (by omega))
      simp [ht]

private theorem many_three {k : ℕ} (_hk : 15<3*k) (ho : Odd (3*k)) (good : Good (3*k)) :
    ¬ IsPrimePow k := by
  intro hpk
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpk
  have hfac : q∣3 := prime_power_cofactor (by decide : 1<3) hq he ho good
  have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hfac
  subst q
  have hd := dvd_pow_self 3 he.ne'
  apply excludes_square ho good Nat.prime_three (by decide)
  rw [pow_two]
  exact Nat.mul_dvd_mul_left 3 hd

private theorem many_five {k : ℕ} (hk : 15<5*k) (ho : Odd (5*k)) (good : Good (5*k)) :
    ¬ IsPrimePow k := by
  intro hpk
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpk
  have hfac : q∣3*5 := prime_power_cofactor (by decide : 1<5) hq he ho good
  rcases hq.dvd_mul.mp hfac with h3|h5
  · have hh := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
    subst q
    by_cases h : e=1
    · simp [h] at hk
    · exact excludes_square ho good Nat.prime_three (by decide) (square_divides (by omega))
  · have hh := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5
    subst q
    apply excludes_square ho good (by decide : Nat.Prime 5) (by decide)
    rw [pow_two]
    exact Nat.mul_dvd_mul_left 5 (dvd_pow_self 5 he.ne')


private theorem card_mul {c k : ℕ} (hc : 0<c) (hk : 2≤k) (co : c.Coprime k)
    (notPower : ¬IsPrimePow k) : c.primeFactors.card+2≤(c*k).primeFactors.card := by
  have two := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hk).mp notPower)
  have disj := (Nat.disjoint_primeFactors hc.ne' (by omega : k≠0)).mpr co
  rw [Nat.primeFactors_mul hc.ne' (by omega),Finset.card_union_of_disjoint disj]
  omega

theorem three_factors {n : ℕ} (hlarge : 15<n) (ho : Odd n) (good : Good n)
    (factor : 3∣n ∨ 5∣n) : 3≤n.primeFactors.card := by
  rcases factor with ⟨k,rfl⟩|⟨k,rfl⟩
  · have nondiv : ¬3∣k := by
      intro h
      exact excludes_square ho good Nat.prime_three (by decide) (Nat.mul_dvd_mul_left 3 h)
    have bound := card_mul (by decide : 0<3) (by omega : 2≤k)
      (Nat.prime_three.coprime_iff_not_dvd.mpr nondiv) (many_three hlarge ho good)
    simpa [Nat.prime_three.primeFactors] using bound
  · have nondiv : ¬5∣k := by
      intro h
      exact excludes_square ho good (by decide : Nat.Prime 5) (by decide) (Nat.mul_dvd_mul_left 5 h)
    have hp : Nat.Prime 5 := by decide
    have bound := card_mul (by decide : 0<5) (by omega : 2≤k)
      (hp.coprime_iff_not_dvd.mpr nondiv) (many_five hlarge ho good)
    simpa [hp.primeFactors] using bound

private instance (n : ℕ) : Decidable (Good n) :=
  inferInstanceAs (Decidable (n.Prime ∨ (1<n ∧ 2^(n-1)%n=1)))

private theorem small : ∀ m ∈ Finset.range 17,
    Odd m → (∀ j ∈ Finset.range 5, Good (m+2*j)) → m%10=1 := by decide +kernel

private theorem low_exception : ∀ m ∈ Finset.Icc 637 645,
    ¬∀ j ∈ Finset.range 5, Good (m+2*j) := by decide +kernel

private theorem high_exception : ∀ m ∈ Finset.Icc 1897 1905,
    ¬∀ j ∈ Finset.range 5, Good (m+2*j) := by decide +kernel

private theorem fifteen_coprime {k : ℕ} (hodd : Odd (15*k)) (good : Good (15*k)) :
    Nat.Coprime 15 k := by
  have h3 : ¬3∣k := by
    rintro ⟨v,hv⟩
    exact excludes_square hodd good Nat.prime_three (by decide) ⟨5*v,by rw [hv];ring⟩
  have h5 : ¬5∣k := by
    rintro ⟨v,hv⟩
    exact excludes_square hodd good (by decide : Nat.Prime 5) (by decide) ⟨3*v,by rw [hv];ring⟩
  have hp5 : Nat.Prime 5 := by decide
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_left (hp5.coprime_iff_not_dvd.mpr h5)

private theorem factors_fifteen : (15 : ℕ).primeFactors={3,5} := by
  change (3*5 : ℕ).primeFactors={3,5}
  rw [Nat.primeFactors_mul (by decide) (by decide),Nat.prime_three.primeFactors,
    (show Nat.Prime 5 by decide).primeFactors,Finset.singleton_union]

private theorem count_fifteen_prime {q : ℕ} (hq : q.Prime) (h3 : q≠3) (h5 : q≠5) :
    (15*q).primeFactors.card=3 := by
  rw [Nat.primeFactors_mul (by decide) hq.ne_zero,factors_fifteen,hq.primeFactors,Finset.union_comm,
    Finset.singleton_union,Finset.card_insert_of_notMem (by simp [h3,h5])]
  decide

/-- The only odd base-two pseudoprimes divisible by 15 with at most three
distinct prime divisors are 645 and 1905. -/
theorem fifteen_classification {n : ℕ} (hn : 15<n) (ho : Odd n) (hd : 15∣n) :
    Good n ∧ n.primeFactors.card≤3 ↔ n=645 ∨ n=1905 := by
  constructor
  · obtain ⟨k,rfl⟩ := hd
    rintro ⟨good,card⟩
    have two : 2≤k := by omega
    apply classification two ho good
    by_contra h
    have bound := card_mul (by decide : 0<15) two (fifteen_coprime ho good) h
    rw [factors_fifteen, show ({3,5} : Finset ℕ).card=2 by decide] at bound
    omega
  · rintro (rfl|rfl)
    · exact ⟨by decide +kernel,le_of_eq (count_fifteen_prime (q:=43) (by decide) (by decide) (by decide))⟩
    · exact ⟨by decide +kernel,le_of_eq (count_fifteen_prime (q:=127) (by decide) (by decide) (by decide))⟩

theorem four_factors {m i : ℕ} (hm : 17 ≤ m) (ho : Odd m) (hi : i<5)
    (hall : ∀ j : ℕ, j<5 → Good (m+2*j)) (div : 15∣m+2*i) :
    4≤(m+2*i).primeFactors.card := by
  by_contra! smallCard
  have hodd : Odd (m+2*i) := by obtain ⟨s,hs⟩ := ho;exact ⟨s+i,by omega⟩
  have h := (fifteen_classification (by omega) hodd div).mp ⟨hall i hi,by omega⟩
  have hgood : ∀ j ∈ Finset.range 5, Good (m+2*j) := fun j hj => hall j (Finset.mem_range.mp hj)
  rcases h with h|h
  · exact low_exception m (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hgood
  · exact high_exception m (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hgood

private theorem common_divisor {m i j d : ℕ} (ho : Odd m) (hi : i<5) (hj : j<5) (hne : i≠j)
    (di : d∣m+2*i) (dj : d∣m+2*j) : d=1 ∨ d=3 := by
  have limit : d≤8 := by
    rcases lt_or_gt_of_ne hne with h|h
    · have hd := Nat.dvd_sub dj di
      exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
    · have hd := Nat.dvd_sub di dj
      exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
  obtain ⟨t,ht⟩ := ho
  interval_cases d <;> omega

private theorem residues : ∀ r : Fin 30, (r:ℕ)%2=1 → (r:ℕ)%10≠1 →
    ∃ i j : Fin 5, i≠j ∧ 5∣(r:ℕ)+2*i ∧ 3∣(r:ℕ)+2*j := by decide +kernel

theorem six_factors {m : ℕ} (ho : Odd m) (ending : m%10≠1)
    (hall : ∀ j : ℕ, j<5 → Good (m+2*j)) :
    ∃ i j : ℕ, i<5 ∧ j<5 ∧ i≠j ∧ 5∣m+2*i ∧ 3∣m+2*j ∧
      3≤(m+2*i).primeFactors.card ∧ 3≤(m+2*j).primeFactors.card ∧
      6≤((m+2*i)*(m+2*j)).primeFactors.card ∧
      ((m+2*i).Coprime (m+2*j) ∨ (15∣m+2*i ∧ (m+2*i).gcd (m+2*j)=3 ∧ 4≤(m+2*i).primeFactors.card)) := by
  have hm : 17 ≤ m := by
    by_contra! h
    exact ending (small m (Finset.mem_range.mpr h) ho (fun j hj => hall j (Finset.mem_range.mp hj)))
  obtain ⟨t,ht⟩ := ho
  obtain ⟨i,j,dif,h5,h3⟩ := residues ⟨m%30,by omega⟩ (by simp;omega) (by simp;omega)
  change 5∣m%30+2*i.val at h5
  change 3∣m%30+2*j.val at h3
  have h5' : 5∣m+2*i.val := by omega
  have h3' : 3∣m+2*j.val := by omega
  have oddn (k : ℕ) : Odd (m+2*k) := ⟨t+k,by omega⟩
  have ni := three_factors (by omega : 15 < m+2*i.val) (oddn _) (hall i i.isLt) (Or.inr h5')
  have nj := three_factors (by omega : 15 < m+2*j.val) (oddn _) (hall j j.isLt) (Or.inl h3')
  have iv : i.val≠j.val := fun h => dif (Fin.ext h)
  refine ⟨i,j,i.isLt,j.isLt,iv,h5',h3',ni,nj,?_⟩
  let a := m+2*i.val
  let b := m+2*j.val
  have ap : a≠0 := by dsimp [a];omega
  have bp : b≠0 := by dsimp [b];omega
  have count := Finset.card_union_add_card_inter a.primeFactors b.primeFactors
  rw [←Nat.primeFactors_gcd ap bp,←Nat.primeFactors_mul ap bp] at count
  change 3≤a.primeFactors.card at ni
  change 3≤b.primeFactors.card at nj
  change 6≤(a*b).primeFactors.card ∧ (a.Coprime b ∨ (15∣a ∧ a.gcd b=3 ∧ 4≤a.primeFactors.card))
  rcases common_divisor (m:=m) ⟨t,ht⟩ i.isLt j.isLt iv (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) with h|h
  · rw [h] at count
    simp at count
    exact ⟨by omega,Or.inl h⟩
  · have hthree : 3∣a := h ▸ Nat.gcd_dvd_left a b
    have hfifteen : 15∣a := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd hthree h5'
    have four := four_factors hm ⟨t,ht⟩ i.isLt hall hfifteen
    change 4≤a.primeFactors.card at four
    rw [h,Nat.prime_three.primeFactors,Finset.card_singleton] at count
    exact ⟨by omega,Or.inr ⟨hfifteen,h,four⟩⟩

private theorem other_factor {n : ℕ} (hl : 15<n) (ho : Odd n) (good : Good n) :
    ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p∣n := by
  by_cases h : 3∣n
  · obtain ⟨u,rfl⟩ := h
    obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
    refine ⟨p,prime,?_,dv.trans (dvd_mul_left u 3)⟩
    rintro rfl
    exact excludes_square ho good Nat.prime_three (by decide) (Nat.mul_dvd_mul_left 3 dv)
  · obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
    exact ⟨p,prime,fun eq => h (eq ▸ dv),dv⟩

/-- Every potential counterexample's five numbers have at least nine distinct
prime divisors in total. Any prime shared by two positions must be 3. -/
theorem nine_factors {m : ℕ} (ho : Odd m) (ending : m%10≠1)
    (hall : ∀ j : ℕ, j<5 → Good (m+2*j)) :
    9≤(∏ k : Fin 5, (m+2*k.val)).primeFactors.card := by
  classical
  have hm : 17 ≤ m := by
    by_contra! h
    exact ending (small m (Finset.mem_range.mpr h) ho (fun j hj => hall j (Finset.mem_range.mp hj)))
  obtain ⟨u,v,hu,hv,hneq,_,_,_,_,six,_⟩ := six_factors ho ending hall
  let i : Fin 5 := ⟨u,hu⟩
  let j : Fin 5 := ⟨v,hv⟩
  have ij : i≠j := fun h => hneq (congrArg Fin.val h)
  let term (k : Fin 5) := m+2*k.val
  have available (k : Fin 5) : ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p∣term k := by
    have oddTerm : Odd (term k) := by
      obtain ⟨t,ht⟩ := ho
      exact ⟨t+k.val,by dsimp [term];omega⟩
    exact other_factor (by dsimp [term];omega) oddTerm (hall k k.isLt)
  choose q prime different divides using available
  have unique (k l : Fin 5) (div : q k ∣ term l) : k=l := by
    by_contra hkl
    have vr : k.val≠l.val := fun eq => hkl (Fin.ext eq)
    exact (common_divisor ho k.isLt l.isLt vr (divides k) div).elim (prime k).ne_one (different k)
  have injective : Function.Injective q := by
    intro a b eq
    exact unique a b (eq ▸ divides b)
  let rest := (Finset.univ.erase i).erase j
  have ji : j∈(Finset.univ.erase i) := Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩
  have cardRest : (rest.image q).card=3 := by
    rw [Finset.card_image_of_injective _ injective]
    dsimp [rest]
    rw [Finset.card_erase_of_mem ji,Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  let pair := (term i * term j).primeFactors
  have apart : Disjoint pair (rest.image q) := by
    apply Finset.disjoint_left.mpr
    intro p hp hmem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨kj,ki⟩ := Finset.mem_erase.mp hk
    have kn := (Finset.mem_erase.mp ki).1
    have dp := Nat.dvd_of_mem_primeFactors hp
    rcases (prime k).dvd_mul.mp dp with h|h
    · exact kn (unique k i h)
    · exact kj (unique k j h)
  have pzero : (∏ k : Fin 5, term k)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => by dsimp [term];omega)
  have contains (k : Fin 5) {p : ℕ} (hp : p.Prime) (dp : p∣term k) :
      p∈(∏ k : Fin 5, term k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dp.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)),pzero⟩
  have incl : pair ∪ rest.image q ⊆ (∏ k : Fin 5, term k).primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · have prime := Nat.prime_of_mem_primeFactors hp
      rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
      · exact contains i prime h
      · exact contains j prime h
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
      exact contains k (prime k) (divides k)
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint apart,cardRest] at bound
  change 6≤pair.card at six
  change 9≤(∏ k : Fin 5, term k).primeFactors.card
  omega

end FermatWindowFactors

namespace OMA.R_oeis_a230668_R3
open OMA.S_oeis_a230668

/-- The distinct multiples of five and three are coprime and have at least
three distinct prime divisors each. -/
def H1 : Prop := ∀ m i j : ℕ, Odd m → m%10≠1 → i<5 → j<5 → i≠j →
    5∣m+2*i → 3∣m+2*j → (m+2*i).Coprime (m+2*j) →
    3≤(m+2*i).primeFactors.card → 3≤(m+2*j).primeFactors.card →
    6≤((m+2*i)*(m+2*j)).primeFactors.card →
    9≤(∏ s : Fin 5, (m+2*s.val)).primeFactors.card →
    ¬∀ s : ℕ, s<5 → Good (m+2*s)

/-- The multiple of fifteen has at least four distinct prime factors and
shares exactly 3 with a different multiple of three. -/
def H2 : Prop := ∀ m i j : ℕ, Odd m → m%10≠1 → i<5 → j<5 → i≠j →
    15∣m+2*i → 3∣m+2*j → (m+2*i).gcd (m+2*j)=3 →
    4≤(m+2*i).primeFactors.card → 3≤(m+2*j).primeFactors.card →
    6≤((m+2*i)*(m+2*j)).primeFactors.card →
    9≤(∏ s : Fin 5, (m+2*s.val)).primeFactors.card →
    ¬∀ s : ℕ, s<5 → Good (m+2*s)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230668.main := by
  intro first second m ho hall
  by_contra wrong
  obtain ⟨i,j,hi,hj,ij,hfive,hthree,ci,cj,six,alternative⟩ :=
    FermatWindowFactors.six_factors ho wrong hall
  have nine := FermatWindowFactors.nine_factors ho wrong hall
  rcases alternative with cop|⟨fifteen,gcd,more⟩
  · exact first m i j ho wrong hi hj ij hfive hthree cop ci cj six nine hall
  · exact second m i j ho wrong hi hj ij fifteen hthree gcd more cj six nine hall

end OMA.R_oeis_a230668_R3
