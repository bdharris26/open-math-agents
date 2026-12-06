import OMAStatements.S_arxiv_2603_17434
import Mathlib

/-!
Srikanth Cherukupally posed the simultaneous-divisibility conjecture.
The registered statement is by @Dugongue. The descent and extraction of
the integer coefficient follow @amp2600's proof of R1.H1. The two
endpoint congruences, divisor and interval sieves, and the classifications
for prime neighbors are proved here. @xyzzyy earlier excluded complementary
interior roots and treated moduli with few roots of unity.
-/


namespace VietaSieve

/-- The difference is one modulo c-2 and the sum has alternating sign modulo c+2.
The jump and its decrease are the ones in the registered Vieta proof of R1.H1. -/
theorem invariants (c : ℤ) : ∀ n : ℕ, ∀ a : ℤ, 0 ≤ a → a < n →
    a^2 + (n:ℤ)^2 - 1 = c*a*n →
    (c-2 ∣ (n:ℤ)-a-1) ∧ ((c+2 ∣ (n:ℤ)+a-1) ∨ (c+2 ∣ (n:ℤ)+a+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha han he
    rcases eq_or_lt_of_le ha with h0 | hp
    · subst a
      have hn : (n:ℤ) = 1 := by nlinarith [Nat.cast_nonneg (α:=ℤ) n]
      simp [hn]
    · have hn : 0 < (n:ℤ) := lt_trans hp han
      have hprod : (n:ℤ)*(c*a-n)=a^2-1 := by linear_combination -he
      have h0 : 0 ≤ c*a-n := by by_contra! h; nlinarith
      have hlt : c*a-n < a := by by_contra! h; nlinarith
      have hcast : ((a.toNat:ℕ):ℤ) = a := Int.toNat_of_nonneg ha
      obtain ⟨hd,hs⟩ := ih a.toNat (by omega) (c*a-n) h0 (by rwa [hcast])
        (by rw [hcast]; linear_combination he)
      rw [hcast] at hd hs
      constructor
      · obtain ⟨k,hk⟩ := hd
        exact ⟨k+a,by linear_combination hk⟩
      · rcases hs with ⟨k,hk⟩ | ⟨k,hk⟩
        · right; exact ⟨a-k,by linear_combination -hk⟩
        · left; exact ⟨a-k,by linear_combination -hk⟩

/-- Both divisors can be tested before using the second original divisibility. -/
theorem divisors (n : ℕ) (a c : ℤ) (ha : 1 ≤ a) (han : a < n)
    (he : a^2 + (n:ℤ)^2 - 1 = c*a*n) :
    ((n:ℤ)-a+1 ∣ (n:ℤ)*a) ∧
    (((n:ℤ)+a+1 ∣ (n:ℤ)*a) ∨ ((n:ℤ)+a-1 ∣ (n:ℤ)*a)) := by
  have ⟨hd,hs⟩ := invariants c n a (by omega) han he
  have hc : 0 < c+2 := by
    have hpos : 0 < a * (n:ℤ) := mul_pos (by omega) (by omega)
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show c ≤ 0 by omega) hpos.le
    nlinarith
  constructor
  · by_cases h2 : c=2
    · subst c
      have h : (n:ℤ) = a+1 := by nlinarith [sq_nonneg ((n:ℤ)-a-1)]
      rw [h]
      have hd2 : (2:ℤ) ∣ (a+1)*a := by
        rcases Int.even_or_odd a with ⟨k,hk⟩ | ⟨k,hk⟩
        · exact ⟨(a+1)*k,by rw [hk]; ring⟩
        · exact ⟨(k+1)*a,by rw [hk]; ring⟩
      convert hd2 using 1 <;> ring
    · obtain ⟨k,hk⟩ := hd
      refine ⟨k,?_⟩
      apply mul_left_cancel₀ (sub_ne_zero.mpr h2)
      linear_combination -he + ((n:ℤ)-a+1)*hk
  · rcases hs with ⟨k,hk⟩ | ⟨k,hk⟩
    · left
      refine ⟨k,?_⟩
      apply mul_left_cancel₀ hc.ne'
      linear_combination -he + ((n:ℤ)+a+1)*hk
    · right
      refine ⟨k,?_⟩
      apply mul_left_cancel₀ hc.ne'
      linear_combination -he + ((n:ℤ)+a-1)*hk

end VietaSieve

namespace VietaSieve

private theorem table8 : ∀ a n c : ZMod 8,
    n=2 ∨ n=6 → a^2+n^2-1=c*a*n → c=2 ∨ c=6 := by decide

theorem coefficient_mod_four {a n : ℕ} {c : ℤ}
    (hn : n%4=2) (he : (a:ℤ)^2+(n:ℤ)^2-1=c*a*n) : c%4=2 := by
  have h8 : (n:ZMod 8)=2 ∨ (n:ZMod 8)=6 := by
    have hv : n%8=2 ∨ n%8=6 := by omega
    rcases hv with h|h
    · left
      exact (ZMod.natCast_eq_natCast_iff n 2 8).mpr h
    · right
      exact (ZMod.natCast_eq_natCast_iff n 6 8).mpr h
  have hh := congrArg (Int.castRingHom (ZMod 8)) he
  simp only [map_add,map_sub,map_pow,map_mul,map_one,Int.coe_castRingHom,
    Int.cast_natCast] at hh
  rcases table8 a n c h8 hh with h|h
  · change (c:ZMod 8)=((2:ℤ):ZMod 8) at h
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
    change c%8=(2:ℤ)%8 at this
    omega
  · change (c:ZMod 8)=((6:ℤ):ZMod 8) at h
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mp h
    change c%8=(6:ℤ)%8 at this
    omega

end VietaSieve

namespace VietaSieve
open OMA.S_arxiv_2603_17434

private theorem lower_factor (a n : ℤ) (h1 : 1<a) (h2 : a<n-1)
    (hroot : n ∣ a^2-1) : ¬ a ∣ n-1 := by
  rintro ⟨q,hq⟩
  obtain ⟨k,hk⟩ := hroot
  have hq2 : 1<q := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (show 0≤a by omega)
    nlinarith
  have he : a+q=n*(a-q*k) := by linear_combination -a*hq - q*hk
  have hlt : a+q<n := by nlinarith [mul_pos (show 0<a-1 by omega) (show 0<q-1 by omega)]
  have hpos : 0<a-q*k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤n by omega) h
    omega
  have := mul_le_mul_of_nonneg_left (show 1≤a-q*k by omega) (show 0≤n by omega)
  nlinarith

private theorem upper_factor (a n : ℤ) (h1 : 1<a) (h2 : a<n-1)
    (hroot : n ∣ a^2-1) (hfac : a ∣ n+1) : a^2=n+1 := by
  obtain ⟨q,hq⟩ := hfac
  obtain ⟨k,hk⟩ := hroot
  have hq2 : 1<q := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (show 0≤a by omega)
    nlinarith
  have hqn : q<n := by
    nlinarith [mul_nonneg (show 0≤a-2 by omega) (show 0≤q by omega)]
  have he : q-a=n*(a-q*k) := by linear_combination -a*hq - q*hk
  have hz : a-q*k=0 := by
    rcases lt_trichotomy (a-q*k) 0 with h|h|h
    · have := mul_le_mul_of_nonneg_left (show a-q*k≤ -1 by omega) (show 0≤n by omega)
      nlinarith
    · exact h
    · have := mul_le_mul_of_nonneg_left (show 1≤a-q*k by omega) (show 0≤n by omega)
      nlinarith
  rw [hz,mul_zero] at he
  have : q=a := by omega
  rw [this] at hq
  nlinarith

/-- An interior solution uses both neighboring factors, except for n+1=a². -/
theorem neighbor_factors {a n : ℕ} (ha : a∈setA n) (h1 : 1<a) (h2 : a<n-1) :
    (¬ a ∣ n-1) ∧ (a ∣ n+1 → a^2=n+1) := by
  simp only [setA, Finset.mem_filter, Finset.mem_Ico] at ha
  have hz := Int.natCast_dvd_natCast.mpr ha.2.1
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 a (by omega))] at hz
  constructor
  · intro h
    have hh := Int.natCast_dvd_natCast.mpr h
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hh
    exact lower_factor _ _ (by exact_mod_cast h1) (by omega) hz hh
  · intro h
    have hh := Int.natCast_dvd_natCast.mpr h
    push_cast at hh
    exact_mod_cast upper_factor _ _ (by exact_mod_cast h1) (by omega) hz hh

private theorem divides_product {a n : ℕ} (ha : a∈setA n) :
    a ∣ (n-1)*(n+1) := by
  simp only [setA, Finset.mem_filter, Finset.mem_Ico] at ha
  have hn : 1 ≤ n := by omega
  have he : (n-1)*(n+1) = n^2-1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp
    ring_nf
    omega
  rw [he]
  exact ha.2.2

/-- If n+1 is prime there are only the two boundary roots. -/
theorem prime_above {a n : ℕ} (ha : a∈setA n) (hp : (n+1).Prime) :
    a=1 ∨ a=n-1 := by
  by_contra! h
  have hb := ha
  simp only [setA, Finset.mem_filter, Finset.mem_Ico] at hb
  have h1 : 1<a := by omega
  have h2 : a<n-1 := by omega
  have hcop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) (by omega : a<n+1))
  exact (neighbor_factors ha h1 h2).1
    (hcop.symm.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using divides_product ha))

/-- If n-1 is prime, the only possible interior root is the square root of n+1. -/
theorem prime_below {a n : ℕ} (ha : a∈setA n) (hp : (n-1).Prime) :
    a=1 ∨ a=n-1 ∨ a^2=n+1 := by
  by_cases h1 : a=1
  · exact Or.inl h1
  by_cases h2 : a=n-1
  · exact Or.inr (Or.inl h2)
  have hb := ha
  simp only [setA, Finset.mem_filter, Finset.mem_Ico] at hb
  have hlt : a<n-1 := by omega
  have hcop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hlt)
  exact Or.inr (Or.inr ((neighbor_factors ha (by omega) hlt).2
    (hcop.symm.dvd_of_dvd_mul_left (divides_product ha))))

theorem boundary_members (n : ℕ) (hn : 1<n) : 1∈setA n ∧ n-1∈setA n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
  constructor
  · simp [setA,hn]
  · have hm : 2+m-1=m+1 := by omega
    rw [hm]
    simp only [setA,Finset.mem_filter,Finset.mem_Ico]
    refine ⟨⟨by omega,by omega⟩,⟨m,?_⟩,⟨m+3,?_⟩⟩ <;> ring_nf <;> omega

theorem square_member {n a : ℕ} (ha : 1≤a) (han : a<n) (he : a^2=n+1) :
    a∈setA n := by
  simp only [setA,Finset.mem_filter,Finset.mem_Ico]
  have hfac : n^2-1=(n-1)*(n+1) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
    simp
    ring_nf
    omega
  refine ⟨⟨ha,han⟩,by simp [he],?_⟩
  rw [hfac,←he]
  exact ⟨(n-1)*a,by ring⟩

theorem exceptional_pair : 8∈setA 21 := by decide

end VietaSieve

namespace VietaSieve

private theorem factor_quotient_bounds {a n s q : ℤ} (hs : 0<s) (hsa : s<a)
    (hsn : s*a<n) (hq : s*(n-1)=a*q ∨ s*(n+1)=a*q) : 0<q ∧ q<n := by
  have ha : 0<a := by omega
  have hn : s<n := by nlinarith [mul_nonneg (show 0≤a-1 by omega) hs.le]
  have hn2 : 1<n := by omega
  constructor
  · by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le h
    rcases hq with h|h <;> nlinarith [mul_pos hs (show 0<n-1 by omega)]
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_left h ha.le
    have hh' := mul_nonneg (show 0≤a-s-1 by omega) (show 0≤n by omega)
    rcases hq with h|h <;> nlinarith

/-- A small multiplier of n+1 gives exactly the square-neighbor root. -/
theorem scaled_above {a n s : ℤ} (hs : 0<s) (hsa : s<a) (hsn : s*a<n)
    (hr : n∣a^2-1) (hf : a∣s*(n+1)) : a^2=n+1 := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨k,hk⟩ := hr
  obtain ⟨hq0,hqn⟩ := factor_quotient_bounds hs hsa hsn (Or.inr hq)
  have hh : n∣q-s*a := ⟨s*a-q*k,by linear_combination -a*hq - q*hk⟩
  have hzero := Int.eq_zero_of_abs_lt_dvd hh (by
    rw [abs_lt]; constructor <;> nlinarith [mul_pos hs (show 0<a by omega)])
  have hqs : q=s*a := by omega
  rw [hqs] at hq
  apply mul_left_cancel₀ hs.ne'
  linear_combination -hq

/-- Small multipliers of n-1 leave only divisors of the fixed integer s(s²-1). -/
theorem scaled_below {a n s : ℤ} (hs : 0<s) (hsa : s<a) (hsn : s*a<n)
    (hr : n∣a^2-1) (hf : a∣s*(n-1)) :
    (a-s)*(n-s*a-s^2)=s*(s^2-1) := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨k,hk⟩ := hr
  obtain ⟨hq0,hqn⟩ := factor_quotient_bounds hs hsa hsn (Or.inl hq)
  have he : q+s*a=n*(s*a-q*k) := by linear_combination -a*hq - q*hk
  have hprod : 0<s*a := mul_pos hs (by omega)
  have hn : 0<n := by omega
  have hc : s*a-q*k=1 := by
    by_contra! h
    rcases lt_or_gt_of_ne h with h|h
    · have := mul_nonpos_of_nonneg_of_nonpos hn.le (show s*a-q*k≤0 by omega)
      omega
    · have := mul_le_mul_of_nonneg_left (show 2 ≤ s * a - q * k by omega) hn.le
      nlinarith
  rw [hc,mul_one] at he
  linear_combination -a*he - hq

end VietaSieve

namespace VietaSieve
open OMA.S_arxiv_2603_17434

/-- The same coprimality argument used in @amp2600's accepted R1.H1. -/
theorem has_coefficient {a n : ℕ} (ha : a∈setA n) :
    ∃ c : ℤ, (a:ℤ)^2+(n:ℤ)^2-1=c*a*n := by
  simp only [setA,Finset.mem_filter,Finset.mem_Ico] at ha
  obtain ⟨⟨h1,h2⟩,hd1,hd2⟩ := ha
  have hx := Int.natCast_dvd_natCast.mpr hd1
  have hy := Int.natCast_dvd_natCast.mpr hd2
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 a h1)] at hx
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 n (by omega))] at hy
  have hcop : IsCoprime (a:ℤ) (n:ℤ) := by
    obtain ⟨t,ht⟩ := hx
    exact ⟨a,-t,by linear_combination ht⟩
  have hmul : (a:ℤ)*n ∣ (a:ℤ)^2+(n:ℤ)^2-1 := by
    apply hcop.mul_dvd
    · convert dvd_add (dvd_mul_right (a:ℤ) a) hy using 1 <;> ring
    · convert dvd_add hx (dvd_mul_right (n:ℤ) n) using 1 <;> ring
  obtain ⟨c,hc⟩ := hmul
  exact ⟨c,by linear_combination hc⟩

/-- All discarded interval and residue classes are excluded uniformly. -/
theorem interval_bounds {a n : ℕ} {c : ℤ} (h1 : 1<a) (h2 : a<n-1)
    (he : (a:ℤ)^2+(n:ℤ)^2-1=c*a*n) :
    2*a<n ∧ (n%4=2 → 5*a<n ∧ a%4=1 ∧ c%4=2) := by
  have ha : (0:ℤ)<a := by omega
  have hn : (0:ℤ)<n := by omega
  have hab : (a:ℤ)+2≤n := by omega
  have hgap : 0<((n:ℤ)-a)^2-1 := by nlinarith [sq_nonneg ((n:ℤ)-a-2)]
  have hc : 2<c := by
    by_contra! hh
    have hh' := mul_nonpos_of_nonpos_of_nonneg (show c-2≤0 by omega) (mul_pos ha hn).le
    nlinarith
  have hj : (n:ℤ)*(c*a-n)=(a:ℤ)^2-1 := by linear_combination -he
  have hi : c*a-n<a := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh hn.le
    nlinarith [mul_pos ha (show (0:ℤ)<n-a by omega)]
  constructor
  · have := mul_le_mul_of_nonneg_right (show 3≤c by omega) ha.le
    omega
  · intro hmod
    have hc4 := coefficient_mod_four hmod he
    have h4 : (4:ℤ) ∣ c-2 := by omega
    have hcong := dvd_trans h4 (invariants c n a (by omega) (by omega) he).1
    have := mul_le_mul_of_nonneg_right (show 6≤c by omega) ha.le
    exact ⟨by omega,by omega,hc4⟩

theorem candidate_of_mem {n a : ℕ} (ha : a∈setA n) (h1 : 1<a) (h2 : a<n-1) :
    (1<a ∧ 2*a<n ∧ ¬a∣n-1 ∧ (a^2=n+1 ∨ ¬a∣n+1) ∧
  ((n:ℤ)-a+1 ∣ (n:ℤ)*a) ∧
  (((n:ℤ)+a+1 ∣ (n:ℤ)*a) ∨ ((n:ℤ)+a-1 ∣ (n:ℤ)*a)) ∧
  ∃ c : ℤ, (a:ℤ)^2+(n:ℤ)^2-1=c*a*n) ∧ (n%4=2 → 5*a<n ∧ a%4=1) := by
  obtain ⟨c,he⟩ := has_coefficient ha
  have ⟨hl,hm⟩ := interval_bounds h1 h2 he
  have ⟨hf,hs⟩ := neighbor_factors ha h1 h2
  have ⟨d1,d2⟩ := divisors n a c (by omega) (by omega) he
  refine ⟨⟨h1,hl,hf,?_,d1,d2,c,he⟩,fun h => ⟨(hm h).1,(hm h).2.1⟩⟩
  by_cases hx : a∣n+1
  · exact Or.inl (hs hx)
  · exact Or.inr hx

end VietaSieve

namespace VietaSieve
open OMA.S_arxiv_2603_17434

/-- The two classifications when a neighbor is twice a prime. In the
second family the sole possible interior pair is (n,a)=(21,8). -/
theorem twice_prime_neighbors {a n : ℕ} (ha : a∈setA n) (h1 : 1<a) (h2 : a<n-1) :
    (∀ p : ℕ, p.Prime → n-1=2*p → a^2=n+1) ∧
    (∀ p : ℕ, p.Prime → n+1=2*p → n=21 ∧ a=8) := by
  obtain ⟨c,hc⟩ := has_coefficient ha
  have hmid := (interval_bounds h1 h2 hc).1
  have hmem := ha
  simp only [setA,Finset.mem_filter,Finset.mem_Ico] at hmem
  have h3 : 2<a := by
    by_contra! h
    have he : a=2 := by omega
    have hh := hmem.2.1
    rw [he] at hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2^2-1) (by omega : 2^2-1<n)) hh
  have hroot := Int.natCast_dvd_natCast.mpr hmem.2.1
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 a (by omega))] at hroot
  have hprod := divides_product ha
  constructor
  · intro p hp he
    have hne : a≠p := by
      intro hh
      exact (neighbor_factors ha h1 h2).1 ⟨2,by omega⟩
    have hlt : a<p := by omega
    have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hlt)
    rw [he] at hprod
    have hdiv : a∣2*(n+1) := hcop.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hdiv
    push_cast at hz
    exact_mod_cast scaled_above (s:=2) (by norm_num) (by omega) (by omega) hroot hz
  · intro p hp he
    have hlt : a<p := by omega
    have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hlt)
    rw [he] at hprod
    have hdiv : a∣2*(n-1) := hcop.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hdiv
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hz
    have hh := scaled_below (s:=2) (by norm_num) (by omega) (by omega) hroot hz
    norm_num at hh
    have hd : (a:ℤ)-2∣6 := ⟨(n:ℤ)-2*a-4,hh.symm⟩
    have hb := Int.le_of_dvd (by decide : (0:ℤ)<6) hd
    have ha8 : a≤8 := by omega
    interval_cases a <;> norm_num at hh <;> try omega
    have hp8 : p=8 := by omega
    rw [hp8] at hp
    norm_num at hp

end VietaSieve

namespace VietaSieve
open OMA.S_arxiv_2603_17434

private theorem cofactor_table : ∀ a n s : ZMod 16,
    a.val%4=1 → n.val%4=2 → s.val%2=1 →
    (a-s)*(n-s*a-s^2)=s*(s^2-1) → s.val%8=1 := by decide

/-- Any odd index in the scaled lower-divisor identity for this residue
class is one modulo eight. -/
theorem cofactor_mod_eight (a n s : ℕ) (ha : a%4=1) (hn : n%4=2) (hs : s%2=1)
    (he : ((a:ℤ)-s)*((n:ℤ)-s*a-(s:ℤ)^2)=s*((s:ℤ)^2-1)) : s%8=1 := by
  have hh := congrArg (Int.castRingHom (ZMod 16)) he
  simp only [map_add,map_sub,map_pow,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at hh
  have hres := cofactor_table (a:ZMod 16) (n:ZMod 16) (s:ZMod 16)
  simp only [ZMod.val_natCast] at hres
  have h := hres (by omega) (by omega) (by omega) hh
  omega

/-- For n twice an odd number, the presence of an interior root rules out
a prime factor of either neighbor with complementary factor 1, 3 or 5. -/
theorem no_small_cofactor {a n : ℕ} (ha : a∈setA n) (h1 : 1<a) (h2 : a<n-1)
    (hn : n%4=2) (s p : ℕ) (hp : p.Prime) (hs : s=1 ∨ s=3 ∨ s=5) :
    n-1≠s*p ∧ n+1≠s*p := by
  obtain ⟨c,hc⟩ := has_coefficient ha
  have ⟨h5,ha4,_⟩ := (interval_bounds h1 h2 hc).2 hn
  have hb := ha
  simp only [setA,Finset.mem_filter,Finset.mem_Ico] at hb
  have hbig : 5<a := by
    by_contra! h
    have he : a=5 := by omega
    have hd := hb.2.1
    rw [he] at hd
    have := Nat.le_of_dvd (by decide : 0<5^2-1) hd
    omega
  have hsn : s*a<n := lt_of_le_of_lt (Nat.mul_le_mul_right a (show s≤5 by omega)) h5
  have hroot := Int.natCast_dvd_natCast.mpr hb.2.1
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 a (by omega))] at hroot
  have hs' : (0:ℤ)<s := by omega
  have hsa' : (s:ℤ)<a := by omega
  have hsn' : (s:ℤ)*a<n := by exact_mod_cast hsn
  have hprod := divides_product ha
  constructor
  · intro he
    have hne : a≠p := by
      rintro rfl
      exact (neighbor_factors ha h1 h2).1 ⟨s,by rwa [Nat.mul_comm]⟩
    have hlt : a<p := by
      by_contra! hh
      have hstep := Nat.mul_le_mul_left s (show p+1≤a by omega)
      rw [Nat.mul_add,Nat.mul_one] at hstep
      omega
    have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hlt)
    rw [he] at hprod
    have hdiv : a∣s*(n+1) := hcop.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hdiv
    push_cast at hz
    have heq := scaled_above hs' hsa' hsn' hroot hz
    have hnat : a^2=n+1 := by exact_mod_cast heq
    have hmod := congrArg (fun v : ℕ => v%4) hnat
    simp [Nat.pow_mod a 2 4,ha4,Nat.add_mod,hn] at hmod
  · intro he
    have hlt : a<p := by
      by_contra! hh
      have := Nat.mul_le_mul_left s hh
      omega
    have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<a) hlt)
    rw [he] at hprod
    have hdiv : a∣s*(n-1) := hcop.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hdiv
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hz
    have h8 := cofactor_mod_eight a n s ha4 hn (by omega) (scaled_below hs' hsa' hsn' hroot hz)
    have he1 : s=1 := by omega
    rw [he1,one_mul] at hdiv
    exact (neighbor_factors ha h1 h2).1 hdiv

end VietaSieve

namespace VietaSieve

theorem quartic_from_gap {s a n : ℤ} (hs : 0 < s) (ha : 3 ≤ a)
    (_hn : 0 < n) (hroot : n ≤ a^2-1) (hsize : a ≤ s^3)
    (hgap : n*(a-s) ≤ s*(a^2-1)) : n ≤ s^4+s^2+1 := by
  by_cases hle : a ≤ s
  · have hproduct : 0 ≤ (s-a)*(s+a) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hroot, hproduct, sq_nonneg (s^2)]
  · have hleft : a-s^3 ≤ 0 := by omega
    have hright : 0 ≤ s*a-s^2-1 := by
      have hproduct : 0 ≤ s*(a-s-1) := mul_nonneg hs.le (by omega)
      nlinarith only [hs, hproduct]
    have hfactor := mul_nonpos_of_nonpos_of_nonneg hleft hright
    by_contra! hlarge
    have hpos : 0 < (n-(s^4+s^2+1))*(a-s) := mul_pos (by omega) (by omega)
    nlinarith only [hgap, hfactor, hpos]

end VietaSieve
namespace VietaSieve
open OMA.S_arxiv_2603_17434

private theorem cofactor_bound {s a n q e : ℤ} (hs : 0<s) (ha : 3 ≤ a) (hn : 2*a<n)
    (he : e=1 ∨ e= -1) (hq : s*(n+e)=a*q) (hr : n∣a^2-1) :
    (a ≤ s^3 ∧ n ≤ s^4+s^2+1) ∨ (e=1 ∧ a^2=n+1) := by
  have hroot := hr
  obtain ⟨k,hk⟩ := hr
  have hq0 : 0<q := by
    by_contra! h
    have hbad := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) h
    have hpos := mul_pos hs (show 0<n+e by rcases he with h|h <;> omega)
    linarith
  have hqsmall : 2*q<s*n := by
    by_contra! h
    have hbad := mul_le_mul_of_nonneg_left h (show 0 ≤ a by omega)
    have hgood := mul_pos hs (show 0<a*n-2*(n+e) by
      rcases he with h|h <;> nlinarith [mul_nonneg (show 0 ≤ a-3 by omega) (show 0 ≤ n by omega)])
    nlinarith
  have hasmall := mul_lt_mul_of_pos_left hn hs
  have hn0 : 0<n := by omega
  have hdiv : n∣q-e*s*a := ⟨s*a-q*k,by linear_combination -a*hq - q*hk⟩
  obtain ⟨j,hj⟩ := hdiv
  have jlo : -s<j := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hn0.le
    rcases he with h|h <;> subst e <;> nlinarith
  have jhi : j<s := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hn0.le
    rcases he with h|h <;> subst e <;> nlinarith
  have hid : (s-j*a)*n=e*s*(a^2-1) := by
    rcases he with h|h <;> subst e <;> linear_combination hq + a*hj
  by_cases hz : j=0
  · subst j
    right
    rcases he with e1|e1 <;> subst e
    · refine ⟨rfl,?_⟩
      apply mul_left_cancel₀ hs.ne'
      linear_combination -hid
    · have hpos := mul_pos hs (show 0<a^2-1 by nlinarith)
      have := mul_pos hs hn0
      nlinarith
  · left
    have hident : s-j*a ∣ s*(s^2-j^2) := by
      refine ⟨e*j^2*n+s*(j*a+s),?_⟩
      rcases he with h|h <;> subst e
      · linear_combination -j^2*hid
      · linear_combination j^2*hid
    have hpos : 0<s*(s^2-j^2) := mul_pos hs (by nlinarith [mul_pos (show 0<s-j by omega) (show 0<s+j by omega)])
    have hd : |s-j*a| ∣ s*(s^2-j^2) := by
      rcases le_or_gt 0 (s-j*a) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h,neg_dvd]
    have hb := Int.le_of_dvd hpos hd
    have hsq : 1 ≤ j^2 := by rcases lt_or_gt_of_ne hz with h|h <;> nlinarith [sq_nonneg (j-1),sq_nonneg (j+1)]
    have hm := mul_nonneg hs.le (show 0 ≤ j^2-1 by omega)
    have hlo := neg_abs_le (s-j*a)
    have hul := le_abs_self (s-j*a)
    have hdist : a-s ≤ |s-j*a| := by
      rcases lt_or_gt_of_ne hz with h|h
      · nlinarith [mul_nonneg (show 0 ≤ -j-1 by omega) (show 0 ≤ a by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ a by omega)]
    have hab : a ≤ s^3 := by nlinarith
    have hag : 0<a^2-1 := by nlinarith
    have habs := congrArg abs hid
    simp only [abs_mul,abs_of_pos hs,abs_of_pos hn0,abs_of_pos hag] at habs
    have heabs : |e|=1 := by rcases he with h|h <;> subst e <;> norm_num
    rw [heabs,one_mul] at habs
    have hlast : n*(a-s) ≤ s*(a^2-1) := by
      have := mul_le_mul_of_nonneg_right hdist hn0.le
      nlinarith
    exact ⟨hab,quartic_from_gap hs ha hn0 (Int.le_of_dvd hag hroot) hab hlast⟩

private theorem prime_factor_cannot_divide {a n s p : ℕ} (h1 : 1<a) (h2 : a<n-1)
    (hs : 0<s) (hcut : s^6 ≤ n ∨ s^4+s^2+1<n) (hp : p.Prime) (hf : n-1=s*p ∨ n+1=s*p)
    (hr : (n:ℤ)∣(a:ℤ)^2-1) : ¬ p∣a := by
  rintro ⟨t,ht⟩
  have hpos := hp.pos
  have hlt : t<s := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    rw [Nat.mul_comm p t] at ht
    omega
  have hsp : ((s:ℤ)*p)^2-1 = (n:ℤ)*(n+2) ∨
      ((s:ℤ)*p)^2-1 = (n:ℤ)*(n-2) := by
    rcases hf with h|h
    · right
      have h' : (n:ℤ)-1=(s:ℤ)*p := by omega
      rw [←h']; ring
    · left
      have h' : (n:ℤ)+1=(s:ℤ)*p := by omega
      rw [←h']; ring
  obtain ⟨k,hk⟩ := hr
  have htz : (a:ℤ)=(p:ℤ)*t := by exact_mod_cast ht
  have hd : (n:ℤ)∣(s:ℤ)^2-(t:ℤ)^2 := by
    rcases hsp with hh|hh
    · refine ⟨(t:ℤ)^2*(n+2)-(s:ℤ)^2*k,?_⟩
      rw [htz] at hk
      linear_combination (t:ℤ)^2*hh - (s:ℤ)^2*hk
    · refine ⟨(t:ℤ)^2*(n-2)-(s:ℤ)^2*k,?_⟩
      rw [htz] at hk
      linear_combination (t:ℤ)^2*hh - (s:ℤ)^2*hk
  have hs2 : s^2 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  have htpos : 0<t := by
    by_contra! h
    have hh : t=0 := by omega
    rw [hh,Nat.mul_zero] at ht
    omega
  have hltz : (t:ℤ)<s := by exact_mod_cast hlt
  have hposz : 0<(s:ℤ)^2-(t:ℤ)^2 := by
    nlinarith [mul_pos (show (0:ℤ)<s-t by omega) (show (0:ℤ)<s+t by omega)]
  have hbig := Int.le_of_dvd hposz hd
  have hh : (s:ℤ)^2 ≤ n := by
    exact_mod_cast (show s^2 ≤ n by rcases hcut with h|h <;> omega)
  nlinarith [show (0:ℤ)<t by omega]

/-- At n>s⁴+s²+1 or n≥s⁶, a complementary factor s gives an exact classification.
If n-1=sp for p prime, the only possible interior root squares to n+1.
If n+1=sp there is no interior root. -/
theorem large_prime_neighbors {a n s p : ℕ} (ha : a∈setA n) (h1 : 1<a) (h2 : a<n-1)
    (hs : 0<s) (hcut : s^6 ≤ n ∨ s^4+s^2+1<n) (hp : p.Prime) :
    (n-1=s*p → a^2=n+1) ∧ n+1≠s*p := by
  have hm := ha
  simp only [setA,Finset.mem_filter,Finset.mem_Ico] at hm
  have ha3 : 3 ≤ a := by
    by_contra! h
    have he : a=2 := by omega
    have hh := hm.2.1
    rw [he] at hh
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2^2-1) (by omega : 2^2-1<n)) hh
  have hroot := Int.natCast_dvd_natCast.mpr hm.2.1
  push_cast [Nat.cast_sub (Nat.one_le_pow 2 a (by omega))] at hroot
  obtain ⟨c,hc⟩ := has_coefficient ha
  have hi := (interval_bounds h1 h2 hc).1
  have hsz : (0:ℤ)<s := by exact_mod_cast hs
  have haz : (3:ℤ) ≤ a := by omega
  have hnz : (2:ℤ)*a<n := by omega
  have hprod := divides_product ha
  have hnar := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1<3^2) (Nat.pow_le_pow_left ha3 2))) hm.2.1
  have hlarge : ¬ ((a:ℤ) ≤ (s:ℤ)^3 ∧ (n:ℤ) ≤ (s:ℤ)^4+(s:ℤ)^2+1) := by
    rintro ⟨hl,hquartic⟩
    have hl' : a ≤ s^3 := by exact_mod_cast hl
    have hsq := Nat.pow_le_pow_left hl' 2
    rw [←pow_mul] at hsq
    norm_num at hsq
    have hqn : n ≤ s^4+s^2+1 := by exact_mod_cast hquartic
    omega
  constructor
  · intro h
    have hc' := hp.coprime_iff_not_dvd.mpr (prime_factor_cannot_divide h1 h2 hs hcut hp (Or.inl h) hroot)
    rw [h] at hprod
    have hd : a∣s*(n+1) := hc'.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hd
    push_cast at hz
    obtain ⟨q,hq⟩ := hz
    have hh := cofactor_bound (q:=q) (e:=1) hsz haz hnz (Or.inl rfl) hq hroot
    exact_mod_cast (hh.resolve_left hlarge).2
  · intro h
    have hc' := hp.coprime_iff_not_dvd.mpr (prime_factor_cannot_divide h1 h2 hs hcut hp (Or.inr h) hroot)
    rw [h] at hprod
    have hd : a∣s*(n-1) := hc'.symm.dvd_of_dvd_mul_left (by convert hprod using 1 <;> ring)
    have hz := Int.natCast_dvd_natCast.mpr hd
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hz
    obtain ⟨q,hq⟩ := hz
    have hh := cofactor_bound (q:=q) (e:= -1) hsz haz hnz (Or.inr rfl) (by simpa only [←sub_eq_add_neg] using hq) hroot
    have he := (hh.resolve_left hlarge).1
    omega

end VietaSieve

namespace OMA.R_arxiv_2603_17434_R5
open VietaSieve OMA.S_arxiv_2603_17434

/-- For moduli twice an odd number, candidates have residue one modulo four
and lie below one fifth of the modulus. -/
def H1 : Prop :=
  ∀ n : ℕ, 1<n → n%4=2 →
    (∀ s p : ℕ, 0<s → (s^6≤n ∨ s^4+s^2+1<n) → p.Prime → n-1≠s*p ∧ n+1≠s*p) →
    (∀ s p : ℕ, p.Prime → (s=1 ∨ s=3 ∨ s=5) → n-1≠s*p ∧ n+1≠s*p) →
    ∀ a b : ℕ, (1<a ∧ 2*a<n ∧ ¬a∣n-1 ∧ (a^2=n+1 ∨ ¬a∣n+1) ∧
  ((n:ℤ)-a+1 ∣ (n:ℤ)*a) ∧
  (((n:ℤ)+a+1 ∣ (n:ℤ)*a) ∨ ((n:ℤ)+a-1 ∣ (n:ℤ)*a)) ∧
  ∃ c : ℤ, (a:ℤ)^2+(n:ℤ)^2-1=c*a*n) → (1<b ∧ 2*b<n ∧ ¬b∣n-1 ∧ (b^2=n+1 ∨ ¬b∣n+1) ∧
  ((n:ℤ)-b+1 ∣ (n:ℤ)*b) ∧
  (((n:ℤ)+b+1 ∣ (n:ℤ)*b) ∨ ((n:ℤ)+b-1 ∣ (n:ℤ)*b)) ∧
  ∃ c : ℤ, (b:ℤ)^2+(n:ℤ)^2-1=c*b*n) →
      5*a<n → a%4=1 → 5*b<n → b%4=1 → a=b

/-- Uniqueness of the filtered interior root in the remaining residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 1<n → n%4≠2 → ¬(n-1).Prime → ¬(n+1).Prime →
    (∀ s p : ℕ, 0<s → (s^6≤n ∨ s^4+s^2+1<n) → p.Prime → n-1≠s*p ∧ n+1≠s*p) →
    (∀ p : ℕ, p.Prime → n-1≠2*p ∧ n+1≠2*p) →
    ∀ a b : ℕ, (1<a ∧ 2*a<n ∧ ¬a∣n-1 ∧ (a^2=n+1 ∨ ¬a∣n+1) ∧
  ((n:ℤ)-a+1 ∣ (n:ℤ)*a) ∧
  (((n:ℤ)+a+1 ∣ (n:ℤ)*a) ∨ ((n:ℤ)+a-1 ∣ (n:ℤ)*a)) ∧
  ∃ c : ℤ, (a:ℤ)^2+(n:ℤ)^2-1=c*a*n) → (1<b ∧ 2*b<n ∧ ¬b∣n-1 ∧ (b^2=n+1 ∨ ¬b∣n+1) ∧
  ((n:ℤ)-b+1 ∣ (n:ℤ)*b) ∧
  (((n:ℤ)+b+1 ∣ (n:ℤ)*b) ∨ ((n:ℤ)+b-1 ∣ (n:ℤ)*b)) ∧
  ∃ c : ℤ, (b:ℤ)^2+(n:ℤ)^2-1=c*b*n) → a=b

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro h1 h2 n hn
  classical
  let T := (setA n).filter (fun a => 1<a ∧ a<n-1)
  have hsmall : T.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha1,ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb1,hb2⟩ := Finset.mem_filter.mp hb
    by_cases hp : (n-1).Prime
    · rcases prime_below ha hp with e|e|e <;> try omega
      rcases prime_below hb hp with f|f|f <;> try omega
      nlinarith
    by_cases hq : (n+1).Prime
    · rcases prime_above ha hq with e|e <;> omega
    by_cases hlarge : ∀ s p : ℕ, 0<s → (s^6≤n ∨ s^4+s^2+1<n) → p.Prime → n-1≠s*p ∧ n+1≠s*p
    case neg =>
      push Not at hlarge
      obtain ⟨s,p,hs,hcut,hp',hh⟩ := hlarge
      have aa := large_prime_neighbors ha ha1 ha2 hs hcut hp'
      have bb := large_prime_neighbors hb hb1 hb2 hs hcut hp'
      have he : n-1=s*p := by tauto
      have := aa.1 he
      have := bb.1 he
      nlinarith
    by_cases ht : ∀ p : ℕ, p.Prime → n-1≠2*p ∧ n+1≠2*p
    case neg =>
      push Not at ht
      obtain ⟨p,hp',ht⟩ := ht
      have ss := twice_prime_neighbors ha ha1 ha2
      have tt := twice_prime_neighbors hb hb1 hb2
      by_cases hlow : n-1=2*p
      · have := ss.1 p hp' hlow
        have := tt.1 p hp' hlow
        nlinarith
      · have hhigh : n+1=2*p := by tauto
        have := ss.2 p hp' hhigh
        have := tt.2 p hp' hhigh
        omega
    have ⟨ca,sa⟩ := candidate_of_mem ha ha1 ha2
    have ⟨cb,sb⟩ := candidate_of_mem hb hb1 hb2
    by_cases hm : n%4=2
    · exact h1 n hn hm hlarge (no_small_cofactor ha ha1 ha2 hm) a b ca cb (sa hm).1 (sa hm).2 (sb hm).1 (sb hm).2
    · exact h2 n hn hm hp hq hlarge ht a b ca cb
  have hsub : setA n ⊆ insert 1 (insert (n-1) T) := by
    intro a ha
    have hb := ha
    simp only [setA,Finset.mem_filter,Finset.mem_Ico] at hb
    simp only [Finset.mem_insert,T,Finset.mem_filter]
    by_cases h : a=1
    · exact Or.inl h
    by_cases k : a=n-1
    · exact Or.inr (Or.inl k)
    exact Or.inr (Or.inr ⟨ha,by omega,by omega⟩)
  have hcard := Finset.card_le_card hsub
  have hi := Finset.card_insert_le 1 (insert (n-1) T)
  have hj := Finset.card_insert_le (n-1) T
  omega

end OMA.R_arxiv_2603_17434_R5
