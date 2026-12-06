import OMAReductions.R_oeis_a217157_R1_H2_R1_H2_R1

/-!
Every positive multiple of 25 has a positive power of exponent at most 13
whose decimal expansion contains equal neighboring digits. The binary tree
below covers m=1+t in n=25m. At each split, the parity of t refines the
class m=a+vt to one of two classes modulo 2v. At each leaf, 25^k*v is a
multiple of the decimal modulus needed to read the indicated digits.

@Draconna's merged PR #128141 proves the bound 15 for all positive
multiples of 25. The independently computed covering here sharpens that
bound to 13. The neighboring-digit transfer uses `oeis-a217157.R1.H3.R1`
and @aniket-yamle's factored-power certificate in the sibling refinement.
Source of the conjecture: https://oeis.org/A217157 .
-/

namespace A217157MultiplesOf25

open OMA.S_oeis_a217157 (HasRepeatedDigit)

private theorem low_digit (N M d i : ℕ) (h : N % 10 ^ d = M % 10 ^ d) (hi : i < d) :
    N / 10 ^ i % 10 = M / 10 ^ i % 10 := by
  have reduce : ∀ X : ℕ, X % 10 ^ d / 10 ^ i % 10 = X / 10 ^ i % 10 := by
    intro X
    have hd : 10 ^ d = 10 ^ i * 10 ^ (d-i) := by rw [← pow_add]; congr 1; omega
    rw [hd, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))
  rw [← reduce N, ← reduce M, h]

private theorem digit_eq (m i : ℕ) (hi : i < (Nat.digits 10 m).length) :
    (Nat.digits 10 m)[i] = m / 10 ^ i % 10 := by
  rw [← List.getD_eq_getElem _ 0 hi]
  exact Nat.getD_digits m i (by decide)

private def check (a v k i : ℕ) : Bool :=
  let z := (25*a)^k
  decide (1 ≤ k ∧ k ≤ 13 ∧ 10^(i+2) ∣ 25^k*v ∧ 10^(i+1) ≤ z ∧
    z/10^i%10 = z/10^(i+1)%10)

private def HasPower (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧ HasRepeatedDigit (n^k)

private theorem good_pair {a v k i : ℕ} (h : check a v k i = true) (t : ℕ) :
    HasPower (25*(a+v*t)) := by
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at h
  obtain ⟨h1,h13,hdiv,hlen,heq⟩ := of_decide_eq_true h
  have hm : a+v*t ≡ a [MOD v] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  have cong : (25*(a+v*t))^k ≡ (25*a)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact ((hm.pow k).mul_left' (25^k)).of_dvd hdiv
  have hlen' : i+1 < (Nat.digits 10 ((25*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hlen.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 25 (Nat.le_add_right _ _)) _)
  refine ⟨k,h1,h13,i,hlen',?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen',
    low_digit _ _ (i+2) i cong (by omega), low_digit _ _ (i+2) (i+1) cong (by omega)]
  exact heq

private inductive Cover where
  | pair (k i : ℕ)
  | split (left right : Cover)

private def passes : Cover → ℕ → ℕ → Bool
  | .pair k i, a, v => check a v k i
  | .split left right, a, v => passes left a (2*v) && passes right (a+v) (2*v)

private theorem covers (c : Cover) (a v : ℕ) (h : passes c a v = true) (t : ℕ) :
    HasPower (25*(a+v*t)) := by
  induction c generalizing a v t with
  | pair k i => exact good_pair h t
  | split left right hl hr =>
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    by_cases even : t % 2 = 0
    · have ht : t = 2*(t/2) := by omega
      have he : a+v*t = a+(2*v)*(t/2) := calc
        a+v*t = a+v*(2*(t/2)) := congrArg (fun z => a+v*z) ht
        _ = a+(2*v)*(t/2) := by ring
      rw [he]
      exact hl a (2*v) h0 (t/2)
    · have ht : t = 2*(t/2)+1 := by omega
      have he : a+v*t = (a+v)+(2*v)*(t/2) := calc
        a+v*t = a+v*(2*(t/2)+1) := congrArg (fun z => a+v*z) ht
        _ = (a+v)+(2*v)*(t/2) := by ring
      rw [he]
      exact hr (a+v) (2*v) h1 (t/2)

private def certificate : Cover :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split (.split (.split (.pair 6 6) (.pair 4 6)) (.pair 9 5)) (.split (.pair 5 5) (.pair 10 5)))
            (.split
              (.split (.split (.split (.pair 10 7) (.pair 10 7)) (.pair 13 6)) (.pair 7 5))
              (.split (.pair 6 5) (.pair 6 5))))
          (.split
            (.split
              (.split (.split (.pair 9 6) (.pair 5 6)) (.split (.pair 7 6) (.pair 11 6)))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split (.pair 7 10) (.pair 9 10))
                        (.split (.split (.pair 8 11) (.pair 8 11)) (.split (.pair 8 11) (.pair 7 11))))
                      (.split (.split (.pair 10 10) (.pair 10 10)) (.split (.pair 6 10) (.pair 6 10))))
                    (.split (.split (.pair 11 9) (.pair 7 9)) (.split (.pair 9 9) (.pair 13 9))))
                  (.split (.split (.pair 5 8) (.pair 9 8)) (.split (.pair 7 8) (.pair 11 8))))
                (.split (.split (.pair 5 7) (.pair 9 7)) (.split (.pair 7 7) (.pair 11 7)))))
            (.split (.split (.pair 9 5) (.pair 5 5)) (.split (.pair 7 5) (.pair 11 5)))))
        (.split
          (.split
            (.split (.split (.pair 11 5) (.pair 9 5)) (.split (.pair 5 5) (.pair 6 5)))
            (.split
              (.split
                (.pair 5 5)
                (.split
                  (.pair 9 6)
                  (.split
                    (.split (.split (.pair 6 9) (.pair 6 9)) (.split (.pair 7 9) (.split (.pair 7 10) (.pair 11 10))))
                    (.split (.pair 9 8) (.split (.pair 9 9) (.split (.pair 7 10) (.pair 13 10)))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.pair 7 8)
                      (.split (.split (.pair 8 10) (.pair 8 10)) (.split (.pair 6 10) (.pair 6 10))))
                    (.pair 11 7))
                  (.pair 5 6))
                (.pair 7 5))))
          (.split
            (.split (.split (.pair 4 5) (.pair 4 5)) (.split (.pair 4 5) (.pair 4 5)))
            (.split (.split (.pair 7 5) (.pair 5 5)) (.split (.pair 11 5) (.pair 13 5))))))
      (.split
        (.split
          (.split
            (.split (.split (.pair 13 5) (.pair 11 5)) (.split (.pair 5 5) (.pair 7 5)))
            (.split (.split (.pair 4 5) (.pair 4 5)) (.split (.pair 4 5) (.pair 4 5))))
          (.split
            (.split
              (.split
                (.pair 7 5)
                (.split
                  (.pair 5 6)
                  (.split
                    (.pair 11 7)
                    (.split
                      (.split (.split (.pair 6 10) (.pair 6 10)) (.split (.pair 8 10) (.pair 8 10)))
                      (.pair 7 8)))))
              (.split
                (.split
                  (.split
                    (.split (.split (.split (.pair 13 10) (.pair 7 10)) (.pair 9 9)) (.pair 9 8))
                    (.split (.split (.split (.pair 11 10) (.pair 7 10)) (.pair 7 9)) (.split (.pair 6 9) (.pair 6 9))))
                  (.pair 9 6))
                (.pair 5 5)))
            (.split (.split (.pair 6 5) (.pair 5 5)) (.split (.pair 9 5) (.pair 11 5)))))
        (.split
          (.split
            (.split (.split (.pair 11 5) (.pair 7 5)) (.split (.pair 5 5) (.pair 9 5)))
            (.split
              (.split
                (.split (.split (.pair 11 7) (.pair 7 7)) (.split (.pair 9 7) (.pair 5 7)))
                (.split
                  (.split (.split (.pair 11 8) (.pair 7 8)) (.split (.pair 9 8) (.pair 5 8)))
                  (.split
                    (.split (.split (.pair 13 9) (.pair 9 9)) (.split (.pair 7 9) (.pair 11 9)))
                    (.split
                      (.split (.split (.pair 6 10) (.pair 6 10)) (.split (.pair 10 10) (.pair 10 10)))
                      (.split
                        (.split (.split (.pair 7 11) (.pair 8 11)) (.split (.pair 8 11) (.pair 8 11)))
                        (.split (.pair 9 10) (.pair 7 10)))))))
              (.split (.split (.pair 11 6) (.pair 7 6)) (.split (.pair 5 6) (.pair 9 6)))))
          (.split
            (.split
              (.split (.pair 6 5) (.pair 6 5))
              (.split (.pair 7 5) (.split (.pair 13 6) (.split (.pair 10 7) (.pair 10 7)))))
            (.split (.split (.pair 10 5) (.pair 5 5)) (.split (.pair 9 5) (.split (.pair 4 6) (.pair 4 6))))))))
    (.split (.pair 2 0) (.pair 1 0)))

private theorem certified : passes certificate 1 1 = true := by decide +kernel

theorem multiple_of_25 (m : ℕ) (positive : 0 < m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧ HasRepeatedDigit ((25*m)^k) := by
  have h := covers certificate 1 1 certified (m-1)
  have e : 1 + 1*(m-1) = m := by omega
  simpa only [e, HasPower] using h

theorem of_table {rs : List ℕ} {n : ℕ} (h : n % 100000 ∈ rs)
    (checked : rs.all (fun r => decide (25 ∣ r)) = true) : 25 ∣ n := by
  obtain ⟨x,hx⟩ := of_decide_eq_true (List.all_eq_true.mp checked _ h)
  refine ⟨x + 4000*(n/100000), ?_⟩
  omega

end A217157MultiplesOf25

theorem OMA.solution : OMA.R_oeis_a217157_R1_H2_R1_H2_R1.H1 := by
  intro n hn residues
  obtain ⟨m,hm⟩ := A217157MultiplesOf25.of_table residues (by decide +kernel)
  rw [hm]
  obtain ⟨k,lo,hi,digits⟩ := A217157MultiplesOf25.multiple_of_25 m (by omega)
  exact ⟨k,lo,by omega,digits⟩
