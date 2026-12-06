import OMAReductions.R_oeis_a390380_R1_H2_R1
import Mathlib

/-! A uniform sieve inside each interval between squares for OEIS A390380.
The first- and third-shift prime alternatives follow Tao Ren, sections 1–3,
of Bounded Representations by Three Signed Squares and the Continued
Fractions of Real Quadratic Forms. The divisor windows are also established
in @parton69's earlier reduction (site receipt 13581). Here they yield an
effective upper count in every square gap, and two explicit families
parameterized by prime pairs. Credit: @bdharris26. -/

namespace SquareShell

open OMA.S_oeis_a390380

theorem rectangle {k r j u v : ℤ} (_hk : 0 ≤ k) (hr : 0 ≤ r) (hj : 0 ≤ j)
    (hjk : j ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v) (parity : u%2 = v%2)
    (cap : u+v ≤ 2*k) (prod : u*v = k^2+r-(k-j)^2) : 
    let N : ℤ := (k^2+r)
    ∃ x y z : ℤ, x^2 ≤ N ∧ y^2 ≤ N ∧ z^2 ≤ N ∧ x^2+y^2-z^2=N := by
  let y := (u+v)/2
  let z := (v-u)/2
  have yl : 0 ≤ y := by dsimp [y]; omega
  have yu : y ≤ k := by dsimp [y]; omega
  have zl : -k ≤ z := by dsimp [z]; omega
  have zu : z ≤ k := by dsimp [z]; omega
  have yu' : 2*y = u+v := by dsimp [y]; omega
  have zu' : 2*z = v-u := by dsimp [z]; omega
  refine ⟨k-j,y,z,?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg hj (show 0 ≤ 2*k-j by omega)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr yu) (show 0 ≤ k+y by omega)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr zu) (show 0 ≤ k+z by omega)]
  · have h1 : y-z=u := by omega
    have h2 : y+z=v := by omega
    nlinarith [congrArg₂ (· * ·) h1 h2]

/-- An odd divisor yields a point whenever its square residue occurs a short
distance behind the outermost square. The cofactor may be smaller than the divisor. -/
theorem short_shift {k r j d : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 2*k) (hj : 0 ≤ j)
    (hdj : j+2 ≤ d) (hdk : d ≤ k) (hjk : 2*j+2 ≤ k) (odd : (k^2+r-(k-j)^2)%2=1)
    (divides : d ∣ k^2+r-(k-j)^2) : 
    let N : ℤ := (k^2+r)
    ∃ x y z : ℤ, x^2 ≤ N ∧ y^2 ≤ N ∧ z^2 ≤ N ∧ x^2+y^2-z^2=N := by
  obtain ⟨v,prod⟩ := divides
  have pos : 0 < d := by omega
  have nonneg : 0 ≤ v := by
    by_contra! neg
    nlinarith [mul_neg_of_pos_of_neg pos neg, mul_nonneg hj (show 0 ≤ 2*k-j by omega)]
  have parity : d%2=v%2 := by
    rw [prod,Int.mul_emod] at odd
    rcases (show d%2=0 ∨ d%2=1 by omega) with h|h <;> simp [h] at odd ⊢ <;> omega
  have cap : d+v ≤ 2*k := by
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith [mul_nonneg (show 0 ≤ d-j-2 by omega) (show 0 ≤ 2*k-d-j-2 by omega)]
  exact rectangle (by omega) hr hj (by omega) pos.le nonneg parity cap prod.symm

theorem inner_factors {k r j u v : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 2*k) (hj : 0 ≤ j)
    (hjk : 2*j+2 ≤ k) (hu : j+2 ≤ u) (hv : j+2 ≤ v) (parity : u%2=v%2)
    (prod : u*v=k^2+r-(k-j)^2) : 
    let N : ℤ := (k^2+r)
    ∃ x y z : ℤ, x^2 ≤ N ∧ y^2 ≤ N ∧ z^2 ≤ N ∧ x^2+y^2-z^2=N := by
  have cap : u+v ≤ 2*k := by
    apply (mul_le_mul_iff_right₀ (show 0 < j+2 by omega)).mp
    nlinarith [mul_nonneg (show 0 ≤ u-(j+2) by omega) (show 0 ≤ v-(j+2) by omega)]
  exact rectangle (by omega) hr hj (by omega) (by omega) (by omega) parity cap prod

theorem at_floor {k r : ℤ} (hk : 2 ≤ k) (hr : 0 ≤ r) (hr' : r ≤ 2*k)
    (h : r%4 ≠ 2) : 
    let N : ℤ := (k^2+r)
    ∃ x y z : ℤ, x^2 ≤ N ∧ y^2 ≤ N ∧ z^2 ≤ N ∧ x^2+y^2-z^2=N := by
  by_cases odd : r%2=1
  · exact rectangle (by omega) hr (j:=0) (by omega) (by omega) (u:=1) (v:=r)
      (by omega) hr (by omega) (by omega) (by ring)
  · by_cases zero : r=0
    · subst r; exact ⟨k,0,0,by simp,by positivity,by positivity,by ring⟩
    · exact rectangle (by omega) hr (j:=0) (by omega) (by omega) (u:=2) (v:=r/2)
        (by omega) (by omega) (by omega) (by omega) (by simp; omega)

/-- Every composite odd integer has a nontrivial factorization with both factors odd. -/
private theorem odd_composite {n : ℕ} (large : 1 < n) (odd : n%2=1) (np : ¬n.Prime) :
    ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ a%2=1 ∧ b%2=1 ∧ a*b=n := by
  obtain ⟨a,b,al,bl,eq⟩ := (Nat.not_prime_iff_exists_mul_eq large).mp np
  have oe : a%2=1 ∧ b%2=1 := by
    rw [←eq,Nat.mul_mod] at odd
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> simp [ha] at odd ⊢ <;> omega
  have a1 : a ≠ 1 := by rintro rfl; simp at eq; omega
  have b1 : b ≠ 1 := by rintro rfl; simp at eq; omega
  exact ⟨a,b,by omega,by omega,oe.1,oe.2,eq⟩

private theorem decompose_three {n : ℕ} (large : 27<n) (odd : n%2=1) :
    n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n=3*p) ∨
    ∃ a b : ℕ, 5 ≤ a ∧ 5 ≤ b ∧ a%2=1 ∧ b%2=1 ∧ a*b=n := by
  by_cases prime : n.Prime
  · exact Or.inl prime
  obtain ⟨a,b,agen,bgen,ao,bo,eq⟩ := odd_composite (by omega) odd prime
  have grouped (q : ℕ) (bnd : 3≤q) (qo : q%2=1) (shape : n=3*q) :
      (∃ p : ℕ, p.Prime ∧ n=3*p) ∨
      ∃ a b : ℕ, 5 ≤ a ∧ 5 ≤ b ∧ a%2=1 ∧ b%2=1 ∧ a*b=n := by
    by_cases qp : q.Prime
    · exact Or.inl ⟨q,qp,shape⟩
    obtain ⟨u,v,ul,vl,uo,vo,uv⟩ := odd_composite (by omega) qo qp
    by_cases ubig : 5≤u
    · right
      exact ⟨u,3*v,ubig,by omega,uo,by omega,by rw [shape,←uv]; ring⟩
    · have u3 : u=3 := by omega
      have vbig : 5≤v := by
        by_contra! h; have v3 : v=3 := by omega
        subst u; subst v; omega
      exact Or.inr ⟨3*u,v,by omega,vbig,by omega,vo,by rw [shape,←uv]; ring⟩
  right
  by_cases a3 : a=3
  · exact grouped b bgen bo (by simpa [a3] using eq.symm)
  by_cases b3 : b=3
  · exact grouped a agen ao (by simpa [b3,mul_comm] using eq.symm)
  exact Or.inr ⟨a,b,by omega,by omega,ao,bo,eq⟩

/-- The two hard residuals live at the first and third preceding square. -/
theorem prime_pair {k r : ℕ} (hk : 8 ≤ k) (hr : r ≤ 2*k) (bad : ((k:ℤ)^2+r) ∈ exceptions) :
    r%4=2 ∧ (r+2*k-1).Prime ∧
    ((r+6*k-9).Prime ∨ ∃ q : ℕ, q.Prime ∧ r+6*k-9=3*q) := by
  have rk : r%4=2 := by
    by_contra h
    apply bad
    apply at_floor (by exact_mod_cast (show 2≤k by omega)) (by positivity) (by exact_mod_cast hr)
    omega
  have one : (r+2*k-1).Prime := by
    by_contra np
    obtain ⟨a,b,ag,bg,ao,bo,e⟩ := odd_composite (by omega) (show (r+2*k-1)%2=1 by omega) np
    apply bad
    apply inner_factors (j:=1) (u:=(a:ℤ)) (v:=(b:ℤ)) (by positivity) (by exact_mod_cast hr)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    have e' : (a:ℤ)*b+1=(r:ℤ)+2*k := by exact_mod_cast (show a*b+1=r+2*k by omega)
    nlinarith
  refine ⟨rk,one,?_⟩
  rcases decompose_three (n:=r+6*k-9) (by omega) (by omega) with prime|three|⟨a,b,ag,bg,ao,bo,e⟩
  · exact Or.inl prime
  · exact Or.inr three
  · exfalso; apply bad
    apply inner_factors (j:=3) (u:=(a:ℤ)) (v:=(b:ℤ)) (by positivity) (by exact_mod_cast hr)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    have e' : (a:ℤ)*b+9=(r:ℤ)+6*k := by exact_mod_cast (show a*b+9=r+6*k by omega)
    nlinarith

open Finset

/-- For a prime modulus, each square has at most two roots. Thus whichever
parity the representation needs, more than a fifth of the residues are ruled out. -/
theorem covered_card {p k e : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (he : e ≤ 1) :
    let hits := ((range ((p-1)/2)).image (fun i : ℕ => ((2*i+e:ℕ) : ZMod p))).image
      (fun j => ((k:ZMod p)-j)^2)
    5 * hitsᶜ.card ≤ 4*p := by
  classical
  have odd : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  let shifts := (range ((p-1)/2)).image (fun i : ℕ => ((2*i+e:ℕ) : ZMod p))
  have distinct : shifts.card = (p-1)/2 := by
    dsimp [shifts]
    rw [Finset.card_image_iff.mpr,Finset.card_range]
    intro i hi j hj eq
    have hi' : i < (p-1)/2 := mem_range.mp hi
    have hj' : j < (p-1)/2 := mem_range.mp hj
    have v := congrArg ZMod.val eq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show 2*i+e < p by omega),
      Nat.mod_eq_of_lt (show 2*j+e < p by omega)] at v
    omega
  let f : ZMod p → ZMod p := fun j => ((k:ZMod p)-j)^2
  let hits := shifts.image f
  change 5*hitsᶜ.card≤4*p
  have image_bound := Finset.card_le_mul_card_image (f:=f) shifts 2 (by
    intro r h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    apply le_trans (Finset.card_le_card (t:={v,2*(k:ZMod p)-v}) ?_) Finset.card_le_two
    intro j hj
    have eq := (mem_filter.mp hj).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · have : j=v := by linear_combination -h
      simp [this]
    · have : j=2*(k:ZMod p)-v := by linear_combination -h
      simp [this])
  change shifts.card ≤ 2*hits.card at image_bound
  rw [distinct] at image_bound
  rw [Finset.card_compl,ZMod.card]
  omega

theorem square_mod_two (x : ℤ) : x^2%2=x%2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> simp [h]

/-- A residue hit in the parity required by n constructs the bounded point. -/
theorem cover_gives_point {p n k : ℕ} (hp : 3≤p) (span : 2*p≤k)
    (lo : k^2 ≤ n) (hi : n < (k+1)^2)
    (hit : (n:ZMod p) ∈ (((range ((p-1)/2)).image (fun i : ℕ => ((2*i+(n+k+1)%2:ℕ) : ZMod p))).image
      (fun j => ((k:ZMod p)-j)^2))) : 
    let N : ℤ := (n:ℤ)
    ∃ x y z : ℤ, x^2 ≤ N ∧ y^2 ≤ N ∧ z^2 ≤ N ∧ x^2+y^2-z^2=N := by
  obtain ⟨_,sh,rflhit⟩ := mem_image.mp hit
  obtain ⟨i,il,rfl⟩ := mem_image.mp sh
  have ihi := mem_range.mp il
  let j : ℕ := 2*i+(n+k+1)%2
  have jb : j+2≤p := by dsimp [j]; omega
  have dz : (p:ℤ) ∣ (n:ℤ)-((k:ℤ)-j)^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [j,sub_eq_zero] using rflhit.symm
  have odd : ((n:ℤ)-((k:ℤ)-j)^2)%2=1 := by
    have e := square_mod_two ((k:ℤ)-j)
    dsimp [j] at *; omega
  let r : ℤ := (n:ℤ)-(k:ℤ)^2
  have lb : (k:ℤ)^2 ≤ n := by exact_mod_cast lo
  have ub : (n:ℤ)<((k:ℤ)+1)^2 := by exact_mod_cast hi
  have eq : (k:ℤ)^2+r=n := by dsimp [r]; ring
  rw [←eq]
  apply short_shift (j:=(j:ℤ)) (d:=(p:ℤ)) (by dsimp [r]; omega) (by dsimp [r]; nlinarith)
    (by positivity) (by exact_mod_cast jb) (by omega) (by omega)
  · simpa only [eq] using odd
  · simpa only [eq] using dz

/-- At most (4/5)^|P| of any full block in a fixed class modulo four survives the local
tests inside one square interval. This is uniform in the position of its left endpoint. -/
theorem block_bound (P S : Finset ℕ) (a k : ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ 5≤p ∧ 2*p≤k)
    (bad : ∀ i ∈ S, i < ∏ p ∈ P, p ∧ k^2 ≤ a+4*i ∧ a+4*i < (k+1)^2 ∧
      ((a+4*i : ℕ) : ℤ) ∈ exceptions) :
    5^P.card*S.card ≤ 4^P.card * ∏ p ∈ P, p := by
  classical
  let e := (a+k+1)%2
  let (p : ↥P) : Fact p.val.Prime := ⟨(pr _ p.2).1⟩
  let hits (p : ℕ) : Finset (ZMod p) := ((range ((p-1)/2)).image (fun i : ℕ => ((2*i+e:ℕ) : ZMod p))).image
      (fun j => ((k:ZMod p)-j)^2)
  let lift (i : ↥S) (p : ↥P) : ↥(hits p.val)ᶜ :=
    ⟨((a+4*i.val:ℕ):ZMod p.val), by
      apply mem_compl.mpr
      intro hit
      obtain ⟨_,lo,hi,impossible⟩ := bad _ i.2
      apply impossible
      apply cover_gives_point (p:=p.val) (by have := (pr _ p.2).2.1; omega) (pr _ p.2).2.2 lo hi
      simpa only [show (a+4*i.val+k+1)%2=e by dsimp [e]; omega] using hit⟩
  have separate {i j : ↥S} (h : lift i=lift j) (lt : i.val < j.val) : False := by
    have every (p : ℕ) (hp : p ∈ P) : p ∣ j.val-i.val := by
      let pp : ↥P := ⟨p,hp⟩
      have z : ((a+4*i.val:ℕ):ZMod p)=((a+4*j.val:ℕ):ZMod p) :=
        congrArg Subtype.val (congrFun h pp)
      have castzero : ((4*(j.val-i.val):ℕ):ZMod p)=0 := by
        push_cast [Nat.cast_sub lt.le] at z ⊢
        linear_combination -z
      have d := (ZMod.natCast_eq_zero_iff _ _).mp castzero
      apply ((pr p hp).1.dvd_mul.mp d).resolve_left
      intro u
      have := Nat.le_of_dvd (by decide : 0<4) u
      have := (pr p hp).2.1
      omega
    have total : (∏ p ∈ P, p) ∣ j.val-i.val := by
      apply Finset.prod_dvd_of_isRelPrime _ every
      intro p hp q hq ne
      have cop := (Nat.coprime_primes (pr _ hp).1 (pr _ hq).1).mpr ne
      exact Nat.coprime_iff_isRelPrime.mp cop
    have jb := (bad _ j.2).1
    have := Nat.eq_zero_of_dvd_of_lt total (show j.val-i.val < ∏ p ∈ P, p by omega)
    omega
  have inj : Function.Injective lift := by
    intro i j h
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (separate h lt)
    · exact eq
    · exact False.elim (separate h.symm gt)
  have cards := Fintype.card_le_of_injective lift inj
  simp only [Fintype.card_coe,Fintype.card_pi] at cards
  calc
    5^P.card*S.card ≤ 5^P.card*∏ p : ↥P, (hits p.val)ᶜ.card := Nat.mul_le_mul_left _ cards
    _ = ∏ p : ↥P, 5*(hits p.val)ᶜ.card := by simp [Finset.prod_mul_distrib]
    _ ≤ ∏ p : ↥P, 4*p.val := Finset.prod_le_prod' (fun p _ => covered_card (pr _ p.2).2.1 (by dsimp [e]; omega))
    _ = 4^P.card*∏ p ∈ P, p := by
      simp [Finset.prod_mul_distrib]
      exact Finset.prod_attach P id

/-- An effective upper bound for exceptions in each individual square gap. The
error term is one incomplete block, regardless of the position of the gap. -/
theorem gap_bound (P S : Finset ℕ) (k : ℕ) (hk : 8≤k)
    (pr : ∀ p ∈ P, p.Prime ∧ 5≤p ∧ 2*p≤k)
    (bad : ∀ r ∈ S, r≤2*k ∧ ((k:ℤ)^2+r) ∈ exceptions) :
    let Q := ∏ p ∈ P, p
    5^P.card*S.card ≤ (k/2/Q+1)*(4^P.card*Q) := by
  classical
  let Q := ∏ p ∈ P, p
  have pos : 0<Q := Finset.prod_pos fun p hp => by have := (pr p hp).2.1; omega
  let cell (r:ℕ) := r/4/Q
  let offset (r:ℕ) := r/4%Q
  have coords {r : ℕ} (hr : r ∈ S) : r=4*(Q*cell r)+2+4*offset r := by
    have m := (prime_pair hk (bad r hr).1 (bad r hr).2).1
    have d := Nat.mod_add_div (r/4) Q
    dsimp [cell,offset]; omega
  let cap := (4^P.card*Q)/5^P.card
  have size (b : ℕ) : (S.filter fun r => cell r=b).card ≤ cap := by
    let F := S.filter fun r => cell r=b
    let I := F.image offset
    have ids : I.card = F.card := by
      apply Finset.card_image_iff.mpr
      intro r hr t ht same
      obtain ⟨rs,rb⟩ := mem_filter.mp hr
      obtain ⟨ts,tb⟩ := mem_filter.mp ht
      have rc := coords rs
      have tc := coords ts
      rw [rb] at rc; rw [tb] at tc
      change offset r = offset t at same
      omega
    let a := k^2+4*(Q*b)+2
    have bound := block_bound P I a k pr (by
      intro i h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨rs,rb⟩ := mem_filter.mp hr
      have off : offset r < Q := Nat.mod_lt _ pos
      have rc := coords rs
      rw [rb] at rc
      have arg : a+4*offset r=k^2+r := by dsimp [a]; omega
      rw [arg]
      obtain ⟨small,none⟩ := bad r rs
      refine ⟨off,by omega,by nlinarith,?_⟩
      simpa only [Nat.cast_add,Nat.cast_pow] using none)
    rw [ids] at bound
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [Nat.mul_comm] using bound)
  have raw := Finset.card_le_mul_card_image_of_maps_to (f:=cell) (s:=S) (t:=range (k/2/Q+1))
    (by
      intro r hr; apply mem_range.mpr
      have rk := (bad r hr).1
      have h : r/4 ≤ k/2 := by omega
      dsimp [cell]; exact Nat.lt_succ_of_le (Nat.div_le_div_right h)) cap (fun b _ => size b)
  rw [Finset.card_range] at raw
  have sc := Nat.div_mul_le_self (4^P.card*Q) (5^P.card)
  change 5^P.card*S.card ≤ (k/2/Q+1)*(4^P.card*Q)
  calc
    _ ≤ 5^P.card*(cap*(k/2/Q+1)) := Nat.mul_le_mul_left _ raw
    _ = (k/2/Q+1)*(cap*5^P.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sc

end SquareShell

namespace OMA.R_oeis_a390380_R1_H2_R1_H1_R2
open SquareShell

/-- Factor witnesses for the surviving pairs with the third residual equal to q. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → (q-p)%4=0 →
    let k := 2+(q-p)/4
    let n := (k-1)^2+p
    1000000 < n → Squarefree n → k^2 ≤ n → n < (k+1)^2 → (n-k^2)%4=2 →
    (∀ d j : ℕ, 3 ≤ d → d ≤ k → 2*j+2 ≤ k → j+2 ≤ d → (n+k+j)%2=1 →
      ¬ (d:ℤ) ∣ (n:ℤ)-((k:ℤ)-j)^2) →
    ∃ x u v : ℕ, x ≤ k ∧ u%2=v%2 ∧ u+v≤2*k ∧ x^2+u*v=n

/-- Factor witnesses for the surviving pairs with the third residual equal to 3*q. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < 3*q → (3*q-p)%4=0 →
    let k := 2+(3*q-p)/4
    let n := (k-1)^2+p
    1000000 < n → Squarefree n → k^2 ≤ n → n < (k+1)^2 → (n-k^2)%4=2 →
    (∀ d j : ℕ, 3 ≤ d → d ≤ k → 2*j+2 ≤ k → j+2 ≤ d → (n+k+j)%2=1 →
      ¬ (d:ℤ) ∣ (n:ℤ)-((k:ℤ)-j)^2) →
    ∃ x u v : ℕ, x ≤ k ∧ u%2=v%2 ∧ u+v≤2*k ∧ x^2+u*v=n

theorem main : H1 → H2 → OMA.R_oeis_a390380_R1_H2_R1.H1 := by
  intro twoPrime threePrime n hn hf
  classical
  let k := n.sqrt
  let r := n-k^2
  have lb : k^2 ≤ n := Nat.sqrt_le' n
  have ub : n < (k+1)^2 := Nat.lt_succ_sqrt' n
  have large : 1000≤k := Nat.le_sqrt'.mpr (by omega)
  have eq : k^2+r=n := by dsimp [r]; omega
  have ri : r≤2*k := by nlinarith
  have ez : (k:ℤ)^2+r=n := by exact_mod_cast eq
  by_contra bad
  have impossible : ((k:ℤ)^2+r) ∈ OMA.S_oeis_a390380.exceptions := by
    rw [ez]
    change ¬ ∃ x y z : ℤ, x^2≤(n:ℤ) ∧ y^2≤(n:ℤ) ∧ z^2≤(n:ℤ) ∧ x^2+y^2-z^2=(n:ℤ)
    exact bad
  obtain ⟨mod4,pp,third⟩ := prime_pair (by omega : 8≤k) ri impossible
  have sieve (d j : ℕ) (_hd : 3≤d) (span : d≤k) (back : 2*j+2≤k) (dj : j+2≤d) (par : (n+k+j)%2=1) :
      ¬ (d:ℤ) ∣ (n:ℤ)-((k:ℤ)-j)^2 := by
    intro divides
    apply impossible
    apply short_shift (j:=(j:ℤ)) (d:=(d:ℤ)) (by positivity) (by exact_mod_cast ri)
      (by positivity) (by exact_mod_cast dj) (by exact_mod_cast span) (by exact_mod_cast back)
    · rw [ez]
      have hh := square_mod_two ((k:ℤ)-j)
      omega
    · rwa [ez]
  let p := r+2*k-1
  have shape : (k-1)^2+p=n := by
    have s : k-1+1=k := by omega
    have t : p+1=r+2*k := by dsimp [p]; omega
    nlinarith [congrArg (fun a : ℕ => a^2) s]
  have a : p+1=r+2*k := by dsimp [p]; omega
  have b : r+6*k-9+9=r+6*k := by omega
  have witness : ∃ x u v : ℕ, x≤k ∧ u%2=v%2 ∧ u+v≤2*k ∧ x^2+u*v=n := by
    rcases third with prime|⟨q,prime,hq⟩
    · have half : 2+(r+6*k-9-p)/4=k := by omega
      have w := twoPrime p (r+6*k-9) pp prime (by omega) (by omega)
      dsimp only at w
      rw [half,shape] at w
      exact w hn hf lb ub mod4 sieve
    · have half : 2+(3*q-p)/4=k := by omega
      have w := threePrime p q pp prime (by omega) (by omega)
      dsimp only at w
      rw [half,shape] at w
      exact w hn hf lb ub mod4 sieve
  obtain ⟨x,u,v,xk,par,cap,h⟩ := witness
  have h' : (x:ℤ)^2+(u:ℤ)*v=n := by exact_mod_cast h
  apply impossible
  apply rectangle (j:=(k:ℤ)-x) (u:=(u:ℤ)) (v:=(v:ℤ)) (by positivity) (by positivity)
    (by omega) (by omega) (by positivity) (by positivity) (by omega) (by exact_mod_cast cap)
  nlinarith

end OMA.R_oeis_a390380_R1_H2_R1_H1_R2
