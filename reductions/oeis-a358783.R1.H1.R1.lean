import OMAReductions.R_oeis_a358783_R1

/-!
Credit: @bdharris26. The six-endpoint circumcenter equation is due to @nixhound.
For odd prime polygon orders its incidence polynomial cannot vanish. After
folding modulo X^n-1, its sixth-order term forces three endpoint pairs either
to have equal sums or to have equal nonzero centered products. The equal
sums give collinear chord midpoints. In the centered case the eighth-order
term contradicts distinctness of the sums. The small heptagon case uses a
primitive seventh root in the field of order 29. At odd composite orders
the remaining cyclotomic divisibility concerns chords of unequal lengths.
-/

namespace OMA.R_oeis_a358783_R1_H1_R1

open OMA.S_oeis_a358783 OMA.R_oeis_a358783_R1 Polynomial
open scoped ComplexConjugate

private theorem polygon_power {n : ℕ} (positive : 0 < n) (i : ℕ) : (vertex n i)^n=1 := by
  rw [vertex_pow, ← pow_mul, Nat.mul_comm, pow_mul,
    (Complex.isPrimitiveRoot_exp n positive.ne').pow_eq_one, one_pow]

private theorem polygon_unit (n i : ℕ) : vertex n i * conj (vertex n i) = 1 := by
  rw [Complex.mul_conj, vunit]
  norm_num

private theorem reverse_power {n : ℕ} (positive : 0<n) {i : ℕ} (small : i<n) :
    (Complex.exp (2*Real.pi*Complex.I/n))^(n-i) = conj (vertex n i) := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/n)
  have vpow : vertex n i = ζ^i := vertex_pow n i
  have unit := polygon_unit n i
  have nz : vertex n i ≠ 0 := by
    intro h
    rw [h,zero_mul] at unit
    exact zero_ne_one unit
  apply mul_left_cancel₀ nz
  rw [unit]
  change vertex n i * ζ^(n-i) = 1
  rw [vpow, ← pow_add, Nat.add_sub_of_le small.le]
  exact (Complex.isPrimitiveRoot_exp n positive.ne').pow_eq_one

/-- An odd polygon has no pair of vertices at a right angle from its center. -/
private theorem norm_chord_sum_ne_two {n : ℕ} (odd : Odd n) (positive : 0<n) (i j : ℕ) :
    Complex.normSq (vertex n i + vertex n j) ≠ 2 := by
  intro hnorm
  let x := vertex n i
  let y := vertex n j
  have xu : x * conj x = 1 := polygon_unit n i
  have yu : y * conj y = 1 := polygon_unit n j
  have sx : x^n=1 := polygon_power positive i
  have sy : y^n=1 := polygon_power positive j
  have hs : (x+y)*conj (x+y) = 2 := by
    rw [Complex.mul_conj, show Complex.normSq (x+y)=2 from hnorm]
    norm_num
  rw [map_add] at hs
  have cross : x*conj y+y*conj x=0 := by linear_combination hs-xu-yu
  have neg : x^2= -(y^2) := by linear_combination x*y*cross-y^2*xu-x^2*yu
  have impossible := congrArg (fun z : ℂ => z^n) neg
  simp only [odd.neg_pow, pow_right_comm x 2 n,pow_right_comm y 2 n,sx,sy,one_pow] at impossible
  norm_num at impossible

private theorem determinant_equation (a u v : ℂ) (h k D x y : ℝ)
    (hd : D=2*(u.re*v.im-u.im*v.re)) (hx : x=h*v.im-k*u.im) (hy : y=u.re*k-v.re*h)
    (concurrent : (D*a.re-x)^2+(D*a.im-y)^2+x^2+y^2=2*D^2) :
    let w := conj u*v-u*conj v
    let l := (h:ℂ)*v-(k:ℂ)*u
    let L := (h:ℂ)*conj v-(k:ℂ)*conj u
    (w*a-l)*(-w*conj a-L)+l*L+2*w^2 = 0 := by
  let z : ℂ := ⟨x,y⟩
  have hw : conj u*v-u*conj v=Complex.I*(D:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hd] <;> ring
  have hl : (h:ℂ)*v-(k:ℂ)*u=Complex.I*z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,z,hx,hy] <;> ring
  have hL : (h:ℂ)*conj v-(k:ℂ)*conj u= -Complex.I*conj z := by
    simpa using congrArg (fun q : ℂ => conj q) hl
  dsimp only
  rw [hw,hl,hL]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,pow_two,z] <;>
    first | linear_combination concurrent | ring


private theorem exponential_jet {R : Type*} [CommRing R] (t : R) (j : ℕ) : ∃ w : R,
    (1+2*t+2*t^2)^j = 1+2*(j:R)*t+2*(j:R)^2*t^2 + t^3*w := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w*(1+2*t+2*t^2) + 4*(j:R)+4*(j:R)^2*(1+t),?_⟩
    rw [pow_succ,hw,Nat.cast_succ]
    ring

private theorem norm_jet {R : Type*} [CommRing R] (t a b r s : R) : ∃ w : R,
    (2+a*t+b*t^2+t^3*r)*(2-a*t+b*t^2+t^3*s) =
      4+(4*b-a^2)*t^2+t^3*w := by
  refine ⟨r*(2-a*t+b*t^2+t^3*s)+s*(2+a*t+b*t^2)+b^2*t,?_⟩
  ring

private theorem cross_jet {R : Type*} [CommRing R] (t a b c d r s u v : R) : ∃ w : R,
    (-a*t+b*t^2+t^3*r)*(c*t+d*t^2+t^3*s) -
    (a*t+b*t^2+t^3*u)*(-c*t+d*t^2+t^3*v) = t^3*(2*(b*c-a*d)+t*w) := by
  refine ⟨r*(c+d*t+t^2*s)+s*(-a+b*t) - u*(-c+d*t+t^2*v)-v*(a+b*t),?_⟩
  ring

private theorem numerator_jet {R : Type*} [CommRing R] (t a b c d r s u v : R)
    (e f : R) : ∃ w : R,
    (a*t^2+t^3*r)*(c*t+e*t^2+t^3*s)-(b*t^2+t^3*u)*(d*t+f*t^2+t^3*v) =
      t^3*(a*c-b*d+t*w) := by
  refine ⟨a*(e+t*s)+r*(c+e*t+t^2*s)-b*(f+t*v)-u*(d+f*t+t^2*v),?_⟩
  ring

private theorem final_jet {R : Type*} [CommRing R] (t : R) (nil : t^7=0)
    (a A w l W J K : R)
    (ha : ∃ r, a=2+t*r) (hA : ∃ r, A=2+t*r)
    (hw : ∃ r, W=t^3*(w+t*r)) (hl : ∃ r, J=t^3*(l+t*r))
    (hL : ∃ r, K=t^3*(-l+t*r)) :
    (W*a-J)*(-W*A-K)+J*K+2*W^2 = -2*(w-l)^2*t^6 := by
  obtain ⟨a',ra⟩ := ha
  obtain ⟨A',rA⟩ := hA
  obtain ⟨w',rw'⟩ := hw
  obtain ⟨j',rj⟩ := hl
  obtain ⟨k',rk⟩ := hL
  have product (c d f g : R) : (t^3*(c+t*f))*(t^3*(d+t*g))=t^6*(c*d) := by
    calc _ = t^6*(c*d)+t^7*(c*g+d*f+t*f*g) := by ring
         _ = _ := by rw [nil]; ring
  have h1 : W*a-J = t^3*((2*w-l)+t*(w*a'+w'*(2+t*a')-j')) := by rw [rw',ra,rj]; ring
  have h2 : -W*A-K = t^3*((-2*w+l)+t*(-w*A'-w'*(2+t*A')-k')) := by rw [rw',rA,rk]; ring
  rw [h1,h2,rj,rk,pow_two W,rw',product,product,product]
  ring

private theorem ring_points {R : Type*} [CommRing R] (t : R) (nil : t^7=0)
    (a b c A B C α β γ u v w : R)
    (ra : ∃ e, a=2+α*t+u*t^2+t^3*e) (rb : ∃ e, b=2+β*t+v*t^2+t^3*e)
    (rc : ∃ e, c=2+γ*t+w*t^2+t^3*e) (rA : ∃ e, A=2-α*t+u*t^2+t^3*e)
    (rB : ∃ e, B=2-β*t+v*t^2+t^3*e) (rC : ∃ e, C=2-γ*t+w*t^2+t^3*e) :
    let h := b*B-a*A
    let k := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-k*(b-a)
    let K := h*(C-A)-k*(B-A)
    let x := β-α
    let y := γ-α
    let U := v-u
    let V := w-u
    let H := (4*v-β^2)-(4*u-α^2)
    let T := (4*w-γ^2)-(4*u-α^2)
    (W*a-J)*(-W*A-K)+J*K+2*W^2 = -2*(2*(U*y-x*V)-(H*y-T*x))^2*t^6 := by
  obtain ⟨a',ha⟩ := ra
  obtain ⟨b',hb⟩ := rb
  obtain ⟨c',hc⟩ := rc
  obtain ⟨A',hA⟩ := rA
  obtain ⟨B',hB⟩ := rB
  obtain ⟨C',hC⟩ := rC
  let xs := β-α
  let ys := γ-α
  let U := v-u
  let V := w-u
  have ub : b-a = xs*t+U*t^2+t^3*(b'-a') := by rw [hb,ha]; dsimp [xs,U]; ring
  have vc : c-a = ys*t+V*t^2+t^3*(c'-a') := by rw [hc,ha]; dsimp [ys,V]; ring
  have uB : B-A = -xs*t+U*t^2+t^3*(B'-A') := by rw [hB,hA]; dsimp [xs,U]; ring
  have vC : C-A = -ys*t+V*t^2+t^3*(C'-A') := by rw [hC,hA]; dsimp [ys,V]; ring
  obtain ⟨ap,aprod⟩ := norm_jet t α u a' A'
  obtain ⟨bp,bprod⟩ := norm_jet t β v b' B'
  obtain ⟨cp,cprod⟩ := norm_jet t γ w c' C'
  let H := (4*v-β^2)-(4*u-α^2)
  let T := (4*w-γ^2)-(4*u-α^2)
  have h : b*B-a*A=H*t^2+t^3*(bp-ap) := by rw [ha,hb,hA,hB,aprod,bprod]; dsimp [H]; ring
  have k : c*C-a*A=T*t^2+t^3*(cp-ap) := by rw [ha,hc,hA,hC,aprod,cprod]; dsimp [T]; ring
  apply final_jet t nil
  · exact ⟨α+u*t+t^2*a',by rw [ha]; ring⟩
  · exact ⟨-α+u*t+t^2*A',by rw [hA]; ring⟩
  · rw [ub,vc,uB,vC]
    exact cross_jet t xs U ys V (B'-A') (c'-a') (b'-a') (C'-A')
  · rw [h,k,ub,vc]
    exact numerator_jet t H T ys xs (bp-ap) (c'-a') (cp-ap) (b'-a') V U
  · rw [h,k,uB,vC]
    obtain ⟨o,ho⟩ := numerator_jet t H T (-ys) (-xs) (bp-ap) (C'-A') (cp-ap) (B'-A') V U
    exact ⟨o,ho.trans (by dsimp [H,T,xs,ys]; ring)⟩

private theorem root_of_unity_jet {n : ℕ} (prime : n.Prime) (enough : 7 ≤ n) :
    let R := AdjoinRoot (X^7 : (ZMod n)[X])
    let t : R := AdjoinRoot.root _
    let z := 1+2*t+2*t^2
    z^n=1 ∧ t^7=0 ∧ (∀ q : ZMod n, (AdjoinRoot.of (X^7 : (ZMod n)[X]) q)*t^6=0 → q=0) := by
  letI : Fact n.Prime := ⟨prime⟩
  let f : (ZMod n)[X] := X^7
  let R := AdjoinRoot f
  let t : R := AdjoinRoot.root f
  have ht : t^7=0 := by simpa [f,t,←AdjoinRoot.mk_X,←map_pow] using (AdjoinRoot.mk_self f)
  have right (q : ZMod n) (equation : (AdjoinRoot.of f q)*t^6=0) : q=0 := by
    have hz : AdjoinRoot.mk f (C q*X^6)=0 := by simpa only [map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] using equation
    have hq := (X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_zero.mp hz)) 6 (by decide)
    simpa [coeff_C_mul_X_pow] using hq
  refine ⟨?_,ht,right⟩
  have rzero : t^n=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le enough
    calc t^n = t^(7+j) := congrArg (fun k : ℕ => t^k) hj
         _ = 0 := by rw [pow_add,ht,zero_mul]
  change (1+2*t+2*t^2)^n=1
  rw [show 1+2*t+2*t^2 = 1+t*(2+2*t) by ring]
  let Y : (ZMod n)[X] := X*(2+2*X)
  have hf := congrArg (fun g : (ZMod n)[X] => AdjoinRoot.mk f g)
    (add_pow_char (1 : (ZMod n)[X]) Y n)
  simp only [Y,map_add,map_one,map_pow,map_mul,map_ofNat,AdjoinRoot.mk_X,one_pow] at hf
  exact hf.trans (by change 1+(t*(2+2*t))^n=1; rw [mul_pow,rzero,zero_mul,add_zero])

private theorem finite_obstruction (n : ℕ) (hp : n.Prime) (enough : 7≤n)
    (p q r : ℕ × ℕ) (p1 : p.1<n) (p2 : p.2<n) (q1 : q.1<n) (q2 : q.2<n)
    (r1 : r.1<n) (r2 : r.2<n) :
    let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
    let t (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1)+X^(n-e.2)
    let a := s p
    let b := s q
    let c := s r
    let A := t p
    let B := t q
    let C := t r
    let h := b*B-a*A
    let k := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-k*(b-a)
    let K := h*(C-A)-k*(B-A)
    X^n-1 ∣ (W*a-J)*(-W*A-K)+J*K+2*W^2 →
    let sum (e : ℕ × ℕ) := (e.1 : ZMod n)+e.2
    let prod (e : ℕ × ℕ) := (e.1 : ZMod n)*e.2
    (prod q-prod p)*(sum r-sum p) = (prod r-prod p)*(sum q-sum p) := by
  dsimp only
  intro dividesAtN
  letI : Fact n.Prime := ⟨hp⟩
  let f : (ZMod n)[X] := X^7
  let R := AdjoinRoot f
  let t : R := AdjoinRoot.root f
  let z := 1+2*t+2*t^2
  let a : ℤ[X] →ₐ[ℤ] R := aeval z
  let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
  let b (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1)+X^(n-e.2)
  let sums (e : ℕ × ℕ) : R := 2*((e.1:R)+e.2)
  let squares (e : ℕ × ℕ) : R := 2*((e.1:R)^2+(e.2:R)^2)
  obtain ⟨power,nil,extract⟩ := root_of_unity_jet hp enough
  change z^n=1 at power
  change t^7=0 at nil
  have nc : (n:R)=0 := by
    calc (n:R) = (AdjoinRoot.of f) (n:ZMod n) := (map_natCast _ _).symm
         _ = 0 := by rw [ZMod.natCast_self,map_zero]
  have forward (e : ℕ × ℕ) : ∃ o, a (s e)=2+sums e*t+squares e*t^2+t^3*o := by
    obtain ⟨u,hu⟩ := exponential_jet t e.1
    obtain ⟨v,hv⟩ := exponential_jet t e.2
    refine ⟨u+v,?_⟩
    simp only [a,s,map_add,map_pow,aeval_X,z,hu,hv,sums,squares]
    ring
  have backward (e : ℕ × ℕ) (i : e.1<n) (j : e.2<n) :
      ∃ o, a (b e)=2-sums e*t+squares e*t^2+t^3*o := by
    obtain ⟨u,hu⟩ := exponential_jet t (n-e.1)
    obtain ⟨v,hv⟩ := exponential_jet t (n-e.2)
    refine ⟨u+v,?_⟩
    simp only [a,b,map_add,map_pow,aeval_X,z,hu,hv,sums,squares,Nat.cast_sub i.le,Nat.cast_sub j.le,nc]
    ring
  let diff (Q T : ℤ[X]) := a Q-a T
  obtain ⟨O,divides⟩ := dividesAtN
  have value := congrArg (fun Q : ℤ[X] => a Q) divides
  let h := a (s q)*a (b q)-a (s p)*a (b p)
  let k := a (s r)*a (b r)-a (s p)*a (b p)
  let W := diff (b q) (b p)*diff (s r) (s p)-diff (s q) (s p)*diff (b r) (b p)
  let J := h*diff (s r) (s p)-k*diff (s q) (s p)
  let K := h*diff (b r) (b p)-k*diff (b q) (b p)
  have ident : (W*a (s p)-J)*(-W*a (b p)-K)+J*K+2*W^2=0 := by
    change a _ = a _ at value
    simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,map_one] at value
    rw [show a (Polynomial.X : ℤ[X])=z from aeval_X z,power,sub_self,zero_mul] at value
    simpa only [W,diff,h,k,J,K,a,s,b,map_add,map_pow,aeval_X] using value
  have eq := ring_points t nil (a (s p)) (a (s q)) (a (s r)) (a (b p)) (a (b q)) (a (b r))
    (sums p) (sums q) (sums r) (squares p) (squares q) (squares r)
    (forward p) (forward q) (forward r) (backward p p1 p2) (backward q q1 q2) (backward r r1 r2)
  dsimp only at eq
  change (W*a (s p)-J)*(-W*a (b p)-K)+J*K+2*W^2 = _ at eq
  rw [ident] at eq
  let S (e : ℕ × ℕ) : ZMod n := (e.1:ZMod n)+e.2
  let M (e : ℕ × ℕ) : ZMod n := (e.1:ZMod n)*e.2
  let det := (M q-M p)*(S r-S p)-(M r-M p)*(S q-S p)
  have scale : (AdjoinRoot.of f (-512*det^2))*t^6=0 := by
    rw [eq]
    simp only [det,M,S,map_mul,map_add,map_sub,map_pow,map_neg,map_ofNat,map_natCast,sums,squares]
    ring
  have small : (-512:ZMod n)*det^2=0 := extract _ scale
  have odd : Odd n := hp.odd_of_ne_two (by omega)
  have two : (2:ZMod n) ≠ 0 := by
    intro h
    have dvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
    exact (by omega : ¬ n≤2) (Nat.le_of_dvd (by decide) dvd)
  have large : (-512:ZMod n) ≠ 0 := by
    rw [show (-512:ZMod n) = -(2^9 : ZMod n) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero _ two)
  apply sub_eq_zero.mp
  by_contra nz
  exact (pow_ne_zero 2 nz) ((mul_eq_zero.mp small).resolve_left large)


private theorem cube_jet {R : Type*} [CommRing R] (t : R) (j : ℕ) : ∃ w : R,
    (1+6*t+18*t^2+36*t^3)^j = 1+6*(j:R)*t+18*(j:R)^2*t^2+36*(j:R)^3*t^3+t^4*w := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    let a : R := j
    refine ⟨w*(1+6*t+18*t^2+36*t^3)+216*a+324*a^2+216*a^3+
      648*(a^2+a^3)*t+1296*a^3*t^2,?_⟩
    rw [pow_succ,hw,Nat.cast_succ]; dsimp [a]; ring

private theorem norm_four {R : Type*} [CommRing R] (t a b c r s : R) : ∃ w : R,
    (2+a*t+b*t^2+c*t^3+t^4*r)*(2-a*t+b*t^2-c*t^3+t^4*s) =
      4+(4*b-a^2)*t^2+t^4*w := by
  refine ⟨b^2-2*a*c-c^2*t^2+r*(2-a*t+b*t^2-c*t^3+t^4*s)+s*(2+a*t+b*t^2+c*t^3),?_⟩
  ring

private theorem cross_five {R : Type*} [CommRing R] (t a b c d e f r s u v : R) : ∃ w : R,
    (-a*t+b*t^2-c*t^3+t^4*r)*(d*t+e*t^2+f*t^3+t^4*s)-
    (a*t+b*t^2+c*t^3+t^4*u)*(-d*t+e*t^2-f*t^3+t^4*v) = t^3*(2*(b*d-a*e)+t^2*w) := by
  refine ⟨2*(b*f-c*e)+r*(d+e*t+f*t^2+t^3*s)+s*(-a+b*t-c*t^2)-
    u*(-d+e*t-f*t^2+t^3*v)-v*(a+b*t+c*t^2),?_⟩
  ring

private theorem num_five {R : Type*} [CommRing R] (t A B a b c d e f r s u v : R) : ∃ w : R,
    (A*t^2+t^4*r)*(a*t+b*t^2+c*t^3+t^4*s)-(B*t^2+t^4*u)*(d*t+e*t^2+f*t^3+t^4*v) =
      t^3*((A*a-B*d)+(A*b-B*e)*t+t^2*w) := by
  refine ⟨A*(c+t*s)+r*(a+b*t+c*t^2+t^3*s)-B*(f+t*v)-u*(d+e*t+f*t^2+t^3*v),?_⟩
  ring

private theorem complete_squares {R : Type*} [CommRing R]
    (t a A α β w W J K : R) (nil : t^9=0)
    (hs : ∃ s, a+A=4+t^2*s) (hd : ∃ s, a-A=2*α*t+t^2*s)
    (hn : ∃ s, 4-a*A=t^2*((α^2-4*β)+t*s))
    (hw : ∃ r, W=t^3*(w+t^2*r)) (hj : ∃ r, J=t^3*(w+t^2*r))
    (hk : ∃ r, K=t^3*(-w+t^2*r)) :
    8*((W*a-J)*(-W*A-K)+J*K+2*W^2) = 8*(α^2-2*β)*w^2*t^8 := by
  obtain ⟨s,sm⟩ := hs
  obtain ⟨d,dd⟩ := hd
  obtain ⟨b,nn⟩ := hn
  obtain ⟨u,ww⟩ := hw
  obtain ⟨v,jj⟩ := hj
  obtain ⟨z,kk⟩ := hk
  have i1 : 2*(J-K)-(a+A)*W=t^5*(2*(v-z)-4*u-s*(w+t^2*u)) := by rw [sm,ww,jj,kk]; ring
  have i2 : 2*(J+K)-(a-A)*W=t^4*(-2*α*w+t*(2*(v+z)-d*w-(2*α*t+t^2*d)*u)) := by
    rw [dd,ww,jj,kk]; ring
  have kill (z : R) : (t^5*z)^2=0 := by
    calc _ = t^9*(t*z^2) := by ring
         _ = 0 := by rw [nil,zero_mul]
  have sq (x y : R) : (t^4*(x+t*y))^2 = t^8*x^2 := by
    calc _ = t^8*x^2+t^9*(2*x*y+t*y^2) := by ring
         _ = _ := by rw [nil,zero_mul,add_zero]
  have adj : (4-a*A)*W^2 = t^8*((α^2-4*β)*w^2) := by
    rw [nn,ww]
    let h := α^2-4*β
    calc _ = t^8*(h*w^2)+t^9*(b*(w+t^2*u)^2+h*t*u*(2*w+t^2*u)) := by dsimp [h]; ring
         _ = _ := by rw [nil,zero_mul,add_zero]
  calc _ = -(2*(J-K)-(a+A)*W)^2+(2*(J+K)-(a-A)*W)^2+4*((4-a*A)*W^2) := by ring
       _ = _ := by rw [i1,i2,kill,sq,adj]; ring

private theorem equal_products_jet {R : Type*} [CommRing R] (t M : R) (nil : t^9=0)
    (a b c A B C x y z α β γ : R)
    (fa : ∃ r, a=2+6*x*t+18*(x^2-2*M)*t^2+α*t^3+t^4*r)
    (fb : ∃ r, b=2+6*y*t+18*(y^2-2*M)*t^2+β*t^3+t^4*r)
    (fc : ∃ r, c=2+6*z*t+18*(z^2-2*M)*t^2+γ*t^3+t^4*r)
    (ba : ∃ r, A=2-6*x*t+18*(x^2-2*M)*t^2-α*t^3+t^4*r)
    (bb : ∃ r, B=2-6*y*t+18*(y^2-2*M)*t^2-β*t^3+t^4*r)
    (bc : ∃ r, C=2-6*z*t+18*(z^2-2*M)*t^2-γ*t^3+t^4*r) :
    let h := b*B-a*A
    let k := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-k*(b-a)
    let K := h*(C-A)-k*(B-A)
    8*((W*a-J)*(-W*A-K)+J*K+2*W^2) = 576*M*(216*(y-x)*(z-x)*(y-z))^2*t^8 := by
  obtain ⟨a',ha⟩ := fa; obtain ⟨b',hb⟩ := fb; obtain ⟨c',hc⟩ := fc
  obtain ⟨A',hA⟩ := ba; obtain ⟨B',hB⟩ := bb; obtain ⟨C',hC⟩ := bc
  let U := 6*(y-x); let V := 6*(z-x)
  let T := 18*(y^2-x^2); let S := 18*(z^2-x^2)
  let E := β-α; let F := γ-α
  have ub : b-a = U*t+T*t^2+E*t^3+t^4*(b'-a') := by rw [hb,ha]; dsimp [U,T,E]; ring
  have vc : c-a = V*t+S*t^2+F*t^3+t^4*(c'-a') := by rw [hc,ha]; dsimp [V,S,F]; ring
  have uB : B-A = -U*t+T*t^2-E*t^3+t^4*(B'-A') := by rw [hB,hA]; dsimp [U,T,E]; ring
  have vC : C-A = -V*t+S*t^2-F*t^3+t^4*(C'-A') := by rw [hC,hA]; dsimp [V,S,F]; ring
  obtain ⟨ap,aprod⟩ := norm_four t (6*x) (18*(x^2-2*M)) α a' A'
  obtain ⟨bp,bprod⟩ := norm_four t (6*y) (18*(y^2-2*M)) β b' B'
  obtain ⟨cp,cprod⟩ := norm_four t (6*z) (18*(z^2-2*M)) γ c' C'
  have h : b*B-a*A=(2*T)*t^2+t^4*(bp-ap) := by rw [ha,hb,hA,hB,aprod,bprod]; dsimp [T]; ring
  have k : c*C-a*A=(2*S)*t^2+t^4*(cp-ap) := by rw [ha,hc,hA,hC,aprod,cprod]; dsimp [S]; ring
  let w := 2*(T*V-U*S)
  have hw : ∃ o, (B-A)*(c-a)-(b-a)*(C-A)=t^3*(w+t^2*o) := by
    rw [ub,vc,uB,vC]
    exact cross_five t U T E V S F (B'-A') (c'-a') (b'-a') (C'-A')
  have hj : ∃ o, (b*B-a*A)*(c-a)-(c*C-a*A)*(b-a)=t^3*(w+t^2*o) := by
    rw [h,k,ub,vc]
    obtain ⟨o,ho⟩ := num_five t (2*T) (2*S) V S F U T E (bp-ap) (c'-a') (cp-ap) (b'-a')
    exact ⟨o,ho.trans (by dsimp [w]; ring)⟩
  have hk : ∃ o, (b*B-a*A)*(C-A)-(c*C-a*A)*(B-A)=t^3*(-w+t^2*o) := by
    rw [h,k,uB,vC]
    obtain ⟨o,ho⟩ := num_five t (2*T) (2*S) (-V) S (-F) (-U) T (-E) (bp-ap) (C'-A') (cp-ap) (B'-A')
    refine ⟨o,?_⟩
    convert ho using 1 <;> simp only [w,sub_eq_add_neg,neg_mul] <;> ring
  have s : ∃ o, a+A=4+t^2*o := ⟨36*(x^2-2*M)+t^2*(a'+A'),by rw [ha,hA]; ring⟩
  have d : ∃ o, a-A=2*(6*x)*t+t^2*o := ⟨2*α*t+t^2*(a'-A'),by rw [ha,hA]; ring⟩
  have nr : ∃ o, 4-a*A=t^2*((6*x)^2-4*(18*(x^2-2*M))+t*o) := ⟨-t*ap,by rw [ha,hA,aprod];ring⟩
  exact (complete_squares t a A (6*x) (18*(x^2-2*M)) w _ _ _ nil s d nr hw hj hk).trans (by dsimp [w,T,V,U,S];ring)

private theorem rotate_incidence {R : Type*} [CommRing R] (l u : R) (lu : l*u=1)
    (a b c A B C : R) :
    let poly (a b c A B C : R) :=
      let h := b*B-a*A
      let k := c*C-a*A
      let W := (B-A)*(c-a)-(b-a)*(C-A)
      let J := h*(c-a)-k*(b-a)
      let K := h*(C-A)-k*(B-A)
      (W*a-J)*(-W*A-K)+J*K+2*W^2
    poly (l*a) (l*b) (l*c) (u*A) (u*B) (u*C)=poly a b c A B C := by
  have lc (x y : R) : (l*x)*(u*y)=x*y := by linear_combination x*y*lu
  have cl (x y : R) : (u*x)*(l*y)=x*y := by linear_combination x*y*lu
  dsimp only
  simp only [←mul_sub,lc,cl]
  let W := (B-A)*(c-a)-(b-a)*(C-A)
  let H := b*B-a*A
  let K := c*C-a*A
  let J := H*(c-a)-K*(b-a)
  let T := H*(C-A)-K*(B-A)
  have x : H*(l*(c-a))-K*(l*(b-a))=l*J := by dsimp [J];ring
  have y : H*(u*(C-A))-K*(u*(B-A))=u*T := by dsimp [T];ring
  rw [x,y]
  have e : W*(l*a)-l*J=l*(W*a-J) := by ring
  have f : -W*(u*A)-u*T=u*(-W*A-T) := by ring
  rw [e,f,lc,lc]

private theorem ninth_root {n : ℕ} (prime : n.Prime) (enough : 9 ≤ n) :
    let R := AdjoinRoot (X^9 : (ZMod n)[X])
    let t : R := AdjoinRoot.root _
    let z := 1+6*t+18*t^2+36*t^3
    z^n=1 ∧ t^9=0 ∧ (∀ q : ZMod n, (AdjoinRoot.of (X^9 : (ZMod n)[X]) q)*t^8=0 → q=0) := by
  letI : Fact n.Prime := ⟨prime⟩
  let f : (ZMod n)[X] := X^9
  let R := AdjoinRoot f
  let t : R := AdjoinRoot.root f
  have ht : t^9=0 := by simpa [f,t,←AdjoinRoot.mk_X,←map_pow] using (AdjoinRoot.mk_self f)
  have right (q : ZMod n) (equation : (AdjoinRoot.of f q)*t^8=0) : q=0 := by
    have hz : AdjoinRoot.mk f (C q*X^8)=0 := by simpa only [map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] using equation
    have hq := (X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_zero.mp hz)) 8 (by decide)
    simpa [coeff_C_mul_X_pow] using hq
  refine ⟨?_,ht,right⟩
  have rzero : t^n=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le enough
    calc t^n = t^(9+j) := congrArg (fun k : ℕ => t^k) hj
         _ = 0 := by rw [pow_add,ht,zero_mul]
  change (1+6*t+18*t^2+36*t^3)^n=1
  rw [show 1+6*t+18*t^2+36*t^3 = 1+t*(6+18*t+36*t^2) by ring]
  let Y : (ZMod n)[X] := X*(6+18*X+36*X^2)
  have hf := congrArg (fun g : (ZMod n)[X] => AdjoinRoot.mk f g) (add_pow_char (1 : (ZMod n)[X]) Y n)
  simp only [Y,map_add,map_one,map_pow,map_mul,map_ofNat,AdjoinRoot.mk_X,one_pow] at hf
  exact hf.trans (by change 1+(t*(6+18*t+36*t^2))^n=1; rw [mul_pow,rzero,zero_mul,add_zero])

private theorem centered_obstruction (n : ℕ) (hp : n.Prime) (enough : 9≤n)
    (p q r : ℕ × ℕ) (p1 : p.1<n) (p2 : p.2<n) (q1 : q.1<n) (q2 : q.2<n)
    (r1 : r.1<n) (r2 : r.2<n) (shift M : ZMod n) :
    let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
    let b (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1)+X^(n-e.2)
    let a := s p
    let B := s q
    let c := s r
    let A := b p
    let D := b q
    let C := b r
    let h := B*D-a*A
    let k := c*C-a*A
    let W := (D-A)*(c-a)-(B-a)*(C-A)
    let J := h*(c-a)-k*(B-a)
    let K := h*(C-A)-k*(D-A)
    let sum (e : ℕ × ℕ) := (e.1:ZMod n)+e.2
    let prod (e : ℕ × ℕ) := ((e.1:ZMod n)-shift)*(e.2-shift)
    prod p=M → prod q=M → prod r=M →
    X^n-1 ∣ (W*a-J)*(-W*A-K)+J*K+2*W^2 →
    576*M*(216*(sum q-sum p)*(sum r-sum p)*(sum q-sum r))^2=0 := by
  dsimp only
  intro pm qm rm divides
  letI : Fact n.Prime := ⟨hp⟩
  let f : (ZMod n)[X] := X^9
  let R := AdjoinRoot f
  let t : R := AdjoinRoot.root f
  let z := 1+6*t+18*t^2+36*t^3
  let a : ℤ[X] →ₐ[ℤ] R := aeval z
  let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
  let b (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1)+X^(n-e.2)
  let pos (e : ℕ) : R := (e:R)-(AdjoinRoot.of f) shift
  let xs (e : ℕ × ℕ) := pos e.1 + pos e.2
  let third (e : ℕ × ℕ) := 36*((pos e.1)^3+(pos e.2)^3)
  let μ := (AdjoinRoot.of f) M
  let j := shift.val
  let l := z^(n-j)
  let u := z^j
  have jj : j<n := ZMod.val_lt _
  obtain ⟨power,nil,extract⟩ := ninth_root hp enough
  change z^n=1 at power
  change t^9=0 at nil
  have jcast : (j:R)=(AdjoinRoot.of f) shift := by
    calc (j:R) = (AdjoinRoot.of f) (j:ZMod n) := (map_natCast _ _).symm
         _ = _ := by rw [show (j:ZMod n)=shift from ZMod.natCast_zmod_val _]
  have nc : (n:R)=0 := by
    calc (n:R) = (AdjoinRoot.of f) (n:ZMod n) := (map_natCast _ _).symm
         _ = 0 := by rw [ZMod.natCast_self,map_zero]
  have unit : l*u=1 := by rw [show l*u=z^(n-j+j) from (pow_add ..).symm,Nat.sub_add_cancel jj.le,power]
  have forward (e : ℕ × ℕ) (m : ((e.1:ZMod n)-shift)*(e.2-shift)=M) :
      ∃ o, l*a (s e)=2+6*xs e*t+18*((xs e)^2-2*μ)*t^2+third e*t^3+t^4*o := by
    have m' : pos e.1*pos e.2=μ := by simpa only [pos,μ,map_mul,map_sub,map_natCast] using congrArg (AdjoinRoot.of f) m
    obtain ⟨x,hx⟩ := cube_jet t (n-j+e.1)
    obtain ⟨y,hy⟩ := cube_jet t (n-j+e.2)
    have pj (i:ℕ) : ((n-j+i:ℕ):R)=pos i := by rw [Nat.cast_add,Nat.cast_sub jj.le,nc,jcast]; dsimp [pos];ring
    rw [pj] at hx hy
    refine ⟨x+y,?_⟩
    simp only [a,s,map_add,map_pow,aeval_X,l,mul_add,←pow_add]
    change (1+6*t+18*t^2+36*t^3)^(n-j+e.1)+(1+6*t+18*t^2+36*t^3)^(n-j+e.2)=_
    rw [hx,hy,←m']; dsimp [xs,third]; ring
  have backward (e : ℕ × ℕ) (i : e.1<n) (k : e.2<n) (m : ((e.1:ZMod n)-shift)*(e.2-shift)=M) :
      ∃ o, u*a (b e)=2-6*xs e*t+18*((xs e)^2-2*μ)*t^2-third e*t^3+t^4*o := by
    have m' : pos e.1*pos e.2=μ := by simpa only [pos,μ,map_mul,map_sub,map_natCast] using congrArg (AdjoinRoot.of f) m
    obtain ⟨x,hx⟩ := cube_jet t (j+(n-e.1))
    obtain ⟨y,hy⟩ := cube_jet t (j+(n-e.2))
    have pj (i:ℕ) (hi : i<n) : ((j+(n-i):ℕ):R)= -pos i := by
      rw [Nat.cast_add,Nat.cast_sub hi.le,nc,jcast]; dsimp [pos];ring
    rw [pj _ i] at hx
    rw [pj _ k] at hy
    refine ⟨x+y,?_⟩
    simp only [a,b,map_add,map_pow,aeval_X,u,mul_add,←pow_add]
    change (1+6*t+18*t^2+36*t^3)^(j+(n-e.1))+(1+6*t+18*t^2+36*t^3)^(j+(n-e.2))=_
    rw [hx,hy,←m']; dsimp [xs,third]; ring
  let poly (a b c A B C : R) :=
    let h := b*B-a*A
    let k := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-k*(b-a)
    let K := h*(C-A)-k*(B-A)
    (W*a-J)*(-W*A-K)+J*K+2*W^2
  obtain ⟨O,divs⟩ := divides
  have value := congrArg (fun P : ℤ[X] => a P) divs
  have base : poly (a (s p)) (a (s q)) (a (s r)) (a (b p)) (a (b q)) (a (b r)) = 0 := by
    change a _ = a _ at value
    simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,map_one] at value
    rw [show a (Polynomial.X : ℤ[X])=z from aeval_X z,power,sub_self,zero_mul] at value
    simpa only [poly,a,s,b,map_add,map_pow,aeval_X] using value
  have rot := (rotate_incidence l u unit (a (s p)) (a (s q)) (a (s r)) (a (b p)) (a (b q)) (a (b r))).trans base
  have result := equal_products_jet t μ nil _ _ _ _ _ _ (xs p) (xs q) (xs r) (third p) (third q) (third r)
    (forward p pm) (forward q qm) (forward r rm) (backward p p1 p2 pm) (backward q q1 q2 qm) (backward r r1 r2 rm)
  have same : 576*μ*(216*(xs q-xs p)*(xs r-xs p)*(xs q-xs r))^2*t^8=0 := by
    change poly (l*a (s p)) (l*a (s q)) (l*a (s r)) (u*a (b p)) (u*a (b q)) (u*a (b r)) = 0 at rot
    change 8*poly (l*a (s p)) (l*a (s q)) (l*a (s r)) (u*a (b p)) (u*a (b q)) (u*a (b r))=_ at result
    rw [rot,mul_zero] at result
    exact result.symm
  apply extract
  simpa only [xs,pos,μ,map_mul,map_add,map_sub,map_natCast,map_pow,map_ofNat] using
    (show (576:R)*μ*(216*((q.1:R)+q.2-(p.1+p.2: R))*((r.1:R)+r.2-(p.1+p.2: R))*
      ((q.1:R)+q.2-(r.1+r.2: R)))^2*t^8=0 by convert same using 1 <;> dsimp [xs,pos] <;>ring)


private theorem classify_pairs {F : Type*} [Field F] {a b c d e f : F}
    (dis : [a,b,c,d,e,f].Nodup)
    (det : (c*d-a*b)*(e+f-(a+b))=(e*f-a*b)*(c+d-(a+b))) :
    (a+b = c+d ∧ a+b = e+f) ∨
    ∃ t M : F, M≠0 ∧ (a-t)*(b-t)=M ∧ (c-t)*(d-t)=M ∧ (e-t)*(f-t)=M ∧
    c+d ≠ a+b ∧ e+f ≠ a+b ∧ c+d ≠ e+f := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true] at dis
  have noPair {w x y z : F} (wy : w≠y) (wz : w≠z) (s : w+x=y+z) : w*x≠y*z := by
    intro h
    have eq : (w-y)*(w-z)=0 := by linear_combination w*s-h
    exact (mul_ne_zero (sub_ne_zero.mpr wy) (sub_ne_zero.mpr wz)) eq
  by_cases par : c+d=a+b
  · left
    refine ⟨par.symm,?_⟩
    have diff : c*d ≠ a*b := noPair (by grind) (by grind) par
    rw [par,sub_self,mul_zero] at det
    exact (sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left (sub_ne_zero.mpr diff))).symm
  right
  have different : c+d-(a+b) ≠ 0 := sub_ne_zero.mpr par
  let t := (c*d-a*b)/(c+d-(a+b))
  have tq : t*(c+d-(a+b)) = c*d-a*b := div_mul_cancel₀ _ different
  have tr : t*(e+f-(a+b)) = e*f-a*b := by
    dsimp [t]
    rw [div_mul_eq_mul_div,div_eq_iff different]
    exact det
  let M := (a-t)*(b-t)
  have mc : (c-t)*(d-t)=M := by dsimp [M]; linear_combination -tq
  have me : (e-t)*(f-t)=M := by dsimp [M]; linear_combination -tr
  have nonzero : M≠0 := by
    intro zero
    rw [zero] at mc
    have mp : (a-t)*(b-t)=0 := zero
    rcases mul_eq_zero.mp mp with ha|hb <;> rcases mul_eq_zero.mp mc with hc|hd <;>
      simp only [sub_eq_zero] at * <;> grind
  have ep : e+f≠a+b := by
    intro eq
    have cdif := noPair (show e≠a by grind) (show e≠b by grind) eq
    rw [eq,sub_self,mul_zero] at tr
    exact cdif (sub_eq_zero.mp tr.symm)
  have eqr : c+d≠e+f := by
    intro eq
    have cdif := noPair (show c≠e by grind) (show c≠f by grind) eq
    rw [eq] at tq
    apply cdif
    linear_combination tr-tq
  exact ⟨t,M,nonzero,rfl,mc,me,par,ep,eqr⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem heptagon_residues : ∀ i j k l m t : Fin 7,
    i<j → k<l → m<t → [i,j,k,l,m,t].Nodup →
    let s (a b : Fin 7) := (7:ZMod 29)^a.val+7^b.val
    let d (a b : Fin 7) := (7:ZMod 29)^(7-a.val)+7^(7-b.val)
    let a := s i j
    let b := s k l
    let c := s m t
    let A := d i j
    let B := d k l
    let C := d m t
    let h := b*B-a*A
    let g := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-g*(b-a)
    let K := h*(C-A)-g*(B-A)
    (W*a-J)*(-W*A-K)+J*K+2*W^2 ≠ 0 := by decide

private theorem heptagon_exclusion (p q r : ℕ × ℕ)
    (p1 : p.1<p.2) (p2 : p.2<7) (q1 : q.1<q.2) (q2 : q.2<7) (r1 : r.1<r.2) (r2 : r.2<7)
    (distinct : [p.1,p.2,q.1,q.2,r.1,r.2].Nodup) :
    let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
    let d (e : ℕ × ℕ) : ℤ[X] := X^(7-e.1)+X^(7-e.2)
    let a := s p
    let b := s q
    let c := s r
    let A := d p
    let B := d q
    let C := d r
    let h := b*B-a*A
    let k := c*C-a*A
    let W := (B-A)*(c-a)-(b-a)*(C-A)
    let J := h*(c-a)-k*(b-a)
    let K := h*(C-A)-k*(B-A)
    ¬ X^7-1 ∣ (W*a-J)*(-W*A-K)+J*K+2*W^2 := by
  dsimp only
  rintro ⟨Q,divisible⟩
  let i : Fin 7 := ⟨p.1,lt_trans p1 p2⟩
  let j : Fin 7 := ⟨p.2,p2⟩
  let k : Fin 7 := ⟨q.1,lt_trans q1 q2⟩
  let l : Fin 7 := ⟨q.2,q2⟩
  let m : Fin 7 := ⟨r.1,lt_trans r1 r2⟩
  let t : Fin 7 := ⟨r.2,r2⟩
  have nodup : [i,j,k,l,m,t].Nodup := by
    simpa only [i,j,k,l,m,t,List.nodup_cons,List.mem_cons,Fin.mk.injEq,List.not_mem_nil,List.nodup_nil] using distinct
  apply heptagon_residues i j k l m t p1 q1 r1 nodup
  have zero : (7:ZMod 29)^7-1=0 := by decide
  have value := congrArg (fun T : ℤ[X] => aeval (7:ZMod 29) T) divisible
  change aeval (7:ZMod 29) _=aeval (7:ZMod 29) _ at value
  simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,aeval_X,zero,zero_mul] using value

/-- Remaining proper prime powers, whose cyclotomic polynomial has prime-power form. -/
def H1 : Prop := ∀ n : ℕ, (∃ p k : ℕ, p.Prime ∧ n=p^(k+2)) → Odd n → 3 ≤ n →
  ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  [p.1,p.2,q.1,q.2,r.1,r.2].Nodup →
  let s (e : ℕ × ℕ) : ℤ[X] := X^e.1 + X^e.2
  let t (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1) + X^(n-e.2)
  let a := s p
  let b := s q
  let c := s r
  let A := t p
  let B := t q
  let C := t r
  let u := b-a
  let U := B-A
  let v := c-a
  let V := C-A
  let h := b*B-a*A
  let k := c*C-a*A
  let w := U*v-u*V
  let l := h*v-k*u
  let L := h*V-k*U
  ¬ cyclotomic n ℤ ∣ w → (¬ cyclotomic n ℤ ∣ h ∨ ¬ cyclotomic n ℤ ∣ k) →
  ¬ cyclotomic n ℤ ∣ (w*a-l)*(-w*A-L)+l*L+2*w^2

/-- Remaining composite orders with more than one prime divisor. -/
def H2 : Prop := ∀ n : ℕ, ¬ n.Prime → (¬ ∃ p k : ℕ, p.Prime ∧ n=p^(k+2)) → Odd n → 3 ≤ n →
  ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  [p.1,p.2,q.1,q.2,r.1,r.2].Nodup →
  let s (e : ℕ × ℕ) : ℤ[X] := X^e.1 + X^e.2
  let t (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1) + X^(n-e.2)
  let a := s p
  let b := s q
  let c := s r
  let A := t p
  let B := t q
  let C := t r
  let u := b-a
  let U := B-A
  let v := c-a
  let V := C-A
  let h := b*B-a*A
  let k := c*C-a*A
  let w := U*v-u*V
  let l := h*v-k*u
  let L := h*V-k*U
  ¬ cyclotomic n ℤ ∣ w → (¬ cyclotomic n ℤ ∣ h ∨ ¬ cyclotomic n ℤ ∣ k) →
  ¬ cyclotomic n ℤ ∣ (w*a-l)*(-w*A-L)+l*L+2*w^2


/-- At prime order vanishing at 1 adds the missing linear cyclotomic factor. -/
theorem prime_folding {n : ℕ} (prime : n.Prime) {P : ℤ[X]}
    (single : P.eval 1 = 0) (divides : cyclotomic n ℤ ∣ P) : X^n-1 ∣ P := by
  letI : Fact n.Prime := ⟨prime⟩
  obtain ⟨Q,hQ⟩ := divides
  rw [hQ,eval_mul,eval_one_cyclotomic_prime] at single
  have q0 : Q.eval 1 = 0 := (mul_eq_zero.mp single).resolve_left (by exact_mod_cast prime.ne_zero)
  have linear : X-1 ∣ Q := by simpa only [← C_1] using (dvd_iff_isRoot.mpr q0)
  obtain ⟨S,hS⟩ := linear
  use S
  rw [hQ,hS,←mul_assoc,cyclotomic_prime_mul_X_sub_one]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
private theorem at_order (n : ℕ) (odd : Odd n) (hn : 3≤n)
    (orders : n.Prime ∨ H1 ∧ H2) :
    ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → (D*a.re-X)^2 + (D*a.im-Y)^2 + X^2 + Y^2 ≠ 2*D^2 := by
  classical
  intro p q r p1 p2 q1 q2 r1 r2 _ _ _ distinct
  let ζ := Complex.exp (2*Real.pi*Complex.I/n)
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  let s (e : ℕ × ℕ) : ℤ[X] := X^e.1+X^e.2
  let t (e : ℕ × ℕ) : ℤ[X] := X^(n-e.1)+X^(n-e.2)
  let a := vertex n p.1 + vertex n p.2
  let b := vertex n q.1 + vertex n q.2
  let c := vertex n r.1 + vertex n r.2
  let u := b-a
  let v := c-a
  let h := Complex.normSq b-Complex.normSq a
  let k := Complex.normSq c-Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let x := h*v.im-k*u.im
  let y := u.re*k-v.re*h
  let A := s p
  let B := s q
  let C := s r
  let Ar := t p
  let Br := t q
  let Cr := t r
  let U := B-A
  let V := C-A
  let Ur := Br-Ar
  let Vr := Cr-Ar
  let H := B*Br-A*Ar
  let K := C*Cr-A*Ar
  let W := Ur*V-U*Vr
  let L := H*V-K*U
  let Lr := H*Vr-K*Ur
  let P := (W*A-L)*(-W*Ar-Lr)+L*Lr+2*W^2
  change D ≠ 0 → (D*a.re-x)^2+(D*a.im-y)^2+x^2+y^2≠2*D^2
  intro dne eq
  have evs (e : ℕ × ℕ) : aeval ζ (s e) = vertex n e.1+vertex n e.2 := by
    simp only [s,map_add,map_pow,aeval_X,vertex_pow,ζ]
  have evt {e : ℕ × ℕ} (he1 : e.1<n) (he2 : e.2<n) :
      aeval ζ (t e) = conj (vertex n e.1+vertex n e.2) := by
    simp only [t,map_add,map_pow,aeval_X,ζ,reverse_power (by omega : 0<n) he1,
      reverse_power (by omega : 0<n) he2]
  have ea : aeval ζ A=a := evs p
  have eb : aeval ζ B=b := evs q
  have ec : aeval ζ C=c := evs r
  have eA : aeval ζ Ar=conj a := evt (lt_trans p1 p2) p2
  have eB : aeval ζ Br=conj b := evt (lt_trans q1 q2) q2
  have eC : aeval ζ Cr=conj c := evt (lt_trans r1 r2) r2
  have eu : aeval ζ U=u := by simp only [U,u,map_sub,eb,ea]
  have ev : aeval ζ V=v := by simp only [V,v,map_sub,ec,ea]
  have eU : aeval ζ Ur=conj u := by simp only [Ur,u,map_sub,eB,eA]
  have eV : aeval ζ Vr=conj v := by simp only [Vr,v,map_sub,eC,eA]
  have eh : aeval ζ H=(h:ℂ) := by simp only [H,h,map_sub,map_mul,eb,eB,ea,eA,Complex.mul_conj,Complex.ofReal_sub]
  have ek : aeval ζ K=(k:ℂ) := by simp only [K,k,map_sub,map_mul,ec,eC,ea,eA,Complex.mul_conj,Complex.ofReal_sub]
  have ew : aeval ζ W=conj u*v-u*conj v := by simp only [W,map_sub,map_mul,eU,eV,eu,ev]
  have el : aeval ζ L=(h:ℂ)*v-(k:ℂ)*u := by simp only [L,map_sub,map_mul,eh,ek,eu,ev]
  have elr : aeval ζ Lr=(h:ℂ)*conj v-(k:ℂ)*conj u := by simp only [Lr,map_sub,map_mul,eh,ek,eU,eV]
  have vanishes (T : ℤ[X]) : cyclotomic n ℤ ∣ T ↔ aeval ζ T = 0 := by
    rw [cyclotomic_eq_minpoly prim (by omega)]
    constructor
    · rintro ⟨Q,rfl⟩
      simp only [map_mul,minpoly.aeval,zero_mul]
    · exact minpoly.isIntegrallyClosed_dvd (prim.isIntegral (by omega))
  have bad : cyclotomic n ℤ ∣ P := by
    apply (vanishes P).mpr
    simp only [P,map_add,map_neg,map_sub,map_mul,map_ofNat,map_pow,ea,eA,ew,el,elr]
    exact determinant_equation a u v h k D x y rfl rfl rfl eq
  have noncol : ¬ cyclotomic n ℤ ∣ W := by
    intro wdiv
    have wi := congrArg Complex.im ((vanishes W).mp wdiv)
    rw [ew] at wi
    simp only [Complex.sub_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.zero_im] at wi
    apply dne
    dsimp only [D]
    linarith
  have unequal : ¬ cyclotomic n ℤ ∣ H ∨ ¬ cyclotomic n ℤ ∣ K := by
    by_contra! same
    have e1 := (vanishes H).mp same.1
    have e2 := (vanishes K).mp same.2
    rw [eh,Complex.ofReal_eq_zero] at e1
    rw [ek,Complex.ofReal_eq_zero] at e2
    have tx : x=0 := by simp [x,e1,e2]
    have ty : y=0 := by simp [y,e1,e2]
    rw [tx,ty] at eq
    have product : D^2*(Complex.normSq a-2)=0 := by
      dsimp only [Complex.normSq_apply]
      linear_combination eq
    apply norm_chord_sum_ne_two odd (by omega : 0<n) p.1 p.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (pow_ne_zero 2 dne))
  by_cases prime : n.Prime
  · have one : P.eval 1 = 0 := by simp [P,W,L,Lr,H,K,U,V,Ur,Vr,A,B,C,Ar,Br,Cr,s,t]
    have setIn : [p.1,p.2,q.1,q.2,r.1,r.2].toFinset ⊆ Finset.range n := by
      intro d mem
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at mem
      rw [Finset.mem_range]
      rcases mem with h|h|h|h|h|h <;> omega
    have card := Finset.card_le_card setIn
    rw [List.toFinset_card_of_nodup distinct, Finset.card_range] at card
    change 6≤n at card
    have seven : 7≤n := by obtain ⟨i,hi⟩ := odd; omega
    have folded := prime_folding prime one bad
    have arithmetic := finite_obstruction n prime seven p q r (lt_trans p1 p2) p2
      (lt_trans q1 q2) q2 (lt_trans r1 r2) r2 folded
    by_cases isSeven : n=7
    · subst n
      exact heptagon_exclusion p q r p1 p2 q1 q2 r1 r2 distinct folded
    have nine : 9≤n := by obtain ⟨i,hi⟩ := odd; omega
    letI : Fact n.Prime := ⟨prime⟩
    have moddistinct : [(p.1:ZMod n), p.2, q.1, q.2, r.1, r.2].Nodup := by
      apply List.Nodup.of_map (f:=fun x : ZMod n => x.val)
      simpa only [List.map_cons,List.map_nil,ZMod.val_natCast_of_lt (lt_trans p1 p2),
        ZMod.val_natCast_of_lt p2,ZMod.val_natCast_of_lt (lt_trans q1 q2),
        ZMod.val_natCast_of_lt q2,ZMod.val_natCast_of_lt (lt_trans r1 r2),
        ZMod.val_natCast_of_lt r2] using distinct
    rcases classify_pairs moddistinct arithmetic with ⟨spq,spr⟩ | ⟨shift,M,mne,mp,mq,mr,pq,pr,qr⟩
    · have prodeq {d e : ℕ × ℕ} (sums : (d.1:ZMod n)+d.2=(e.1:ZMod n)+e.2) :
          vertex n d.1*vertex n d.2=vertex n e.1*vertex n e.2 := by
        simp only [vertex_pow,←pow_add]
        have hmod : d.1+d.2≡e.1+e.2 [MOD n] :=
          (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_add] using sums)
        have period (j : ℕ) : ζ^(j%n)=ζ^j := by
          calc ζ^(j%n) = ζ^(j%n)*((ζ^n)^(j/n)) := by rw [prim.pow_eq_one,one_pow,mul_one]
               _ = ζ^j := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
        exact (period _).symm.trans ((congrArg (fun j : ℕ => ζ^j) hmod).trans (period _))
      let g := vertex n p.1*vertex n p.2
      have form (i j : ℕ) :
          (vertex n i*vertex n j)*conj (vertex n i+vertex n j)=vertex n i+vertex n j := by
        rw [map_add]
        linear_combination vertex n j * polygon_unit n i + vertex n i * polygon_unit n j
      have ga : g*conj a=a := form p.1 p.2
      have gb : g*conj b=b := by
        rw [show g=vertex n q.1*vertex n q.2 from prodeq (d:=p) (e:=q) spq]
        exact form q.1 q.2
      have gc : g*conj c=c := by
        rw [show g=vertex n r.1*vertex n r.2 from prodeq (d:=p) (e:=r) spr]
        exact form r.1 r.2
      have gu : g*conj u=u := by simp only [u,map_sub,mul_sub,gb,ga]
      have gv : g*conj v=v := by simp only [v,map_sub,mul_sub,gc,ga]
      apply noncol ((vanishes W).mpr (ew.trans ?_))
      calc conj u*v-u*conj v = conj u*(g*conj v)-(g*conj u)*conj v := by rw [gu,gv]
           _ = 0 := by ring
    · have eig := centered_obstruction n prime nine p q r (lt_trans p1 p2) p2
        (lt_trans q1 q2) q2 (lt_trans r1 r2) r2 shift M mp mq mr folded
      have two : (2:ZMod n) ≠ 0 := by
        intro e
        have h := congrArg ZMod.val e
        rw [show (2:ZMod n)=((2:ℕ):ZMod n) by rfl,ZMod.val_natCast_of_lt (by omega),
          ZMod.val_zero] at h
        omega
      have three : (3:ZMod n) ≠ 0 := by
        intro e
        have h := congrArg ZMod.val e
        rw [show (3:ZMod n)=((3:ℕ):ZMod n) by rfl,ZMod.val_natCast_of_lt (by omega),
          ZMod.val_zero] at h
        omega
      have k216 : (216:ZMod n)≠0 := by
        rw [show (216:ZMod n)=2^3*3^3 by norm_num]
        exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
      have k576 : (576:ZMod n)≠0 := by
        rw [show (576:ZMod n)=2^6*3^2 by norm_num]
        exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
      exact (mul_ne_zero (mul_ne_zero k576 mne) (pow_ne_zero 2 (mul_ne_zero
        (mul_ne_zero (mul_ne_zero k216 (sub_ne_zero.mpr pq)) (sub_ne_zero.mpr pr))
        (sub_ne_zero.mpr qr)))) eig
  · obtain ⟨powers, mixed⟩ := orders.resolve_left prime
    by_cases pow : ∃ l k : ℕ, l.Prime ∧ n=l^(k+2)
    · exact powers n pow odd hn p q r p1 p2 q1 q2 r1 r2 distinct noncol unequal bad
    · exact mixed n prime pow odd hn p q r p1 p2 q1 q2 r1 r2 distinct noncol unequal bad

/-- No three chords with six distinct endpoints give the forbidden incidence at odd prime orders. -/
theorem disjoint_prime (n : ℕ) (hp : n.Prime) (odd : Odd n) (hn : 3≤n) :
    ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → (D*a.re-X)^2 + (D*a.im-Y)^2 + X^2 + Y^2 ≠ 2*D^2 :=
  at_order n odd hn (Or.inl hp)

theorem main : H1 → H2 → OMA.R_oeis_a358783_R1.H1 := by
  intro powers mixed n odd hn
  exact at_order n odd hn (Or.inr ⟨powers,mixed⟩)

end OMA.R_oeis_a358783_R1_H1_R1
