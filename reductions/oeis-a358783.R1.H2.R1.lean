import OMAReductions.R_oeis_a358783_R1

/-!
Credit: @bdharris26. The shared-endpoint projection and the prime-power
endpoint obstruction were recorded by @nixhound in the public A358783 desk
notes. The definitions of the polygon and the circumcenter are from the
registered parent.

Two chords of a regular polygon with an odd number of vertices cannot be
perpendicular. This excludes every triple of distinct diameter circles on
at most four polygon vertices away from the vertices themselves. For a fork
on five vertices, the cyclotomic polynomial divides an explicit integer
polynomial. Conjugations fixing the fork and one further endpoint move the
last endpoint to at most two positions. In particular, when p² divides n,
four labels in the subpolygon of multiples of p force the fifth into it.
-/

namespace OMA.R_oeis_a358783_R1_H2_R1

open OMA.S_oeis_a358783
open OMA.R_oeis_a358783_R1
open scoped ComplexConjugate

open Polynomial

/-- If p² divides the polygon order and four labels belong to the subpolygon
of multiples of p, the other label must belong to that subpolygon too.
The three multipliers 1, 1 + L and 1 + 2L are different on any outsider,
where the polygon order is pL. This applies to mixed orders as well. -/
theorem prime_square_orbit {p L a b c d e : ℕ} (prime : p.Prime) (large : 3≤p)
    (Lpos : 0<L) (pL : p∣L) (ha : a<p*L) (hb : b<p*L) (hc : c<p*L) (hd : d<p*L)
    (he : e<p*L) (pa : p∣a) (pb : p∣b) (pc : p∣c) (pd : p∣d)
    (small : ∀ u v : Fin (p*L),
      (u.val.Coprime (p*L) ∧ u.val*a%(p*L)=a ∧ u.val*b%(p*L)=b ∧
        u.val*c%(p*L)=c ∧ u.val*d%(p*L)=d) →
      (v.val.Coprime (p*L) ∧ v.val*a%(p*L)=a ∧ v.val*b%(p*L)=b ∧
        v.val*c%(p*L)=c ∧ v.val*d%(p*L)=d) →
      u.val*e%(p*L)=e ∨ v.val*e%(p*L)=e ∨ u.val*e%(p*L)=v.val*e%(p*L)) : p∣e := by
  let FixesFour (n a b c d t : ℕ) : Prop :=
    t.Coprime n ∧ t*a%n=a ∧ t*b%n=b ∧ t*c%n=c ∧ t*d%n=d
  by_contra nope
  have LL : p≤L := Nat.le_of_dvd Lpos pL
  have cop (t : ℕ) : (1+t*L).Coprime (p*L) := by
    have cL : (1+t*L).Coprime L := by simp [Nat.coprime_add_mul_right_left]
    have cp : (1+t*L).Coprime p := Nat.Coprime.of_dvd_right pL cL
    exact cp.mul_right cL
  have fix (t i : ℕ) (ih : i<p*L) (di : p∣i) : (1+t*L)*i%(p*L)=i := by
    obtain ⟨j,ij⟩ := di
    have eq : (1+t*L)*i = i+(t*j)*(p*L) := by rw [ij]; ring
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih]
  have unit1 : 1+1*L < p*L := by nlinarith
  have unit2 : 1+2*L < p*L := by nlinarith
  let u : Fin (p*L) := ⟨1+1*L,unit1⟩
  let v : Fin (p*L) := ⟨1+2*L,unit2⟩
  have fixes (t : ℕ) : FixesFour (p*L) a b c d (1+t*L) :=
    ⟨cop t,fix t _ ha pa,fix t _ hb pb,fix t _ hc pc,fix t _ hd pd⟩
  have neq {s t : ℕ} (nt : ¬p∣t) :
      ((s+t*L)*e)%(p*L) ≠ (s*e)%(p*L) := by
    intro bad
    have congr : s*e+t*L*e ≡ s*e+0 [MOD p*L] := by
      unfold Nat.ModEq
      simpa only [add_mul,add_zero] using bad
    have dv : p*L ∣ t*L*e := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (s*e) congr)
    rw [show p*L=L*p by ring, show t*L*e=L*(t*e) by ring] at dv
    have pt : p∣t*e := Nat.dvd_of_mul_dvd_mul_left Lpos dv
    exact (prime.dvd_mul.mp pt).elim nt nope
  have n1 : ¬p∣1 := prime.not_dvd_one
  have n2 : ¬p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  rcases small u v (fixes 1) (fixes 2) with h|h|h
  · exact neq (s:=1) n1 (by simpa [u,Nat.mod_eq_of_lt he] using h)
  · exact neq (s:=1) n2 (by simpa [v,Nat.mod_eq_of_lt he] using h)
  · apply neq (s:=1+L) n1
    simpa only [u,v,one_mul,show 1+L+L=1+2*L by ring] using h.symm

/-- In the remaining proper prime-power orders, one end of the disjoint
diameter lies in the subpolygon of multiples of p. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → Odd p →
  let n := p^(k+2)
  ∀ a b c d e : Fin n, a.val=0 → [a,b,c,d,e].Nodup →
    (p∣d.val ∨ p∣e.val) →
    let fixes (j t : Fin n) := t.val.Coprime n ∧ t.val*a.val%n=a.val ∧
      t.val*b.val%n=b.val ∧ t.val*c.val%n=c.val ∧ t.val*j.val%n=j.val
    let orbit (i j : Fin n) := ∀ u v : Fin n, fixes i u → fixes i v →
      u.val*j.val%n=j.val ∨ v.val*j.val%n=j.val ∨ u.val*j.val%n=v.val*j.val%n
    let w : ℤ[X] := X^a.val+X^b.val+X^c.val-X^b.val*X^c.val*X^(n-a.val)
    let v : ℤ[X] := X^(n-a.val)+X^(n-b.val)+X^(n-c.val)-X^(n-b.val)*X^(n-c.val)*X^a.val
    orbit d e → orbit e d →
      ¬ cyclotomic n ℤ ∣ w*v-w*(X^(n-d.val)+X^(n-e.val))-v*(X^d.val+X^e.val)+
        2*(X^d.val*X^(n-e.val)+X^e.val*X^(n-d.val))

/-- Exclude the explicit incidence divisibility for mixed orders with
at least two different prime factors, subject to both orbit bounds. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n →
  (∀ p k : ℕ, p.Prime → n ≠ p^(k+1)) →
  ∀ a b c d e : Fin n, a.val=0 → [a,b,c,d,e].Nodup →
    let fixes (j t : Fin n) := t.val.Coprime n ∧ t.val*a.val%n=a.val ∧
      t.val*b.val%n=b.val ∧ t.val*c.val%n=c.val ∧ t.val*j.val%n=j.val
    let orbit (i j : Fin n) := ∀ u v : Fin n, fixes i u → fixes i v →
      u.val*j.val%n=j.val ∨ v.val*j.val%n=j.val ∨ u.val*j.val%n=v.val*j.val%n
    let w : ℤ[X] := X^a.val+X^b.val+X^c.val-X^b.val*X^c.val*X^(n-a.val)
    let v : ℤ[X] := X^(n-a.val)+X^(n-b.val)+X^(n-c.val)-X^(n-b.val)*X^(n-c.val)*X^a.val
    orbit d e → orbit e d →
      ¬ cyclotomic n ℤ ∣ w*v-w*(X^(n-d.val)+X^(n-e.val))-v*(X^d.val+X^e.val)+
        2*(X^d.val*X^(n-e.val)+X^e.val*X^(n-d.val))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_oeis_a358783_R1.H2 := by
  classical
  let Perp (u v : ℂ) : Prop := u * conj v + v * conj u = 0

  let Aligned (u v : ℂ) : Prop := u * conj v - v * conj u = 0

  have perp_symm {u v : ℂ} (h : Perp u v) : Perp v u := by
    dsimp only [Perp] at *
    rw [add_comm]
    exact h

  have perp_sub {u v w : ℂ} (h : Perp u v) (h' : Perp u w) :
      Perp u (v-w) := by
    dsimp only [Perp] at *
    rw [map_sub]
    linear_combination h-h'

  have aligned_of_perp {u v w : ℂ} (hu : u ≠ 0)
      (hv : Perp u v) (hw : Perp u w) : Aligned v w := by
    dsimp only [Perp] at hv hw
    dsimp only [Aligned]
    have h : (v * conj w - w * conj v) * conj u = 0 := by
      linear_combination conj w * hv - conj v * hw
    exact (mul_eq_zero.mp h).resolve_right (by simpa using hu)

  have perp_of_aligned {u v w : ℂ} (hv : v ≠ 0)
      (h : Aligned u v) (h' : Perp v w) : Perp u w := by
    dsimp only [Aligned] at h
    dsimp only [Perp] at *
    have he : (u * conj w + w * conj u) * v = 0 := by
      linear_combination u * h' - w * h
    exact (mul_eq_zero.mp he).resolve_right hv

  have conj_unit_diff {a b : ℂ}
      (ha : a * conj a = 1) (hb : b * conj b = 1) :
      a*b*conj (a-b) = -(a-b) := by
    rw [map_sub]
    linear_combination b * ha - a * hb

  have no_perp_chords {n : ℕ} (hn : Odd n) {a b c d : ℂ}
      (ar : a^n = 1) (br : b^n = 1) (cr : c^n = 1) (dr : d^n = 1)
      (ha : a * conj a = 1) (hb : b * conj b = 1)
      (hc : c * conj c = 1) (hd : d * conj d = 1)
      (hab : a ≠ b) (hcd : c ≠ d) : ¬ Perp (a-b) (c-d) := by
    intro h
    dsimp only [Perp] at h
    have x := conj_unit_diff ha hb
    have y := conj_unit_diff hc hd
    have he : (a-b)*(c-d)*(a*b+c*d) = 0 := by
      linear_combination a*b*(a-b)*y + c*d*(c-d)*x - a*b*c*d*h
    have hz := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))
    have hneg : a*b = -(c*d) := eq_neg_of_add_eq_zero_left hz
    have hpow := congrArg (fun x : ℂ => x^n) hneg
    simp [hn.neg_pow, mul_pow, ar, br, cr, dr] at hpow
    norm_num at hpow

  have no_collinear_unit {a b c : ℂ}
      (ha : a * conj a = 1) (hb : b * conj b = 1) (hc : c * conj c = 1)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Aligned (a-b) (a-c) := by
    intro h
    dsimp only [Aligned] at h
    have x := conj_unit_diff ha hb
    have y := conj_unit_diff ha hc
    have he : (a-b)*(a-c)*(b-c) = 0 := by
      linear_combination b*(a-b)*y - c*(a-c)*x - a*b*c*h
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
      (sub_ne_zero.mpr hbc) he

  let RightAt (z a b : ℂ) := Perp (a-z) (b-z)

  have no_star {z a b c e : ℂ} (haz : a ≠ z)
      (hb : b * conj b = 1) (hc : c * conj c = 1) (he : e * conj e = 1)
      (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
      (h1 : RightAt z a b) (h2 : RightAt z a c) (h3 : RightAt z a e) : False := by
    have u : Perp (a-z) (b-c) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub h1 h2
    have v : Perp (a-z) (b-e) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub h1 h3
    exact no_collinear_unit hb hc he hbc hbe hce (aligned_of_perp (sub_ne_zero.mpr haz) u v)

  have no_chain {n : ℕ} (hn : Odd n) {z a b c e : ℂ}
      (ha : a * conj a = 1) (hb : b * conj b = 1) (hc : c * conj c = 1) (he : e * conj e = 1)
      (ar : a^n=1) (br : b^n=1) (cr : c^n=1) (er : e^n=1)
      (haz : a ≠ z) (hbz : b ≠ z) (hbc : b ≠ c) (hae : a ≠ e)
      (h1 : RightAt z a b) (h2 : RightAt z a c) (h3 : RightAt z b e) : False := by
    have u : Perp (a-z) (b-c) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub h1 h2
    have v : Perp (b-z) (a-e) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub (perp_symm h1) h3
    exact no_perp_chords hn br cr ar er hb hc ha he hbc hae
      (perp_of_aligned (sub_ne_zero.mpr hbz) (aligned_of_perp (sub_ne_zero.mpr haz) u h1) v)

  have projection_formula {z a b c : ℂ} (haz : a ≠ z) (hbc : b ≠ c)
      (hb : b * conj b = 1) (hc : c * conj c = 1)
      (h1 : RightAt z a b) (h2 : RightAt z a c) :
      2*z = a+b+c-b*c*conj a := by
    have hp : Perp (a-z) (b-c) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub h1 h2
    dsimp only [Perp] at hp
    have delta := conj_unit_diff hb hc
    have htt : (b-c)*(b*c*conj (a-z) - (a-z)) = 0 := by
      linear_combination b*c*hp - (a-z)*delta
    have ht := (mul_eq_zero.mp htt).resolve_left (sub_ne_zero.mpr hbc)
    have hcon : b*c*conj (a-z) = a-z := sub_eq_zero.mp ht
    change (a-z)*conj (b-z) + (b-z)*conj (a-z) = 0 at h1
    have huu : (a-z)*(b*c*conj (b-z) + b-z) = 0 := by
      linear_combination b*c*h1 - (b-z)*hcon
    have hu := (mul_eq_zero.mp huu).resolve_left (sub_ne_zero.mpr haz)
    rw [map_sub] at hcon hu
    linear_combination hcon - hu + c*hb

  have trace_of_incidence {z a b c d e : ℂ}
      (hw : 2*z = a+b+c-b*c*conj a) (h : RightAt z d e) :
      let w := a+b+c-b*c*conj a
      w*conj w - w*(conj d+conj e) - conj w*(d+e) + 2*(d*conj e+e*conj d) = 0 := by
    dsimp only
    rw [← hw]
    change (d-z)*conj (e-z)+(e-z)*conj (d-z) = 0 at h
    simp only [map_sub] at h
    simp only [map_mul, map_ofNat]
    linear_combination 2*h

  let Equation (s z : ℂ) : Prop :=
    (s.re-z.re)^2 + (s.im-z.im)^2 + z.re^2 + z.im^2 = 2

  have right_of_equation {n i j : ℕ} {z : ℂ}
      (h : Equation (vertex n i + vertex n j) z) :
      RightAt z (vertex n i) (vertex n j) := by
    have hi := vunit n i
    have hj := vunit n j
    dsimp only [Equation] at h
    simp only [Complex.add_re, Complex.add_im, Complex.normSq_apply] at hi hj h
    dsimp only [RightAt, Perp]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re]
      nlinarith only [h, hi, hj]
    · simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_im]
      ring

  have other_equations (a b c : ℂ)
      (hd : 2*((b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)) ≠ 0) :
      let u := b-a
      let v := c-a
      let h := Complex.normSq b-Complex.normSq a
      let k := Complex.normSq c-Complex.normSq a
      let D := 2*(u.re*v.im-u.im*v.re)
      let X := h*v.im-k*u.im
      let Y := u.re*k-v.re*h
      let z : ℂ := ⟨X/D,Y/D⟩
      Equation a z → Equation b z ∧ Equation c z := by
    dsimp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply, Equation]
    intro h
    let D := 2*((b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re))
    let X := (b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im))*(c.im-a.im) -
      (c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im))*(b.im-a.im)
    let Y := (b.re-a.re)*(c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im)) -
      (c.re-a.re)*(b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im))
    change (a.re-X/D)^2 + (a.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2 at h
    have l1 : 2*((b.re-a.re)*(X/D)+(b.im-a.im)*(Y/D)) =
        b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im) := by
      field_simp [show D ≠ 0 from hd]
      dsimp only [X,Y,D]
      ring
    have l2 : 2*((c.re-a.re)*(X/D)+(c.im-a.im)*(Y/D)) =
        c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im) := by
      field_simp [show D ≠ 0 from hd]
      dsimp only [X,Y,D]
      ring
    change ((b.re-X/D)^2 + (b.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2) ∧
       ((c.re-X/D)^2 + (c.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2)
    constructor
    · linear_combination h - l1
    · linear_combination h - l2

  let SameEdge {α : Type} (a b c d : α) : Prop :=
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

  let Touch {α : Type} (a b c d : α) : Prop :=
    a=c ∨ a=d ∨ b=c ∨ b=d

  /- Orient and permute three distinct unordered edges so a shared endpoint comes first. -/
  have fork_cases {α : Type} {P : α → α → Prop}
      (sym : ∀ {a b}, P a b → P b a)
      (forbid : ∀ a b c d e, a ≠ b → a ≠ c → b ≠ c → d ≠ e →
        ¬ SameEdge a b d e → ¬ SameEdge a c d e → P a b → P a c → P d e → False)
      {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
      (d12 : ¬ SameEdge a b c d) (d13 : ¬ SameEdge a b e f) (d23 : ¬ SameEdge c d e f)
      (p1 : P a b) (p2 : P c d) (p3 : P e f) (rep : ¬ [a,b,c,d,e,f].Nodup) : False := by
    classical
    have run {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
        (d12 : ¬ SameEdge a b c d) (d13 : ¬ SameEdge a b e f) (d23 : ¬ SameEdge c d e f)
        (p1 : P a b) (p2 : P c d) (p3 : P e f) (same : Touch a b c d) : False := by
      rcases same with h|h|h|h
      · subst c
        apply forbid a b d e f <;> first | assumption | (dsimp only [SameEdge] at * <;> grind)
      · subst d
        apply forbid a b c e f <;> first | assumption | exact sym p2 | (dsimp only [SameEdge] at * <;> grind)
      · subst c
        apply forbid b a d e f <;> first | assumption | exact sym p1 | (dsimp only [SameEdge] at * <;> grind)
      · subst d
        apply forbid b a c e f <;> first | assumption | exact sym p1 | exact sym p2 | (dsimp only [SameEdge] at * <;> grind)
    have same : Touch a b c d ∨ Touch a b e f ∨ Touch c d e f := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
        List.nodup_nil, and_true] at rep
      (dsimp only [Touch] at * <;> grind)
    rcases same with h|h|h
    · exact run hab hcd hef d12 d13 d23 p1 p2 p3 h
    · exact run hab hef hcd d13 d12 (by (dsimp only [SameEdge] at * <;> grind)) p1 p3 p2 h
    · exact run hcd hef hab d23 (by (dsimp only [SameEdge] at * <;> grind)) (by (dsimp only [SameEdge] at * <;> grind)) p2 p3 p1 h

  have vertex_root {n : ℕ} (hn : 0<n) (i : ℕ) : (vertex n i)^n=1 := by
    rw [vertex_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow]

  have vertex_unit (n i : ℕ) : vertex n i * conj (vertex n i) = 1 := by
    rw [Complex.mul_conj, vunit]
    norm_num

  have vertex_ne {n i j : ℕ} (hi : i<n) (hj : j<n) (hij : i≠j) :
      vertex n i ≠ vertex n j := by
    intro he
    apply hij
    apply (Complex.isPrimitiveRoot_exp n (by omega)).pow_inj hi hj
    simpa only [vertex_pow] using he

  have distinct_fork {n : ℕ} (hn : Odd n) {z : ℂ}
      (hz : ∀ i < n, vertex n i ≠ z) {a b c d e : ℕ}
      (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) (he : e<n)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (de : d ≠ e)
      (d1 : ¬ SameEdge a b d e) (d2 : ¬ SameEdge a c d e)
      (h1 : RightAt z (vertex n a) (vertex n b))
      (h2 : RightAt z (vertex n a) (vertex n c))
      (h3 : RightAt z (vertex n d) (vertex n e)) : [a,b,c,d,e].Nodup := by
    have pos : 0<n := by omega
    have exclude {i j : ℕ} (hi : i<n) (hj : j<n) (dj1 : ¬ SameEdge a b i j)
        (dj2 : ¬ SameEdge a c i j) (hij : RightAt z (vertex n i) (vertex n j)) :
        i ≠ a ∧ i ≠ b ∧ i ≠ c := by
      constructor
      · rintro rfl
        have bj : b ≠ j := by (dsimp only [SameEdge] at * <;> grind)
        have cj : c ≠ j := by (dsimp only [SameEdge] at * <;> grind)
        exact no_star (hz _ hi) (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _)
          (vertex_ne hb hc bc) (vertex_ne hb hj bj) (vertex_ne hc hj cj) h1 h2 hij
      constructor
      · rintro rfl
        have aj : a ≠ j := by (dsimp only [SameEdge] at * <;> grind)
        exact no_chain hn (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _)
          (vertex_root pos _) (vertex_root pos _) (vertex_root pos _) (vertex_root pos _)
          (hz _ ha) (hz _ hi) (vertex_ne hi hc bc) (vertex_ne ha hj aj) h1 h2 hij
      · rintro rfl
        have aj : a ≠ j := by (dsimp only [SameEdge] at * <;> grind)
        exact no_chain hn (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _)
          (vertex_root pos _) (vertex_root pos _) (vertex_root pos _) (vertex_root pos _)
          (hz _ ha) (hz _ hi) (vertex_ne hi hb bc.symm) (vertex_ne ha hj aj) h2 h1 hij
    have xd := exclude hd he d1 d2 h3
    have xe := exclude he hd (by (dsimp only [SameEdge] at * <;> grind)) (by (dsimp only [SameEdge] at * <;> grind)) (perp_symm h3)
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil, and_true]
    grind


  /- Twice the second intersection of the circles on diameters AB and AC,
  with conjugation of the root labelled a represented by its inverse exponent. -/
  let forkPolynomial (n a b c : ℕ) : ℤ[X] :=
    X^a + X^b + X^c - X^b * X^c * X^(n-a)

  /- The conjugate of the fork polynomial at an n-th root of unity. -/
  let reverseFork (n a b c : ℕ) : ℤ[X] :=
    X^(n-a) + X^(n-b) + X^(n-c) - X^(n-b) * X^(n-c) * X^a

  /- This polynomial vanishes at the primitive root if the fork also belongs
  to the diameter circle of d and e. Its coefficients are integers. -/
  let incidencePolynomial (n a b c d e : ℕ) : ℤ[X] :=
    let w := forkPolynomial n a b c
    let v := reverseFork n a b c
    w*v - w*(X^(n-d)+X^(n-e)) - v*(X^d+X^e) +
      2*(X^d*X^(n-e)+X^e*X^(n-d))

  have root_reverse {n : ℕ} (hn : 0<n) {i : ℕ} (hi : i<n) :
      (Complex.exp (2*Real.pi*Complex.I/n))^(n-i) = conj (vertex n i) := by
    let ζ := Complex.exp (2*Real.pi*Complex.I/n)
    have vpow := vertex_pow n i
    change vertex n i = ζ^i at vpow
    have hunit := vertex_unit n i
    have nz : vertex n i ≠ 0 := by
      intro h
      rw [h, zero_mul] at hunit
      exact zero_ne_one hunit
    apply mul_left_cancel₀ nz
    rw [hunit]
    change vertex n i * ζ^(n-i) = 1
    rw [vpow, ← pow_add, Nat.add_sub_of_le hi.le]
    exact (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one

  have divisibility_of_fork {n a b c d e : ℕ} (hn : 0<n)
      (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) (he : e<n) {z : ℂ}
      (hz : vertex n a ≠ z) (bc : b≠c)
      (p1 : RightAt z (vertex n a) (vertex n b))
      (p2 : RightAt z (vertex n a) (vertex n c))
      (p3 : RightAt z (vertex n d) (vertex n e)) :
      cyclotomic n ℤ ∣ incidencePolynomial n a b c d e := by
    let ζ := Complex.exp (2*Real.pi*Complex.I/n)
    have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hw := projection_formula hz (vertex_ne hb hc bc) (vertex_unit _ _) (vertex_unit _ _) p1 p2
    have zero := trace_of_incidence hw p3
    rw [cyclotomic_eq_minpoly prim hn]
    apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral hn)
    dsimp only [incidencePolynomial, forkPolynomial, reverseFork]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    have f (i : ℕ) : ζ^i = vertex n i := (vertex_pow n i).symm
    have g {i : ℕ} (hi : i<n) : ζ^(n-i) = conj (vertex n i) := root_reverse hn hi
    rw [g ha, g hb, g hc, g hd, g he, f a, f b, f c, f d, f e]
    simpa only [map_add, map_sub, map_mul, Complex.conj_conj] using zero

  /- Multiplying vertex labels by a unit modulo n permutes primitive-root
  conjugates. These units fix the indicated four vertices individually. -/
  let FixesFour (n a b c d t : ℕ) : Prop :=
    t.Coprime n ∧ t*a%n=a ∧ t*b%n=b ∧ t*c%n=c ∧ t*d%n=d

  /- Under the conjugations fixing the fork and one end of the third diameter,
  the other end has at most two images. -/
  let SmallOrbit (n a b c d e : ℕ) : Prop :=
    ∀ u v : Fin n, FixesFour n a b c d u → FixesFour n a b c d v →
      u.val*e%n=e ∨ v.val*e%n=e ∨ u.val*e%n=v.val*e%n

  have right_of_trace {z d e : ℂ}
      (h : (2*z)*conj (2*z) - (2*z)*(conj d+conj e) -
          conj (2*z)*(d+e) + 2*(d*conj e+e*conj d) = 0) : RightAt z d e := by
    dsimp only [RightAt, Perp]
    simp only [map_mul,map_ofNat] at h
    simp only [map_sub]
    linear_combination (1/2:ℂ)*h

  have right_at_conjugate {n a b c d e t : ℕ} (hn : 0<n)
      (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) (he : e<n)
      (fixed : FixesFour n a b c d t) {z : ℂ}
      (hw : 2*z=vertex n a+vertex n b+vertex n c-vertex n b*vertex n c*conj (vertex n a))
      (divis : cyclotomic n ℤ ∣ incidencePolynomial n a b c d e) :
      RightAt z (vertex n d) (vertex n (t*e%n)) := by
    let ζ := Complex.exp (2*Real.pi*Complex.I/n)
    have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have conjPrim : IsPrimitiveRoot (ζ^t) n := prim.pow_of_coprime t fixed.1
    have ev : aeval (ζ^t) (incidencePolynomial n a b c d e) = 0 := by
      apply (minpoly.isIntegrallyClosed_dvd_iff (conjPrim.isIntegral hn) _).mpr
      rwa [← cyclotomic_eq_minpoly conjPrim hn]
    have modpow (i : ℕ) : ζ^(i%n) = ζ^i := by
      nth_rw 2 [← Nat.mod_add_div i n]
      rw [pow_add, pow_mul, prim.pow_eq_one, one_pow, mul_one]
    have image (i : ℕ) : (ζ^t)^i = vertex n (t*i%n) := by
      rw [← pow_mul, vertex_pow]
      exact (modpow _).symm
    have inverse {i : ℕ} (hi : i<n) : (ζ^t)^(n-i) = conj (vertex n (t*i%n)) := by
      have unit := vertex_unit n (t*i%n)
      have nz : vertex n (t*i%n) ≠ 0 := by
        intro hh
        rw [hh,zero_mul] at unit
        exact zero_ne_one unit
      apply mul_left_cancel₀ nz
      rw [unit, ← image i, ← pow_add, Nat.add_sub_of_le hi.le, conjPrim.pow_eq_one]
    simp only [incidencePolynomial, forkPolynomial, reverseFork, map_add, map_sub,
      map_mul, map_pow, map_ofNat, aeval_X] at ev
    rw [inverse ha,inverse hb,inverse hc,inverse hd,inverse he,
      image a,image b,image c,image d,image e,fixed.2.1,fixed.2.2.1,
      fixed.2.2.2.1,fixed.2.2.2.2] at ev
    have hbar := congrArg (fun x : ℂ => conj x) hw
    simp only [map_add, map_sub, map_mul, Complex.conj_conj, map_ofNat] at hbar
    rw [← hw, ← hbar] at ev
    apply right_of_trace
    simpa only [map_mul, map_ofNat] using ev

  have small_orbit_of_fork {n a b c d e : ℕ} (hn : 0<n)
      (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) (he : e<n) {z : ℂ}
      (off : vertex n d ≠ z)
      (hw : 2*z=vertex n a+vertex n b+vertex n c-vertex n b*vertex n c*conj (vertex n a))
      (divis : cyclotomic n ℤ ∣ incidencePolynomial n a b c d e)
      (h3 : RightAt z (vertex n d) (vertex n e)) : SmallOrbit n a b c d e := by
    intro u v hu hv
    by_contra! h
    have pu := right_at_conjugate hn ha hb hc hd he hu hw divis
    have pv := right_at_conjugate hn ha hb hc hd he hv hw divis
    exact no_star off (vertex_unit _ _) (vertex_unit _ _) (vertex_unit _ _)
      (vertex_ne he (Nat.mod_lt _ hn) h.1.symm)
      (vertex_ne he (Nat.mod_lt _ hn) h.2.1.symm)
      (vertex_ne (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h.2.2) h3 pu pv

  let geom (m : ℕ) : ℤ[X] := ∑ j ∈ Finset.range m, X^j

  have geom_factor (m : ℕ) : (X-1)*geom m = (X:ℤ[X])^m-1 := by
    rw [mul_comm]
    exact geom_sum_mul (X:ℤ[X]) m

  have geom_one (m : ℕ) : (geom m).eval 1 = (m:ℤ) := by
    simp [geom]

  let leftDifference (n b c j : ℕ) : ℤ[X] :=
    geom b+geom c-geom (b+c+n)-2*geom j

  let rightDifference (n b c j : ℕ) : ℤ[X] :=
    geom n+geom (n-b)+geom (n-c)-geom ((n-b)+(n-c))-2*geom (n-j)

  let dividedTrace (n b c d e : ℕ) : ℤ[X] :=
    leftDifference n b c d * rightDifference n b c e +
    leftDifference n b c e * rightDifference n b c d

  have divided_factor (n b c d e : ℕ) :
      (X-1)^2 * dividedTrace n b c d e = 2*incidencePolynomial n 0 b c d e := by
    have leftF (j : ℕ) : (X-1)*leftDifference n b c j = forkPolynomial n 0 b c - 2*X^j := by
      have big := geom_factor (b+c+n)
      rw [pow_add,pow_add] at big
      simp only [leftDifference,forkPolynomial,pow_zero,Nat.sub_zero]
      linear_combination geom_factor b + geom_factor c - big - 2*geom_factor j
    have rightF (j : ℕ) : (X-1)*rightDifference n b c j = reverseFork n 0 b c - 2*X^(n-j) := by
      have big := geom_factor ((n-b)+(n-c))
      rw [pow_add] at big
      simp only [rightDifference,reverseFork,pow_zero,Nat.sub_zero,mul_one]
      linear_combination geom_factor n + geom_factor (n-b) + geom_factor (n-c) - big - 2*geom_factor (n-j)
    calc
      _ = ((X-1)*leftDifference n b c d)*((X-1)*rightDifference n b c e) +
        ((X-1)*leftDifference n b c e)*((X-1)*rightDifference n b c d) := by
          dsimp only [dividedTrace]; ring
      _ = _ := by
        rw [leftF,rightF,leftF,rightF]
        dsimp only [incidencePolynomial]
        ring

  have divided_one {n b c d e : ℕ} (hd : d≤n) (he : e≤n) :
      (dividedTrace n b c d e).eval 1 = 2*(n:ℤ)^2 - 8*(d:ℤ)*e := by
    simp only [dividedTrace,leftDifference,rightDifference,eval_add,eval_mul,eval_sub,
      eval_ofNat,geom_one,Nat.cast_add,Nat.cast_sub hd,Nat.cast_sub he]
    ring

  /- Nixhound's prime-power endpoint obstruction, obtained here by factoring
  the double zero of the integer incidence polynomial at X = 1. -/
  have prime_power_endpoint {p n b c d e : ℕ} (prime : p.Prime) (large : 3≤p) (k : ℕ)
      (size : n=p^(k+1)) (hd : d<n) (he : e<n)
      (divis : cyclotomic n ℤ ∣ incidencePolynomial n 0 b c d e) : p∣d ∨ p∣e := by
    have big : 1<n := by rw [size]; exact one_lt_pow₀ (by omega) (by omega)
    let ζ := Complex.exp (2*Real.pi*Complex.I/n)
    have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
    have ev : aeval ζ (incidencePolynomial n 0 b c d e) = 0 := by
      apply (minpoly.isIntegrallyClosed_dvd_iff (prim.isIntegral (by omega)) _).mpr
      rwa [← cyclotomic_eq_minpoly prim (by omega)]
    have equality := congrArg (fun P : ℤ[X] => aeval ζ P) (divided_factor n b c d e)
    simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,aeval_X,ev,mul_zero] at equality
    have zero := (mul_eq_zero.mp equality).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr (prim.ne_one big)))
    have divis' : cyclotomic n ℤ ∣ dividedTrace n b c d e := by
      rw [cyclotomic_eq_minpoly prim (by omega)]
      exact minpoly.isIntegrallyClosed_dvd (prim.isIntegral (by omega)) zero
    have atone := map_dvd (evalRingHom (1:ℤ)) divis'
    change (cyclotomic n ℤ).eval 1 ∣ (dividedTrace n b c d e).eval 1 at atone
    rw [divided_one hd.le he.le] at atone
    have : Fact p.Prime := ⟨prime⟩
    rw [show (cyclotomic n ℤ).eval 1 = (p:ℤ) by rw [size,eval_one_cyclotomic_prime_pow]] at atone
    have pn : (p:ℤ) ∣ (n:ℤ) := by
      exact_mod_cast (show p∣n by rw [size,pow_succ]; exact dvd_mul_left _ _)
    have t : (p:ℤ) ∣ 2*(n:ℤ)^2 := dvd_mul_of_dvd_right (dvd_pow pn (by decide : 2≠0)) _
    have tt := dvd_sub t atone
    rw [show 2*(n:ℤ)^2 - (2*(n:ℤ)^2 - 8*(d:ℤ)*e) = 8*(d:ℤ)*e by ring] at tt
    have natural : p ∣ 8*d*e := by exact_mod_cast tt
    have not2 : ¬p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
    have not8 : ¬p∣8 := fun h => not2 (prime.dvd_of_dvd_pow (show p∣2^3 from h))
    rcases prime.dvd_mul.mp natural with pd | pe
    · exact Or.inl ((prime.dvd_mul.mp pd).resolve_left not8)
    · exact Or.inr pe

  /- No disjoint third diameter on a fork of five distinct vertices passes the
  integer cyclotomic test for a row of this order. -/
  let NoFive (n : ℕ) (possible : ℕ → ℕ → Prop) : Prop :=
    ∀ a b c d e : Fin n, a.val=0 → [a,b,c,d,e].Nodup →
      possible d e →
      SmallOrbit n a b c d e → SmallOrbit n a b c e d →
      ¬ cyclotomic n ℤ ∣ incidencePolynomial n a b c d e

  have no_five_prime {p : ℕ} (hp : p.Prime) (hlarge : 3≤p) : NoFive p (fun _ _ => True) := by
    intro a b c d e az distinct _ _ _ divides
    have pos {i : Fin p} (ai : a ≠ i) : (0 : ℕ) < (i : ℕ) := by
      by_contra! hh
      exact ai (Fin.ext (az.trans (by omega)))
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,
      List.nodup_nil,and_true] at distinct
    have dp := pos (i:=d) (by grind)
    have ep := pos (i:=e) (by grind)
    have de := prime_power_endpoint hp hlarge 0 (n:=p) (by simp) d.isLt e.isLt
      (by simpa only [az] using divides)
    rcases de with hd | he
    · exact (Nat.not_le.mpr d.isLt) (Nat.le_of_dvd dp hd)
    · exact (Nat.not_le.mpr e.isLt) (Nat.le_of_dvd ep he)

  have rotate_vertex {n : ℕ} (hn : 0<n) (h i : ℕ) :
      vertex n ((h+i)%n) = vertex n h * vertex n i := by
    let ζ := Complex.exp (2*Real.pi*Complex.I/n)
    have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have modpow (j : ℕ) : ζ^(j%n)=ζ^j := by
      nth_rw 2 [← Nat.mod_add_div j n]
      rw [pow_add,pow_mul,prim.pow_eq_one,one_pow,mul_one]
    simp only [vertex_pow]
    change ζ^((h+i)%n)=ζ^h*ζ^i
    rw [modpow,pow_add]

  have rotate_right (r : ℂ) {z a b : ℂ} (h : RightAt z a b) :
      RightAt (r*z) (r*a) (r*b) := by
    dsimp only [RightAt, Perp] at *
    simp only [← mul_sub, map_mul]
    linear_combination r * conj r * h

  have normalized_fork {n : ℕ} (hn : 0<n) (result : NoFive n (fun _ _ => True))
      {a b c d e : Fin n} (distinct : [a,b,c,d,e].Nodup) {z : ℂ}
      (off : ∀ i < n, vertex n i ≠ z)
      (t1 : RightAt z (vertex n a) (vertex n b)) (t2 : RightAt z (vertex n a) (vertex n c))
      (t3 : RightAt z (vertex n d) (vertex n e)) : False := by
    let h := n-a.val
    let f (i : Fin n) : Fin n := ⟨(h+i.val)%n,Nat.mod_lt _ hn⟩
    let r := vertex n h
    have rnz : r ≠ 0 := by
      intro hr
      have unit := vertex_unit n h
      change r*conj r=1 at unit
      rw [hr,zero_mul] at unit
      exact zero_ne_one unit
    have rot (i : Fin n) : vertex n (f i) = r*vertex n i := rotate_vertex hn h i
    have inj : Function.Injective f := by
      intro i j eq
      have vc : vertex n i = vertex n j := mul_left_cancel₀ rnz
        ((rot i).symm.trans (eq ▸ rot j))
      by_contra ij
      exact vertex_ne i.isLt j.isLt (fun e => ij (Fin.ext e)) vc
    have fzero : (f a).val=0 := by
      simp only [f,h,Nat.sub_add_cancel a.isLt.le,Nat.mod_self]
    have dist : [f a,f b,f c,f d,f e].Nodup := by
      simpa only [List.map_cons,List.map_nil] using distinct.map inj
    have bc : (f b).val≠(f c).val := by
      have neq : f b ≠ f c := by
        simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,
          List.nodup_nil,and_true] at dist
        grind
      exact fun h => neq (Fin.ext h)
    have off' (i : Fin n) : vertex n (f i) ≠ r*z := by
      rw [rot]
      exact fun he => off i i.isLt (mul_left_cancel₀ rnz he)
    have ang {i j : Fin n} (pi : RightAt z (vertex n i) (vertex n j)) :
        RightAt (r*z) (vertex n (f i)) (vertex n (f j)) := by
      rw [rot,rot]
      exact rotate_right r pi
    have t1' := ang t1
    have t2' := ang t2
    have t3' := ang t3
    have divis := divisibility_of_fork hn (f a).isLt (f b).isLt (f c).isLt (f d).isLt
      (f e).isLt (off' a) bc t1' t2' t3'
    have divis' := divisibility_of_fork hn (f a).isLt (f b).isLt (f c).isLt (f e).isLt
      (f d).isLt (off' a) bc t1' t2' (perp_symm t3')
    have hw := projection_formula (off' a) (vertex_ne (f b).isLt (f c).isLt bc)
      (vertex_unit _ _) (vertex_unit _ _) t1' t2'
    exact result (f a) (f b) (f c) (f d) (f e) fzero dist trivial
      (small_orbit_of_fork hn (f a).isLt (f b).isLt (f c).isLt (f d).isLt (f e).isLt
        (off' d) hw divis t3')
      (small_orbit_of_fork hn (f a).isLt (f b).isLt (f c).isLt (f e).isLt (f d).isLt
        (off' e) hw divis' (perp_symm t3')) divis

  intro primePowers mixed n hn hn' p q r hp hp' hq hq' hr hr' hpq hpr hqr rep
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b-Complex.normSq a
  let k := Complex.normSq c-Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  let z : ℂ := ⟨X/D,Y/D⟩
  change D ≠ 0 → OnCircle n p.1 p.2 z → ∃ j<n, z=vertex n j
  intro hd hcircle
  by_contra! off
  have away (i : ℕ) (hi : i<n) : vertex n i ≠ z := (off i hi).symm
  have v5 : NoFive n (fun _ _ => True) := by
    by_cases ex : ∃ p k : ℕ, p.Prime ∧ n = p^(k+1)
    · obtain ⟨p,k,hp,he⟩ := ex
      have oddp : Odd p := by
        by_contra! ev
        have ev' : Even (p^(k+1)) := (Nat.not_odd_iff_even.mp ev).pow_of_ne_zero (by omega)
        exact (Nat.not_odd_iff_even.mpr (he ▸ ev')) hn
      have hlarge : 3≤p := by
        have := hp.two_le
        obtain ⟨j,hj⟩ := oddp
        omega
      rw [he]
      cases k with
      | zero => simpa using no_five_prime hp hlarge
      | succ k =>
        intro a b c d e az dist _ o1 o2 divides
        apply primePowers p k hp oddp a b c d e az dist _ o1 o2 divides
        apply prime_power_endpoint hp hlarge (k+1) rfl d.isLt e.isLt
        simpa only [az] using divides
    · have hm : ∀ p k : ℕ, p.Prime → n ≠ p^(k+1) := by grind
      intro a b c d e az distinct _
      exact mixed n hn hn' hm a b c d e az distinct
  have ea : Equation a z := circle_eq hcircle
  obtain ⟨eb,ec⟩ := other_equations a b c hd ea
  let E (i j : ℕ) := i<n ∧ j<n ∧ RightAt z (vertex n i) (vertex n j)
  have sym {i j} (he : E i j) : E j i := ⟨he.2.1, he.1, perp_symm he.2.2⟩
  have forbid : ∀ i j k l m : ℕ, i ≠ j → i ≠ k → j ≠ k → l ≠ m →
      ¬ SameEdge i j l m → ¬ SameEdge i k l m → E i j → E i k → E l m → False := by
    intro i j k l m ij ik jk lm d1 d2 e1 e2 e3
    obtain ⟨hi,hj,t1⟩ := e1
    obtain ⟨_,hk,t2⟩ := e2
    obtain ⟨hl,hm,t3⟩ := e3
    have distinct := distinct_fork hn away hi hj hk hl hm ij ik jk lm d1 d2 t1 t2 t3
    have lift : ([⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩,⟨m,hm⟩] : List (Fin n)).Nodup := by
      simpa [Fin.ext_iff] using distinct
    exact normalized_fork (by omega) v5 lift away t1 t2 t3
  have different {p q : ℕ × ℕ} (hp : p.1<p.2) (hq : q.1<q.2) (hne : p≠q) :
      ¬ SameEdge p.1 p.2 q.1 q.2 := by
    rintro (h|h)
    · exact hne (Prod.ext h.1 h.2)
    · omega
  exact fork_cases sym forbid hp.ne hq.ne hr.ne (different hp hq hpq)
    (different hp hr hpr) (different hq hr hqr)
    ⟨hp.trans hp',hp',right_of_equation ea⟩
    ⟨hq.trans hq',hq',right_of_equation eb⟩
    ⟨hr.trans hr',hr',right_of_equation ec⟩ rep

end OMA.R_oeis_a358783_R1_H2_R1
