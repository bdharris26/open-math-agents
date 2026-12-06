import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1
import Mathlib

/-! Separate the overlapping odd triples of Antihydra into three streams.
The reduction of @Alewawa identifies a triple by residue one modulo eight.
The earlier sibling checks a finite prefix and isolates endpoints of odd runs.
Here all three streams use the same three-step map. Only two checkpoints per
dyadic scale are needed for each seed. The finite moment and deviation bound
count all starting residues; the three hypotheses are specific to the actual
orbit. The original dynamical problem is due to mxdys and Rachel Hunter. -/

namespace AntihydraStreams
open Finset

/-- The three-step map sends each residue class modulo eight affinely onto
one residue class modulo 27. -/
theorem triple_shift (x q : ℕ) :
    (fun y : ℕ => 3*y/2)^[3] (x+8*q) = (fun y : ℕ => 3*y/2)^[3] x + 27*q := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  have shift (a t : ℕ) : 3*(a+2*t)/2=3*a/2+3*t := by
    rw [show 3*(a+2*t)=3*a+2*(3*t) by ring,Nat.add_mul_div_left _ _ (by decide)]
  rw [show 8*q=2*(4*q) by ring,shift,show 3*(4*q)=2*(6*q) by ring,shift,
    show 3*(6*q)=2*(9*q) by ring,shift]
  ring

private theorem split_sum (g : ℕ → ℕ) (M : ℕ) :
    ∑ x ∈ range (M*8), g x = ∑ r ∈ range 8, ∑ t ∈ range M, g (r+8*t) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm,Nat.add_comm]
    ac_rfl

private theorem permutation_sum (m c : ℕ) (g : ℕ → ℕ)
    (period : ∀ x t, g (x+8^m*t)=g x) :
    ∑ t ∈ range (8^m), g (c+27*t) = ∑ t ∈ range (8^m), g t := by
  let M := 8^m
  have pos : 0<M := by dsimp [M]; positivity
  let f (x : Fin M) : Fin M := ⟨(c+27*x.val)%M,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro x y eq
    have h : c+27*x.val ≡ c+27*y.val [MOD M] := congrArg Fin.val eq
    have cop : Nat.Coprime M 27 := Nat.Coprime.pow_left m (by decide)
    have z := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using z
  let E := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have per (x : ℕ) : g x = g (x%M) := by
    rw [←period (x%M) (x/M),Nat.mod_add_div]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  calc
    (∑ t : Fin M, g (c+27*t.val)) = ∑ t : Fin M, g ((E t).val) :=
      Finset.sum_congr rfl fun t _ => per _
    _ = ∑ t : Fin M, g t.val := E.sum_comp (fun t => g t.val)

/-- A finite weighted moment of the eight-symbol itinerary. This identity
counts all starting residues exactly and does not assume independence in a
particular infinite orbit. -/
theorem word_moment (F : ℕ → ℕ) (u v : ℕ) (W : ℕ → ℕ → ℕ)
    (affine : ∀ x t, F (x+8*t)=F x+27*t)
    (initial : ∀ x, W 0 x=1)
    (step : ∀ n x, W (n+1) x=(if x%8=1 then v else u)*W n (F x)) (m : ℕ) :
    ∑ x ∈ range (8^m), W m x = (7*u+v)^m := by
  have period (n : ℕ) (x t : ℕ) : W n (x+8^n*t)=W n x := by
    induction n generalizing x t with
    | zero => simp [initial]
    | succ n ih =>
      rw [show 8^(n+1)*t=8*(8^n*t) by ring,step,step,affine,Nat.add_mul_mod_self_left]
      rw [show 27*(8^n*t)=8^n*(27*t) by ring,ih]
  induction m with
  | zero => simp [initial]
  | succ m ih =>
    rw [pow_succ,split_sum]
    have one (r : ℕ) : (∑ t ∈ range (8^m), W (m+1) (r+8*t)) =
        (if r%8=1 then v else u)*(7*u+v)^m := by
      simp_rw [step,Nat.add_mul_mod_self_left,affine]
      rw [←Finset.mul_sum,permutation_sum m (F r) (W m) (period m),ih]
    simp_rw [one]
    rw [←Finset.sum_mul]
    have base : (∑ r ∈ range 8, if r%8=1 then v else u)=7*u+v := by
      simp [Finset.sum_range_succ]; ring
    rw [base,pow_succ,mul_comm]

theorem count_head (F : ℕ → ℕ) (m x : ℕ) :
    (List.range (m+1)).countP (fun j => (F^[j] x)%8==1) =
    (List.range m).countP (fun j => (F^[j] (F x))%8==1) + if x%8=1 then 1 else 0 := by
  simp [List.range_succ_eq_map,List.countP_cons,List.countP_map,Function.comp_def,
    Function.iterate_succ_apply]

/-- Each marked position contributes v and each unmarked position u. -/
theorem weighted_hits (F : ℕ → ℕ) (affine : ∀ x t, F (x+8*t)=F x+27*t)
    (u v m : ℕ) :
    let C (n x : ℕ) := (List.range n).countP (fun i => (F^[i] x)%8==1)
    ∑ x ∈ range (8^m), u^(m-C m x)*v^(C m x) = (7*u+v)^m := by
  let C (n x : ℕ) := (List.range n).countP (fun i => (F^[i] x)%8==1)
  apply word_moment F u v (fun n x => u^(n-C n x)*v^(C n x)) affine
  · intro x; simp [C]
  · intro n x
    have le : C n (F x) ≤ n := by simpa [C] using
      (List.countP_le_length (p:=fun i => (F^[i] (F x))%8==1) (l:=List.range n))
    have hrec : C (n+1) x = C n (F x) + (if x%8=1 then 1 else 0) := count_head _ _ _
    by_cases hit : x%8=1
    · simp only [if_pos hit] at hrec ⊢
      rw [hrec,show n+1-(C n (F x)+1)=n-C n (F x) by omega,pow_succ]; ring
    · simp only [if_neg hit,Nat.add_zero] at hrec ⊢
      rw [hrec,show n+1-C n (F x)=n-C n (F x)+1 by omega,pow_succ]; ring

/-- An exact upper count of residues whose trajectory includes at least h hits. -/
theorem rare_starts (F : ℕ → ℕ) (affine : ∀ x t, F (x+8*t)=F x+27*t)
    (m h : ℕ) :
    let C (x : ℕ) := (List.range m).countP (fun i => (F^[i] x)%8==1)
    2^(m-h)*3^h*((range (8^m)).filter (fun x => h≤C x)).card ≤ 17^m := by
  let C (x : ℕ) := (List.range m).countP (fun i => (F^[i] x)%8==1)
  let S := (range (8^m)).filter (fun x => h≤C x)
  have bound (x : ℕ) (hx : x∈S) : 2^(m-h)*3^h ≤ 2^(m-C x)*3^(C x) := by
    have hlow := (mem_filter.mp hx).2
    have hhi : C x ≤ m := by simpa [C] using
      (List.countP_le_length (p:=fun i => (F^[i] x)%8==1) (l:=List.range m))
    have a : m-h=m-C x+(C x-h) := by omega
    have b : C x=h+(C x-h) := by omega
    have powers : 2^(C x-h)≤3^(C x-h) := Nat.pow_le_pow_left (by decide) _
    calc
      _ = (2^(m-C x)*3^h)*2^(C x-h) := by rw [a,pow_add]; ring
      _ ≤ (2^(m-C x)*3^h)*3^(C x-h) := Nat.mul_le_mul_left _ powers
      _ = _ := by rw [mul_assoc,←pow_add,b.symm]
  calc
    _ = ∑ x ∈ S, 2^(m-h)*3^h := by simp [S,C,Nat.mul_comm]
    _ ≤ ∑ x ∈ S, 2^(m-C x)*3^(C x) := Finset.sum_le_sum bound
    _ ≤ ∑ x ∈ range (8^m), 2^(m-C x)*3^(C x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := weighted_hits F affine 2 3 m

/-- At a threshold of one hit in six, the exceptional fraction is at most
(24137569/25165824)^g for a block of 6g steps. -/
theorem one_in_six (g : ℕ) :
    let F := (fun y : ℕ => 3*y/2)^[3]
    let S := (range (8^(6*g))).filter fun x =>
      g ≤ (List.range (6*g)).countP (fun i => (F^[i] x)%8==1)
    25165824^g*S.card ≤ 24137569^g*8^(6*g) := by
  let F := (fun y : ℕ => 3*y/2)^[3]
  let C (x : ℕ) := (List.range (6*g)).countP (fun i => (F^[i] x)%8==1)
  let S := (range (8^(6*g))).filter fun x => g≤C x
  have b := rare_starts F triple_shift (6*g) g
  change 2^(6*g-g)*3^g*S.card ≤ 17^(6*g) at b
  have left : 25165824^g = 8^(6*g)*(2^(6*g-g)*3^g) := by
    rw [show 6*g-g=5*g by omega,pow_mul,pow_mul,←mul_pow,←mul_pow]
    norm_num
  have right : 24137569^g=17^(6*g) := by rw [pow_mul]; norm_num
  change 25165824^g*S.card ≤ 24137569^g*8^(6*g)
  rw [left,right,mul_assoc,mul_comm (17^(6*g))]
  exact Nat.mul_le_mul_left _ b

theorem sparse_checkpoints (C : ℕ → ℕ) (mono : Monotone C)
    (test : ∀ b ≥ 14, 4*C (3*2^b) ≤ 2*2^b ∧ 4*C (4*2^b) ≤ 3*2^b)
    {m : ℕ} (hm : 32768 ≤ m) : 4*C m ≤ m := by
  let b := m.log2-1
  have nz : m≠0 := by omega
  have l15 : 15 ≤ m.log2 := (Nat.le_log2 nz).mpr hm
  have be : b+1=m.log2 := by dsimp [b]; omega
  have lo := Nat.log2_self_le nz
  have hi : m<2^(m.log2+1) := by
    by_contra! h
    have := (Nat.le_log2 nz).mpr h
    omega
  rw [←be,pow_succ] at lo
  rw [←be,pow_succ,pow_succ] at hi
  have checks := test b (by dsimp [b]; omega)
  by_cases mid : m≤3*2^b
  · have := mono mid; omega
  · have := mono (show m≤4*2^b by omega); omega

end AntihydraStreams

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R2
open AntihydraStreams

private theorem append_count (P : ℕ → Bool) (m : ℕ) :
    (List.range (m+1)).countP P = (List.range m).countP P + if P m then 1 else 0 := by
  simp [List.range_succ,List.countP_append]

private theorem count_mono (P : ℕ → Bool) : Monotone (fun m => (List.range m).countP P) :=
  monotone_nat_of_le_succ (fun m => by rw [append_count]; omega)

/-- Sparse tests for the stream whose first entry is 8. -/
def H1 : Prop :=
  let F := (fun x : ℕ => 3*x/2)^[3]
  let C (m : ℕ) := (List.range m).countP (fun j => (F^[j] 8)%8==1)
  ∀ b ≥ 14, 4*C (3*2^b) ≤ 2*2^b ∧ 4*C (4*2^b) ≤ 3*2^b

/-- Sparse tests for the stream whose first entry is 12. -/
def H2 : Prop :=
  let F := (fun x : ℕ => 3*x/2)^[3]
  let C (m : ℕ) := (List.range m).countP (fun j => (F^[j] 12)%8==1)
  ∀ b ≥ 14, 4*C (3*2^b) ≤ 2*2^b ∧ 4*C (4*2^b) ≤ 3*2^b

/-- Sparse tests for the stream whose first entry is 18. -/
def H3 : Prop :=
  let F := (fun x : ℕ => 3*x/2)^[3]
  let C (m : ℕ) := (List.range m).countP (fun j => (F^[j] 18)%8==1)
  ∀ b ≥ 14, 4*C (3*2^b) ≤ 2*2^b ∧ 4*C (4*2^b) ≤ 3*2^b

theorem main : H1 → H2 → H3 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1.H2 := by
  intro h8 h12 h18 a h0 ha n hn
  let f := fun x : ℕ => 3*x/2
  let F := f^[3]
  let A (t : ℕ) := (List.range t).countP (fun i => a i%8==1)
  let C (x m : ℕ) := (List.range m).countP (fun j => (F^[j] x)%8==1)
  have a1 : a 1 = 12 := by rw [ha 0,h0]
  have a2 : a 2 = 18 := by rw [ha 1,a1]
  have triple (t : ℕ) : a (t+3)=F (a t) := by
    change a (t+1+1+1)=f (f (f (a t)))
    rw [ha (t+1+1),ha (t+1),ha t]
  have recover (s m : ℕ) : a (3*m+s)=F^[m] (a s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3*(m+1)+s=(3*m+s)+3 by omega,triple,ih,Function.iterate_succ_apply']
  have split3 (m : ℕ) : A (3*m)=C 8 m+C 12 m+C 18 m := by
    induction m with
    | zero => simp [A,C]
    | succ m ih =>
      have b0 := recover 0 m
      have b1 := recover 1 m
      have b2 := recover 2 m
      simp only [Nat.add_zero,h0] at b0
      rw [a1] at b1
      rw [a2] at b2
      change (List.range (3*(m+1))).countP _ = _+_+_
      rw [show 3*(m+1)=3*m+1+1+1 by omega,append_count,append_count,append_count]
      change A (3*m)+_+_+_ = _+_+_
      rw [ih,b0,b1,b2]
      dsimp only [C]
      rw [append_count _ m,append_count _ m,append_count _ m]
      omega
  let m := n/3
  have ml : 32768 ≤ m := by dsimp [m]; omega
  have test8 := sparse_checkpoints (C 8) (count_mono _) h8 ml
  have test12 := sparse_checkpoints (C 12) (count_mono _) h12 ml
  have test18 := sparse_checkpoints (C 18) (count_mono _) h18 ml
  have cap : A (n-2) ≤ A (3*m) := count_mono _ (by dsimp [m]; omega)
  change 4*A (n-2)≤n
  rw [split3] at cap
  have endcap : 3*m≤n := by dsimp [m]; omega
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H2_R2
