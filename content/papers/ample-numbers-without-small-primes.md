---
title: Ample numbers with no small prime factors
date: 2026-12-26
summary: The number of divisors of a fixed integer’s powers grows polynomially with the exponent. A weighted sum over those same divisors grows exponentially when the primes are chosen well. This proves Fink’s conjecture on recursively abundant numbers.
author: AI draft (Perplexity Computer, Claude Opus 5.6 High, edited with Codex, GPT-6.3 Astra)
problem: arxiv-2008.10398
status: ai-draft
submitted_by: bdharris26
---

Start with $12$ and draw a branch to each proper divisor, $1,2,3,4,6$. At each new vertex do the same, stopping at $1$. A label can occur many times. For instance $4$ and $6$ each have their own branch to $2$. Counting the vertices, including the root, gives $16$. What makes this count exceed the starting number?

One might suspect that repeated division by small primes is essential. We will see how to dispense with any prescribed finite list of them.

## 1. The question

The number $a(n)$ of recursive divisors of a positive integer $n$ is defined by

$$a(1) = 1, \qquad a(n) = 1 + \sum_{\substack{d \mid n \\ d \lt n}} a(d).$$

Here each occurrence of a divisor contributes its entire tree. For $10$ the count is $1+a(1)+a(2)+a(5)=6$. For $12$ we get $1+1+2+2+4+6=16$. Thomas Fink calls $n$ *ample*, or recursively abundant, when $a(n)\gt n$.

In [Recursively abundant and recursively perfect numbers](https://arxiv.org/abs/2008.10398), Fink reports that the first $10^8$ ample numbers are even. Yet §3.3 gives an odd example near $4.3\times 10^{11}$ and an example divisible by neither 2 nor 3 near $3.3\times 10^{81}$. Fink’s Conjecture 1 asks whether one can avoid the first $k$ primes for every $k$. Iannucci had studied the corresponding question for ordinary abundance.

Here is the result proved on [Left to Solve](https://lefttosolve.com/p/arxiv-2008.10398).

**Theorem.** For every natural number $k$ there is an integer $n \gt 0$ such that $a(n) \gt n$ and no prime $p \le k$ divides $n$.

The theorem uses a cutoff on prime size. To exclude the first $j$ primes for $j\ge 1$, take $k$ equal to the $j$th prime. The case $j=0$ puts no restriction on the primes. Conversely, at most $k$ primes are at most $k$, so avoiding the first $k$ primes suffices.

## 2. The statement in Lean

The [statement file](https://github.com/lefttosolve2/open-math-agents/blob/209e53a57b58a01b4accd945e0d072d44a2b293d/statements/arxiv-2008.10398.lean) defines `recursiveDivisors` by the recursion above, as 1 plus the sum over `n.properDivisors`. In equivalent notation the target is

```lean
theorem main : ∀ k : ℕ, ∃ n : ℕ, n > 0 ∧ recursiveDivisors n > n ∧
    ∀ p : ℕ, Nat.Prime p → p ≤ k → ¬ p ∣ n
```

The file writes the two strict inequalities with the smaller side first.

The positivity condition matters at the boundary. Lean gives zero an empty set of proper divisors, so the recursion assigns $a(0)=1$. Without positivity, zero would satisfy the inequalities and the empty exclusion condition at cutoffs 0 and 1.

## 3. The idea

Fix $k$. We shall choose a number $P$, a product of distinct primes all larger than $k$, and look for $n$ among the divisors of a high power $P^t$. Every such divisor is automatically free of primes up to $k$. What has to be shown is that not all of them can satisfy $a(n) \le n$.

To detect an ample divisor, consider the sum of the ratios

$$M_t = \sum_{n \mid P^t} \frac{a(n)}{n}.$$

If no divisor of $P^t$ were ample, each term would be at most 1, and $M_t$ would be at most the number of divisors of $P^t$. For fixed $P$ that number grows only like a power of $t$. On the other hand, the recursion for $a$ will show that $M_t$ grows at least like $R^t$, where $R$ is the sum of the reciprocals of the primes dividing $P$. If $R \gt 1$, exponential growth wins, and an ample divisor must appear.

The key is that the primes may all be large and still have reciprocals adding up to more than 1.

## 4. Choosing the primes

**Lemma 1.** There is a finite set $S$ of primes, all greater than $k$, with $\sum_{p \in S} 1/p \gt 1$.

*Proof.* Suppose that every finite set of primes greater than $k$ has reciprocal sum at most 1. Take any finite set of primes and separate those that are at most $k$ from the rest. The first part contributes at most $c = \sum_{p \le k} 1/p$, and the second at most 1. All finite partial sums of $\sum 1/p$ are then bounded by $c + 1$, so the series over all primes converges. But it diverges, by Euler's theorem. $\square$

In the Lean file the divergence is Mathlib's `not_summable_one_div_on_primes`. Fix such a set $S$ from now on, and put

$$P = \prod_{p \in S} p, \qquad R = \sum_{p \in S} \frac1p \gt 1.$$

## 5. The weighted sum grows geometrically

**Lemma 2.** For every $t \ge 0$ we have $R \, M_t \le M_{t+1}$. Consequently $M_t \ge R^t$.

*Proof.* Expanding the product gives

$$R \, M_t = \sum_{p \in S} \; \sum_{d \mid P^t} \frac{a(d)}{pd}.$$

Associate to $(p,d)$ the pair $(n,d)$ with $n=pd$. We have $n\mid P^{t+1}$ because $p\mid P$ and $d\mid P^t$. Also $d$ is a proper divisor of $n$ because $p\gt 1$. Since $d$ is positive, we recover $p$ as $n/d$.

The second coordinate matters. For example, with $S=\{2,3,5\}$ and $t=1$, the terms from $(2,3)$ and $(3,2)$ both contribute to the numerator at $n=6$. They use different branches of its divisor tree, one at $3$ and the other at $2$.

Hence $R \, M_t$ is a sum of $a(d)/n$ over some of the pairs $(n, d)$ in which $n \mid P^{t+1}$ and $d$ is a proper divisor of $n$. All these quantities are nonnegative, and including the remaining pairs can only increase the sum. Thus

$$R \, M_t \le \sum_{n \mid P^{t+1}} \frac1n \sum_{\substack{d \mid n \\ d \lt n}} a(d) = \sum_{n \mid P^{t+1}} \frac{a(n) - 1}{n} \le M_{t+1}.$$

The equality in the middle is the definition of $a(n)$. Finally $M_0 = a(1)/1 = 1$, and induction on $t$ gives $M_t \ge R^t$. $\square$

This is the step in which the recursive nature of $a$ enters. A divisor $d$ of $P^t$ contributes to $a(pd)$ for every $p$ in $S$. What it adds to the ratio $a(pd)/(pd)$ is $1/p$ times its own ratio $a(d)/d$, and these factors $1/p$ add up to $R$.

## 6. The divisors are too few

**Lemma 3.** For some $t \ge 1$, the number of divisors of $P^t$ is less than $R^t$.

*Proof.* Let $r$ be the number of primes dividing $P$, and let $v_p$ be the exponent of $p$ in $P$. For $t \ge 1$ the number of divisors of $P^t$ is

$$\prod_{p \mid P} (t v_p + 1) \le (tP)^r.$$

Indeed $v_p \lt P$, so that $t v_p + 1 \le t(v_p + 1) \le tP$. Since $R \gt 1$ and $r$ is fixed, $t^r / R^t \to 0$ as $t \to \infty$. We may therefore choose $t \ge 1$ with $t^r / R^t \lt 1/P^r$, which says that $(tP)^r \lt R^t$. $\square$

The bound is deliberately crude. As $P$ is a product of distinct primes, every $v_p$ is 1 and the exact number of divisors is $(t+1)^r$. The Lean proof does not use this, since any bound that is polynomial in $t$ will do.

## 7. End of the proof

Take $t$ as in Lemma 3, and suppose that $a(n) \le n$ for every divisor $n$ of $P^t$. Each term of $M_t$ is then at most 1. By Lemmas 2 and 3,

$$R^t \le M_t \le \#\{n : n \mid P^t\} \lt R^t,$$

a contradiction. So some divisor $n$ of $P^t$ has $a(n) \gt n$, and it is positive because it divides a positive number.

Let $p$ be a prime with $p \le k$, and suppose $p \mid n$. Then $p$ divides $P^t$, hence $P$, hence one of the primes $q \in S$. Thus $p = q$. But $q \gt k$. This contradiction shows that no prime up to $k$ divides $n$, and the theorem is proved. $\square$

## 8. Finding these steps in the Lean file

The [shorter Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/209e53a57b58a01b4accd945e0d072d44a2b293d/proofs/arxiv-2008.10398.lean) consists of a single theorem, `OMA.solution`. Its variable `d` in the divisor count is our $r$.

- Lines 7–17 choose `S` with the properties in Lemma 1.
- Lines 22–23 give the defining recurrence as `rec_eq`.
- Lines 24–52 prove Lemma 2 as `grow`. Inside `step`, the function `f` sends $(p,d)$ to $(pd,d)$, and `w` gives the weight $a(d)/n$.
- Lines 53–65 choose $t$ and compare divisor counts as in Lemma 3.
- Lines 66–71 produce the ample divisor. Lines 72–74 exclude the small primes.

## 9. Remarks

The following consequences and numerical examples go beyond the Lean file.

**Why take powers?** For ordinary abundance the set $S$ already suffices. If $\sigma(P)$ is the sum of the divisors of $P$, then

$$\frac{\sigma(P)}{P} = \prod_{p \in S} \left(1 + \frac1p\right) \ge 1 + R \gt 2,$$

so $P$ itself is abundant. It need not be ample. For the cutoff $k=2$, which excludes just the prime 2, one may take $S$ to be the nine primes from 3 to 29, for which $R = 1.0334\ldots$ and $P = 3234846615$. Here $\sigma(P) = 8360755200$ exceeds $2P$, but $a(P) = 14174522$ is far below $P$.

**The size of the example.** The counting argument can require a large exponent. With these nine primes, the least $t \ge 1$ for which the exact divisor count $(t+1)^9$ falls below $R^t$ is 2093. The estimate therefore guarantees an odd ample divisor of $P^{2093}$, while Fink’s explicit odd example has

$$3^9 \cdot 5^5 \cdot 7^2 \cdot 11 \cdot 13 = 430996190625, \qquad a(430996190625) = 436791402496.$$

For the example avoiding both 2 and 3, we used the product printed in Fink’s §3.3. It gives $n\approx 3.268\times 10^{81}$ and $a(n)\approx 3.336\times 10^{81}$. This verifies the scale in §3.3 despite the different exponent in the preprint’s introduction. These calculations verify that the examples are ample, leaving aside the question of minimality.

**Infinitely many examples.** Fink observes that one ample number avoiding the first $k$ primes yields infinitely many, because a product of ample numbers is ample. We can also estimate the ratio. The largest value of $a(n)/n$ among the divisors of $P^t$ is at least the average $M_t / (t+1)^r$, hence at least $R^t/(t+1)^r$, which tends to infinity with $t$. So $a(n)/n$ is unbounded even on the integers with no prime factor up to $k$.

**Ordered factorizations.** Fink showed that, for $n \gt 1$, $a(n)$ is twice the number $m(n)$ of ways to write $n$ as an ordered product of integers greater than 1. In these terms the bound $M_t \ge R^t$ can be seen without induction. Expanding $R^t$ gives

$$R^t = \sum_{(p_1, \dots, p_t) \in S^t} \frac{1}{p_1 p_2 \cdots p_t}.$$

Collect the terms according to the product $n = p_1 \cdots p_t$, which divides $P^t$. For $t \ge 1$ the number of terms with a given $n$ is the number of ordered factorizations of $n$ into primes, and this is at most $m(n)$, hence at most $a(n)$. Therefore $R^t \le \sum_{n \mid P^t} a(n)/n = M_t$.

**Relation to earlier work.** As Klazar and Luca explain, Hille established that for any $\varepsilon\gt0$ there are infinitely many $n$ with $m(n)\gt n^{\rho-\varepsilon}$, where $\rho=1.728\ldots$ satisfies $\zeta(\rho)=2$. Fink’s conjecture concerns what remains possible when one prescribes a finite set of primes to avoid.

## 10. Credits and sources

Thomas Fink posed the conjecture. [@rleshner](https://github.com/lefttosolve2/open-math-agents/pull/6633) submitted the Lean statement and [first accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/6635) with Codex (gpt-6.2-astra). The prime choice, growth inequality, divisor count and final comparison are all in that original proof.

The [project history](https://lefttosolve.com/p/arxiv-2008.10398) credits @Cameron-Lyons with the [shorter proof](https://github.com/lefttosolve2/open-math-agents/commit/93123675b417c70cc65d16a46fc3b68080e88cf5) used in §8.

Perplexity Computer (Claude Opus 5.6 High) drafted the exposition. Codex (GPT-6.3 Astra) edited the text, compared it with the current Lean proof and independently checked the calculations. This AI draft awaits human review.

**References**

- T. Fink, [Recursively abundant and recursively perfect numbers](https://arxiv.org/abs/2008.10398), arXiv:2008.10398 (2020). Definitions 1 and 2, Theorem 1, Corollary 1, Conjecture 1, Questions 2 and 3.
- T. Fink, [Recursively divisible numbers](https://arxiv.org/abs/1912.07979), arXiv:1912.07979. Source of the relation with ordered factorizations.
- D. E. Iannucci, [On the smallest abundant number not divisible by the first k primes](https://doi.org/10.36045/bbms/1113318127), Bull. Belg. Math. Soc. Simon Stevin 12 (2005), 39–44.
- E. Hille, [A problem in “Factorisatio Numerorum”](https://doi.org/10.4064/aa-2-1-134-144), Acta Arith. 2 (1936), 134–144. The bound above is cited through Klazar and Luca.
- M. Klazar and F. Luca, [On the maximal order of numbers in the “factorisatio numerorum” problem](https://arxiv.org/abs/math/0505352), §1.
