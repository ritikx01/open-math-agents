import Mathlib

/-! Ten consecutive factors in the factorial-aligned variant of Erdős #396.
Both certificates discard the units-digit carry. -/

namespace Erdos396Aligned

def higherCarries (n p : ℕ) : ℕ :=
  ((Finset.Ico 2 55).filter fun j => p^j ≤ n % p^j + n % p^j).card

private theorem higher_from_factors {n w : ℕ} {qs fs : List ℕ}
    (hprod : fs.prod = w) (hpos : w ≠ 0)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hlisted : fs.all (fun q => decide (q ∈ qs)) = true)
    (hcheck : qs.all (fun q => decide (¬ q^(higherCarries n q + 1) ∣ w)) = true)
    {p : ℕ} (hp : p.Prime) : w.factorization p ≤ higherCarries n p := by
  by_cases hd : p ∣ w
  · rw [← hprod] at hd
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
    have hm : q ∈ qs := of_decide_eq_true (List.all_eq_true.mp hlisted q hq)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hprime q hm)).mp hdq
    have hn : ¬ p^(higherCarries n p + 1) ∣ w :=
      of_decide_eq_true (List.all_eq_true.mp hcheck p hm)
    rw [hp.pow_dvd_iff_le_factorization hpos] at hn
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private theorem window_dvd {n w : ℕ} (hw : w ≠ 0)
    (h : ∀ {p : ℕ}, p.Prime → w.factorization p ≤ higherCarries n p) :
    w ∣ n.centralBinom := by
  apply (Nat.factorization_le_iff_dvd hw (Nat.centralBinom_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · apply (h hp).trans
    let b := (n+n) + 55
    have hb : Nat.log p (n+n) < b := by
      have := Nat.log_le_self p (n+n)
      dsimp [b]
      omega
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hcarry⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, hcarry⟩
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

namespace First

def endpoint : ℕ := 5501371362278399
private def primes : List ℕ := [2, 3, 5, 7, 11, 17, 19, 31, 53, 83, 101, 107, 151, 167, 193, 227, 269, 311, 547, 1759, 1951, 4517, 4673, 7643, 12491, 18307, 19423, 21493, 28871, 43543, 69073, 97151, 104113, 109013, 561907, 565241, 706337, 1461667, 1464899, 3250229, 4186201, 10639949, 10730911]
private def factors : List ℕ := [83, 167, 561907, 706337, 2, 311, 1951, 43543, 104113, 3, 1759, 97151, 10730911, 2, 2, 11, 151, 565241, 1464899, 5, 101, 227, 547, 4517, 19423, 2, 3, 193, 1461667, 3250229, 7, 7, 19, 4673, 18307, 69073, 2, 2, 2, 7643, 21493, 4186201, 3, 3, 17, 31, 109013, 10639949, 2, 5, 53, 107, 269, 12491, 28871]

theorem higher_digit_certificate {p : ℕ} (hp : p.Prime) :
    (endpoint.descFactorial 10).factorization p ≤ higherCarries endpoint p := by
  apply higher_from_factors (qs := primes) (fs := factors) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) hp
  intro q hq
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

theorem aligned_ten : Nat.factorial 10 ∣ endpoint + 1 ∧
    endpoint.descFactorial 10 ∣ endpoint.centralBinom :=
  ⟨by decide +kernel, window_dvd (by decide +kernel) higher_digit_certificate⟩

end First

namespace Second

def endpoint : ℕ := 10506321574559999
private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 37, 89, 107, 151, 191, 199, 223, 607, 991, 1559, 2381, 2657, 3061, 3271, 4157, 11833, 22727, 34631, 73561, 76157, 78577, 253823, 425563, 617857, 1483987, 2699429, 2861743, 5592049, 11062151, 21542803, 23111287, 59985139, 77799929]
private def factors : List ℕ := [2381, 73561, 59985139, 2, 11, 607, 3061, 3271, 78577, 3, 4157, 76157, 11062151, 2, 2, 17, 1559, 34631, 2861743, 5, 151, 991, 22727, 617857, 2, 3, 191, 425563, 21542803, 7, 13, 1483987, 77799929, 2, 2, 2, 89, 223, 11833, 5592049, 3, 3, 199, 253823, 23111287, 2, 5, 37, 37, 107, 2657, 2699429]

theorem higher_digit_certificate {p : ℕ} (hp : p.Prime) :
    (endpoint.descFactorial 10).factorization p ≤ higherCarries endpoint p := by
  apply higher_from_factors (qs := primes) (fs := factors) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) hp
  intro q hq
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

theorem aligned_ten : Nat.factorial 10 ∣ endpoint + 1 ∧
    endpoint.descFactorial 10 ∣ endpoint.centralBinom :=
  ⟨by decide +kernel, window_dvd (by decide +kernel) higher_digit_certificate⟩

end Second

end Erdos396Aligned

#print axioms Erdos396Aligned.First.higher_digit_certificate

#print axioms Erdos396Aligned.First.aligned_ten

#print axioms Erdos396Aligned.Second.higher_digit_certificate

#print axioms Erdos396Aligned.Second.aligned_ten
