import OMAReductions.R_mo_65487_R2

-- Prime-power case of the geometric-sum argument in the reduction by @MBimrose.
open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_65487_R2.H1 := by
  intro s hs hc he
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hm : p ∈ s.primeFactors := by simp [hp]
  obtain ⟨hpp, hpd, hs0⟩ := Nat.mem_primeFactors.mp hm
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    by_contra! h
    have htwo : p = 2 := by omega
    rw [htwo] at hpd
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := hpd
    omega
  have heq : s = p ^ s.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hs0
    intro q hq hqd
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqd, hs0⟩
    simpa [hp] using hmem
  rw [heq, ← pow_mul, sigma_one_apply_prime_pow hpp] at he
  let k := s.primeFactorsList.length * 2
  change 2 * (∑ i ∈ Finset.range (k + 1), p ^ i) = 3 * (p ^ k + 1) at he
  have addition : p - 1 + 1 = p := by omega
  have geom := geom_sum_mul_add (p - 1) (k + 1)
  rw [addition, pow_succ] at geom
  have weighted := congrArg (fun n : ℕ => n * (p - 1)) he
  have coeff : 2 * p ≤ 3 * (p - 1) := by omega
  have coeff' := Nat.mul_le_mul_right (p ^ k) coeff
  have positive : 0 < 3 * (p - 1) := by omega
  nlinarith only [geom, weighted, coeff', positive]
