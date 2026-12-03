import OMAReductions.R_oeis_a252668_R1

namespace OMA.R_oeis_a252668_R1_H1_R1

open OMA.S_oeis_a252668

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 407 → ∃ k : ℕ, pr n ∣ s k
def H2 : Prop := ∀ n : ℕ, 408 ≤ n → n ≤ 602 → ∃ k : ℕ, pr n ∣ s k
def H3 : Prop := ∀ n : ℕ, 603 ≤ n → n ≤ 760 → ∃ k : ℕ, pr n ∣ s k
def H4 : Prop := ∀ n : ℕ, 761 ≤ n → n ≤ 900 → ∃ k : ℕ, pr n ∣ s k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a252668_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases h : n ≤ 407
  · exact h1 n hlo h
  by_cases h' : n ≤ 602
  · exact h2 n (by omega) h'
  by_cases h'' : n ≤ 760
  · exact h3 n (by omega) h''
  exact h4 n (by omega) hhi

end OMA.R_oeis_a252668_R1_H1_R1
