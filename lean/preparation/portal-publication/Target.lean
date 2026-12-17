import Mathlib

/-- The complement of the additive submonoid in the nonnegative integers. -/
def serradillaGaps (S : AddSubmonoid ℕ) : Set ℕ :=
  {n | n ∉ S}

/-- The gaps strictly larger than the cutoff gap. -/
def serradillaLargerGaps (S : AddSubmonoid ℕ) (f : ℕ) : Set ℕ :=
  {n | f < n ∧ n ∈ serradillaGaps S}

/-- A gap has rank k in decreasing order if exactly k minus one gaps are larger. -/
def serradillaIsKthGap (S : AddSubmonoid ℕ) (k f : ℕ) : Prop :=
  f ∈ serradillaGaps S ∧ (serradillaLargerGaps S f).ncard + 1 = k

/-- On the natural domain, the multiplicity satisfies m + k ≤ g + 1. -/
def serradillaNaturalDomain (g k : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  1 ≤ k ∧ k ≤ g ∧
    ∃ m : ℕ, IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m ∧ m + k ≤ g + 1

/-- Type (A) fails when twice the k-th gap is among the preceding gaps. -/
def serradillaFailAEligible (g k : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  ((serradillaGaps S).Finite ∧ (serradillaGaps S).ncard = g) ∧
    serradillaNaturalDomain g k S ∧
    ∃ f : ℕ, serradillaIsKthGap S k f ∧ 2 * f ∈ serradillaLargerGaps S f

/-- The number of genus g numerical semigroups on the natural domain with a type (A) failure. -/
noncomputable def serradillaFailACount (g k : ℕ) : ℕ :=
  Set.ncard {S : AddSubmonoid ℕ | serradillaFailAEligible g k S}

/-- A polynomial upper bound answering Question 8.2, second clause, in arXiv:2612.26281v1. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ g : ℕ,
    serradillaFailACount g k ≤
      (2 * g) * Finset.sum (Finset.range (k - 1)) (fun j => (2 * g).choose j * 2 ^ j)
