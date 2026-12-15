module

public import Defect

/-! # Bounds, equality cases and inverse counts for A381803 -/

@[expose] public section

set_option Elab.async false

namespace A381803

/-- Sharp global quadratic bound, with the full boundary classification. -/
theorem quadratic (n : ℕ) (hn : 0 < n) (hs : ¬Squarefree n) :
    let x := D n + 2
    n ≤ 2 * x ^ 2 ∧ (n = 2 * x ^ 2 ↔ Double n) ∧
    (x ^ 2 ≤ n ↔ PrimeSquare n ∨ Double n ∨ n = 12) ∧
    (n = x ^ 2 ↔ PrimeSquare n) ∧ (x ^ 2 < n ↔ n = 12 ∨ Double n) := by
  have h := repeated.mpr ⟨hn, hs⟩
  dsimp only
  rw [pow_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [count]; exact Spectrum.envelope h
  · rw [count, doubleRay]; exact Spectrum.equality_iff h
  · rw [square, double]; exact Arithmetic.allSquare (ns.mpr ⟨hn, hs⟩) (counted n)
  · rw [count]
    exact (Spectrum.square_iff h).trans (by simp only [Spectrum.IsSquare, PrimeSquare,
      primeSpectrum, Spectrum.sq, pow_two])
  · rw [count, doubleRay]; exact Spectrum.excess_iff h

/-- The first open gap below the square, including the endpoint at 75. -/
theorem gap (n : ℕ) (hn : 0 < n) (hs : ¬Squarefree n) (h : n < (D n + 2) ^ 2) :
    27 * n ≤ 25 * (D n + 2) ^ 2 ∧ (27 * n = 25 * (D n + 2) ^ 2 ↔ n = 75) := by
  rw [pow_two, countPos hn] at h ⊢
  exact Arithmetic.a381803_all_gap (ns.mpr ⟨hn, hs⟩) h

/-- The upper band starts at 3/4. The open interval (5/9, 3/4) is empty. -/
theorem bands (n : ℕ) (hn : 0 < n) (hs : ¬Squarefree n) :
    let x := D n + 2
    (3 * x ^ 2 ≤ 4 * n ↔ PrimeSquare n ∨ Double n ∨ Triple n ∨ n = 54 ∨ n = 8 ∨ n = 12) ∧
    (4 * n < 3 * x ^ 2 → 9 * n ≤ 5 * x ^ 2 ∧ (9 * n = 5 * x ^ 2 ↔ n = 20 ∨ n = 45)) := by
  dsimp only
  rw [square, double, triple, pow_two]
  have S := ns.mpr ⟨hn, hs⟩
  rcases Nat.lt_or_ge 12 n with lo | hi
  · have h := Arithmetic.bandSummary S lo (counted n)
    simp only [show n ≠ 8 by omega, show n ≠ 12 by omega, or_false]
    exact h
  · have high : 3 * ((D n + 2) * (D n + 2)) ≤ 4 * n := by
      rcases Arithmetic.smallSplit S hi with h | rfl | rfl
      · exact Arithmetic.leadingHigh (.inl h) (counted n)
      · rw [Arithmetic.defectUnique (counted _) Arithmetic.point8.2]; decide
      · rw [Arithmetic.defectUnique (counted _) Arithmetic.point12]; decide
    refine ⟨⟨fun _ => ?_, fun _ => high⟩, fun lt => (Nat.not_lt_of_ge high lt).elim⟩
    rcases Arithmetic.smallSplit S hi with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr h)))

/-- The two sharp quadratic bounds on the residual domain. -/
theorem residual_quadratic (n : ℕ) (h : R n) :
    let x := D n + 2
    9 * n ≤ 8 * x ^ 2 ∧ (9 * n = 8 * x ^ 2 ↔ n = 8) ∧
    (n ≠ 8 → 32 * n ≤ 27 * x ^ 2 ∧ (32 * n = 27 * x ^ 2 ↔ n = 54)) := by
  dsimp only
  rw [pow_two]
  exact Arithmetic.allResidualBand (residual.mp h) (counted n)

/-- The equality family is also the entire residual part of the outer cone. -/
theorem cubic (n : ℕ) (h : R n) :
    n ^ 2 ≤ 4 * (D n + 3) ^ 3 ∧
    (n ^ 2 = 4 * (D n + 3) ^ 3 ↔ DoubleCube n) ∧
    (4 * (D n + 2) ^ 3 ≤ n ^ 2 ↔ DoubleCube n) := by
  rw [countPos h.1, cubeLeft, cubeLeft, pow_two, doubleCube]
  exact Arithmetic.a381803_cubic (residual.mp h)

/-- After removing the double cubes, the sharp improved bound has one exception. -/
theorem second_cubic (n : ℕ) (h : RStar n) (he : n ≠ 162) :
    8 * n ^ 2 ≤ 9 * (D n + 4) ^ 3 ∧
    (8 * n ^ 2 = 9 * (D n + 4) ^ 3 ↔ TripleCube n) := by
  rw [pow_two, cubeLeft, tripleCube]
  exact Arithmetic.secondBound (revised.mp h) he (counted n)

/-- The exceptional value forces the optimal uniform shift up to six. -/
theorem uniform_shift (c : ℕ) :
    (∀ n, RStar n → 8 * n ^ 2 ≤ 9 * (D n + c) ^ 3) ↔ 6 ≤ c := by
  rw [← Arithmetic.a381803_shift]
  refine forall_congr' fun n => ?_
  rw [← revised]
  exact forall_congr' fun h => by rw [countPos h.1.1, pow_two, cubeLeft]

/-- Concrete sharpness checks, including the exceptional value and the next equality. -/
theorem endpoints :
    (¬Squarefree 18 ∧ D 18 = 1) ∧ (¬Squarefree 75 ∧ D 75 = 7) ∧
    D 12 = 1 ∧ D 20 = 4 ∧ D 45 = 7 ∧
    (R 8 ∧ D 8 = 1) ∧ (R 54 ∧ D 54 = 6) ∧ (RStar 162 ∧ D 162 = 23) ∧
    (RStar 375 ∧ D 375 = 46) := by
  exact ⟨⟨(repeated.mp Spectrum.attained.1).2, (count 18).trans Spectrum.eighteen⟩,
    ⟨(repeated.mp Spectrum.exact75.1).2, (count 75).trans Spectrum.exact75.2⟩,
    Arithmetic.defectUnique (counted _) Arithmetic.point12,
    Arithmetic.defectUnique (counted _) Arithmetic.point20,
    Arithmetic.defectUnique (counted _) Arithmetic.point45,
    ⟨residual.mpr Arithmetic.point8.1, Arithmetic.defectUnique (counted _) Arithmetic.point8.2⟩,
    ⟨residual.mpr Arithmetic.sharp54.1, (count 54).trans Spectrum.exact54.2⟩,
    ⟨revised.mpr Arithmetic.point162.1, Arithmetic.defectUnique (counted _) Arithmetic.point162.2⟩,
    ⟨revised.mpr Arithmetic.point375.1, Arithmetic.defectUnique (counted _) Arithmetic.point375.2.1⟩⟩

/-- The reciprocal order supplies the exact correction, on either side of the cutoff. -/
theorem ray_formula (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (h : Full q (p ^ 2)) :
    D (q * p ^ 2) + 1 + orderOf (p : ZMod q) = p * (q - 1) := by
  have u := primeSpectrum.mp hp
  have v := primeSpectrum.mp hq
  have ray : Spectrum.Ray (q * p ^ 2) p q :=
    ⟨u, v, ne, by rw [pow_two]; rfl, (Spectrum.full_iff u v ne).mpr ((fullSquare hp).mp h)⟩
  obtain ⟨k, hk⟩ := Arithmetic.orderExists v.pos (Arithmetic.rpDistinct v.arith u.arith ne.symm)
  rw [count, (order hk.1).mp hk]
  exact Spectrum.ray_formula ray (Nat.sub_add_cancel hq.pos).symm hk

/-- Exact counts in the outer part of each non-squarefree fiber, with the maximum at defect 720719999. -/
theorem outer_counts :
    (outer 16799).ncard = 4 ∧ (outer 720719999).ncard = 15 ∧
    IsGreatest (outer 720719999) 519437319841440001 := by
  exact ⟨exactOuter Spectrum.Records.exact_records.1, exactOuter Spectrum.Records.exact_records.2,
    largest⟩

/-- The first list exhausts the inner region. The second gives a lower bound. -/
theorem inner_witnesses :
    smallWitnesses7.card = 7 ∧ inner 16799 = (smallWitnesses7 : Set ℕ) ∧
    largeWitnesses19.card = 19 ∧ (largeWitnesses19 : Set ℕ) ⊆ inner 720719999 := by
  exact ⟨Witnesses16799.smallWitnesses7_card, Exact.inner_16799_eq,
    Witnesses720M.largeWitnesses19_card, Witnesses720M.largeWitnesses19_subset⟩

/-- Exact cardinality of the non-squarefree fiber (no size cutoff). -/
theorem fiber_16799 : (fiber 16799).ncard = 11 := by
  exact Exact.fiber_16799_eq_11

/-- Lower bound for the non-squarefree fiber (no size cutoff). -/
theorem fiber_720719999 : 34 ≤ (fiber 720719999).ncard := by
  exact Witnesses720M.fiber_720719999_ge_34

end A381803
