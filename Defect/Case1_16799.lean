module

public import Defect.Strata

/-!
# Case 1 Completeness for `inner 16799`: No Prime Powers `p ^ a` (`a ≥ 2`)

Proves `D (p ^ a) + a = p ^ (a - 1)` for every prime `p` and `a ≥ 2`, and deduces that
no prime power lies in `inner 16799`. For `a = 2` the equation would force
`p = 16801`. The proof excludes its square by size alone.
-/

@[expose] public section

namespace A381803.Case1

open scoped BigOperators
open A381803.Strata

theorem D_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    D (p ^ a) + a = p ^ (a - 1) := by
  have hn : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
  rw [D_eq_sum_strata hn]
  have hdiv : (p ^ a).divisors.erase (p ^ a) =
      (Finset.range a).map ⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ := by
    rw [Nat.divisors_prime_pow hp]
    ext m
    simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact hlt
      · exact absurd rfl hne
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, k, Nat.lt_succ_of_lt hk, rfl⟩
      intro heq
      have := Nat.pow_right_injective hp.two_le heq
      omega
  have hhit1 : ∀ k ∈ Finset.range a, (HitStratum (p ^ a) (p ^ k)).card = 1 := by
    intro k hk
    have hmem : p ^ k ∈ (p ^ a).divisors.erase (p ^ a) := by
      rw [hdiv]
      exact Finset.mem_map.mpr ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · apply Nat.le_antisymm _ (hitStratum_card_pos hn hmem)
      have htot := hit_add_miss_eq_totient (n := p ^ a) (m := 1)
      simp only [pow_zero, Nat.totient_one] at htot ⊢
      omega
    · apply hitStratum_card_blind hn hmem
      intro r hr hrpa
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpa)
      subst hrp
      exact dvd_pow_self r (Nat.ne_of_gt hkpos)
  have hsum_add : (∑ k ∈ Finset.range a, (MissStratum (p ^ a) (p ^ k)).card) + a =
      ∑ k ∈ Finset.range a, (p ^ k).totient := by
    have ha_sum : a = ∑ _k ∈ Finset.range a, (1 : ℕ) := by simp
    calc (∑ k ∈ Finset.range a, (MissStratum (p ^ a) (p ^ k)).card) + a
        = (∑ k ∈ Finset.range a, (MissStratum (p ^ a) (p ^ k)).card) +
            ∑ _k ∈ Finset.range a, (1 : ℕ) := by rw [← ha_sum]
      _ = ∑ k ∈ Finset.range a, ((MissStratum (p ^ a) (p ^ k)).card + 1) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.range a, (p ^ k).totient := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have h1 := hit_add_miss_eq_totient (n := p ^ a) (m := p ^ k)
            rw [hhit1 k hk] at h1
            omega
  rw [hdiv, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  rw [hsum_add]
  have htot : ∑ k ∈ Finset.range a, (p ^ k).totient =
      ∑ d ∈ (p ^ (a - 1)).divisors, d.totient := by
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1]
  rw [htot, Nat.sum_totient]

private theorem two_pow_gt_linear (k : ℕ) : 16815 + k < 2 ^ (15 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (15 + (k + 1)) = 2 * 2 ^ (15 + k) := by
      rw [show 15 + (k + 1) = (15 + k) + 1 by omega, pow_succ']
    omega

private theorem not_pow_eq_between {p e k t : ℕ} (h1 : k ^ e < t) (h2 : t < (k + 1) ^ e) :
    p ^ e ≠ t := by
  intro heq
  rcases le_or_gt p k with hle | hgt
  · have := Nat.pow_le_pow_left hle e; omega
  · have := Nat.pow_le_pow_left (show k + 1 ≤ p by omega) e; omega

theorem case1_no_inner_16799 {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    p ^ a ∉ inner 16799 := by
  rintro ⟨⟨_, hD⟩, hlt⟩
  have heq := D_prime_pow hp ha
  rw [hD] at heq
  by_cases ha16 : 16 ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha16
    have h2 : 2 ^ (15 + k) ≤ p ^ (16 + k - 1) := by
      rw [show 16 + k - 1 = 15 + k by omega]
      exact Nat.pow_le_pow_left hp.two_le (15 + k)
    have h3 := two_pow_gt_linear k
    omega
  · have hcases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
        a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpval : p = 16801 := by simpa using heq.symm
      subst hpval
      exact absurd hlt (by decide)
    · exact not_pow_eq_between (k := 129) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 25) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 11) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 6) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 5) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 4) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 3) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm
    · exact not_pow_eq_between (k := 2) (by decide) (by decide) heq.symm

end A381803.Case1
