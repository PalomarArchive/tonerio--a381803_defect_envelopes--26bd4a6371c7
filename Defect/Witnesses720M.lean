module

public import Defect.Strata

/-!
# Two multi-prime inner witnesses at defect 720,719,999

The moduli are 227² · 1289 · 2017 and 2² · 19 · 311 · 58321.
Together with the seventeen rays, they give nineteen distinct inner witnesses.
-/

@[expose] public section

namespace A381803.Witnesses720M

open A381803.Strata
open scoped BigOperators
set_option maxRecDepth 4000

/-! ### Witness w1: `133970916977` -/

private theorem prime_w1_227 : Nat.Prime 227 := prime_of_isPrimeTrial rfl
private theorem prime_w1_1289 : Nat.Prime 1289 := prime_of_isPrimeTrial rfl
private theorem prime_w1_2017 : Nat.Prime 2017 := prime_of_isPrimeTrial rfl

private theorem primes_w1_complete : ∀ p, p.Prime → p ∣ 133970916977 → p ∈ [227, 1289, 2017] := by
  intro p hp hd
  rw [show (133970916977 : ℕ) = 227 ^ 2 * (1289 * (2017)) by rfl] at hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hp prime_w1_227).mp (hp.dvd_of_dvd_pow h1)
    simp [this]
  · rcases hp.dvd_mul.mp h2 with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp prime_w1_1289).mp h1
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hp prime_w1_2017).mp h2
      simp [this]

private theorem divisors_w1 : (133970916977 : ℕ).divisors.erase 133970916977 = [1, 2017, 1289, 2599913, 227, 457859, 292603, 590180251, 51529, 103933993, 66420881].toFinset := by
  ext m
  simp only [Finset.mem_erase, Nat.mem_divisors, List.mem_toFinset]
  constructor
  · rintro ⟨hne, hd, _⟩
    rw [show (133970916977 : ℕ) = 227 ^ 2 * (1289 * (2017)) by rfl] at hd
    obtain ⟨a0, b0, ha0, hb0, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow prime_w1_227).mp ha0
    have hca0 : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := Nat.dvd_mul.mp hb0
    have hca1 : a1 = 1 ∨ a1 = 1289 := (Nat.dvd_prime prime_w1_1289).mp ha1
    have hclast : b1 = 1 ∨ b1 = 2017 := (Nat.dvd_prime prime_w1_2017).mp hb1
    rcases hca0 with rfl | rfl | rfl
    all_goals rcases hca1 with rfl | rfl
    all_goals rcases hclast with rfl | rfl
    all_goals first | exact absurd rfl hne | decide
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

private theorem miss_w1_1 : (MissStratum 133970916977 1).card = 0 := by
  have hm : 1 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 1 = 1 := by decide
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 1)
  have hpos := hitStratum_card_pos (n := 133970916977) (m := 1) (by decide) hm
  omega

private theorem miss_w1_2017 : (MissStratum 133970916977 2017).card = 1792 := by
  have hm : 2017 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 2017 = 2016 := by rw [show (2017 : ℕ) = 2017 by rfl, Nat.totient_prime prime_w1_2017]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 2017)
  have hge : 224 ≤ (HitStratum 133970916977 2017).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 224 → r ∈ [2, 7] := by
      intro r hr hd
      rw [show (224 : ℕ) = 2 ^ 5 * (7) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h2
        simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_1289 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7] hpfs rfl rfl
  have hle : (HitStratum 133970916977 2017).card ≤ 224 := by
    have h := hitStratum_card_le_chain (by decide) hm [(227, 1, [(1289, 175)]), (1289, 224, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨1, [(1289, 175)], by simp⟩
      · exact ⟨224, [], by simp⟩
      · exact absurd (by decide : 2017 ∣ 2017) hpm
  omega

private theorem miss_w1_1289 : (MissStratum 133970916977 1289).card = 0 := by
  have hm : 1289 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 1289 = 1288 := by rw [show (1289 : ℕ) = 1289 by rfl, Nat.totient_prime prime_w1_1289]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 1289)
  have hge : 1288 ≤ (HitStratum 133970916977 1289).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 1288 → r ∈ [2, 7, 23] := by
      intro r hr hd
      rw [show (1288 : ℕ) = 2 ^ 3 * (7 * (23)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 23)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_227 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 23] hpfs rfl rfl
  omega

private theorem miss_w1_2599913 : (MissStratum 133970916977 2599913).card = 2591456 := by
  have hm : 2599913 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 2599913 = 2596608 := by rw [show (2599913 : ℕ) = 1289 * (2017) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w1_1289, Nat.totient_prime prime_w1_2017]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 2599913)
  have hge : 5152 ≤ (HitStratum 133970916977 2599913).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 5152 → r ∈ [2, 7, 23] := by
      intro r hr hd
      rw [show (5152 : ℕ) = 2 ^ 5 * (7 * (23)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 23)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_227 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 23] hpfs rfl rfl
  have hle : (HitStratum 133970916977 2599913).card ≤ 5152 := by
    have h := hitStratum_card_le_chain (by decide) hm [(227, 5152, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨5152, [], List.mem_cons_self⟩
      · exact absurd (by decide : 1289 ∣ 2599913) hpm
      · exact absurd (by decide : 2017 ∣ 2599913) hpm
  omega

private theorem miss_w1_227 : (MissStratum 133970916977 227).card = 0 := by
  have hm : 227 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 227 = 226 := by rw [show (227 : ℕ) = 227 by rfl, Nat.totient_prime prime_w1_227]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 227)
  have hge : 226 ≤ (HitStratum 133970916977 227).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 226 → r ∈ [2, 113] := by
      intro r hr hd
      rw [show (226 : ℕ) = 2 * (113) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h2
        simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_1289 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 113] hpfs rfl rfl
  omega

private theorem miss_w1_457859 : (MissStratum 133970916977 457859).card = 430304 := by
  have hm : 457859 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 457859 = 455616 := by rw [show (457859 : ℕ) = 227 * (2017) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w1_227, Nat.totient_prime prime_w1_2017]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 457859)
  have hge : 25312 ≤ (HitStratum 133970916977 457859).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 25312 → r ∈ [2, 7, 113] := by
      intro r hr hd
      rw [show (25312 : ℕ) = 2 ^ 5 * (7 * (113)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_1289 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 113] hpfs rfl rfl
  have hle : (HitStratum 133970916977 457859).card ≤ 25312 := by
    have h := hitStratum_card_le_chain (by decide) hm [(1289, 25312, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd (by decide : 227 ∣ 457859) hpm
      · exact ⟨25312, [], List.mem_cons_self⟩
      · exact absurd (by decide : 2017 ∣ 457859) hpm
  omega

private theorem miss_w1_292603 : (MissStratum 133970916977 292603).card = 145544 := by
  have hm : 292603 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 292603 = 291088 := by rw [show (292603 : ℕ) = 227 * (1289) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w1_227, Nat.totient_prime prime_w1_1289]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 292603)
  have hge : 145544 ≤ (HitStratum 133970916977 292603).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 145544 → r ∈ [2, 7, 23, 113] := by
      intro r hr hd
      rw [show (145544 : ℕ) = 2 ^ 3 * (7 * (23 * (113))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 23)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_2017 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 23, 113] hpfs rfl rfl
  have hle : (HitStratum 133970916977 292603).card ≤ 145544 := by
    have h := hitStratum_card_le_chain (by decide) hm [(2017, 145544, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd (by decide : 227 ∣ 292603) hpm
      · exact absurd (by decide : 1289 ∣ 292603) hpm
      · exact ⟨145544, [], List.mem_cons_self⟩
  omega

private theorem miss_w1_590180251 : (MissStratum 133970916977 590180251).card = 586833407 := by
  have hm : 590180251 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 590180251 = 586833408 := by rw [show (590180251 : ℕ) = 227 * (1289 * (2017)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w1_227, Nat.totient_prime prime_w1_1289, Nat.totient_prime prime_w1_2017]
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 590180251)
  have hhit : (HitStratum 133970916977 590180251).card = 1 := by
    apply hitStratum_card_blind (by decide) hm
    intro p hp hd
    have hmem := primes_w1_complete p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  omega

private theorem miss_w1_51529 : (MissStratum 133970916977 51529).card = 0 := by
  have hm : 51529 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 51529 = 51302 := by rw [show (51529 : ℕ) = 227 ^ 2 by rfl, Nat.totient_prime_pow prime_w1_227 (by decide)]; rfl
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 51529)
  have hge : 51302 ≤ (HitStratum 133970916977 51529).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 51302 → r ∈ [2, 113, 227] := by
      intro r hr hd
      rw [show (51302 : ℕ) = 2 * (113 * (227)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 227)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_1289 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 113, 227] hpfs rfl rfl
  omega

private theorem miss_w1_103933993 : (MissStratum 133970916977 103933993).card = 97679008 := by
  have hm : 103933993 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 103933993 = 103424832 := by rw [show (103933993 : ℕ) = 227 ^ 2 * (2017) by rfl, Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w1_227 (by decide), Nat.totient_prime prime_w1_2017]; rfl
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 103933993)
  have hge : 5745824 ≤ (HitStratum 133970916977 103933993).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 5745824 → r ∈ [2, 7, 113, 227] := by
      intro r hr hd
      rw [show (5745824 : ℕ) = 2 ^ 5 * (7 * (113 * (227))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 227)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_1289 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 113, 227] hpfs rfl rfl
  have hle : (HitStratum 133970916977 103933993).card ≤ 5745824 := by
    have h := hitStratum_card_le_chain (by decide) hm [(1289, 5745824, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd (by decide : 227 ∣ 103933993) hpm
      · exact ⟨5745824, [], List.mem_cons_self⟩
      · exact absurd (by decide : 2017 ∣ 103933993) hpm
  omega

private theorem miss_w1_66420881 : (MissStratum 133970916977 66420881).card = 33038488 := by
  have hm : 66420881 ∈ (133970916977 : ℕ).divisors.erase 133970916977 := by rw [divisors_w1]; decide
  have htot : Nat.totient 66420881 = 66076976 := by rw [show (66420881 : ℕ) = 227 ^ 2 * (1289) by rfl, Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w1_227 (by decide), Nat.totient_prime prime_w1_1289]; rfl
  have hadd := hit_add_miss_eq_totient (n := 133970916977) (m := 66420881)
  have hge : 33038488 ≤ (HitStratum 133970916977 66420881).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 33038488 → r ∈ [2, 7, 23, 113, 227] := by
      intro r hr hd
      rw [show (33038488 : ℕ) = 2 ^ 3 * (7 * (23 * (113 * (227)))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 7)).mp h1
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 23)).mp h1
            simp [this]
          · rcases hr.dvd_mul.mp h2 with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 113)).mp h1
              simp [this]
            · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 227)).mp h2
              simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w1_2017 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 7, 23, 113, 227] hpfs rfl rfl
  have hle : (HitStratum 133970916977 66420881).card ≤ 33038488 := by
    have h := hitStratum_card_le_chain (by decide) hm [(2017, 33038488, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w1_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd (by decide : 227 ∣ 66420881) hpm
      · exact absurd (by decide : 1289 ∣ 66420881) hpm
      · exact ⟨33038488, [], List.mem_cons_self⟩
  omega

theorem D_133970916977 : D 133970916977 = 720719999 := by
  rw [D_eq_sum_strata (by decide), divisors_w1]
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    miss_w1_1, miss_w1_2017, miss_w1_1289, miss_w1_2599913, miss_w1_227, miss_w1_457859, miss_w1_292603, miss_w1_590180251, miss_w1_51529, miss_w1_103933993, miss_w1_66420881]
  rfl

theorem inner_133970916977 : 133970916977 ∈ inner 720719999 := by
  refine ⟨⟨?_, D_133970916977⟩, by decide⟩
  intro hsq
  exact (by decide : ¬IsUnit (227 : ℕ)) (hsq 227 (by decide))

/-! ### Witness w2: `1378475156` -/

private theorem prime_w2_2 : Nat.Prime 2 := prime_of_isPrimeTrial rfl
private theorem prime_w2_19 : Nat.Prime 19 := prime_of_isPrimeTrial rfl
private theorem prime_w2_311 : Nat.Prime 311 := prime_of_isPrimeTrial rfl
private theorem prime_w2_58321 : Nat.Prime 58321 := prime_of_isPrimeTrial rfl

private theorem primes_w2_complete : ∀ p, p.Prime → p ∣ 1378475156 → p ∈ [2, 19, 311, 58321] := by
  intro p hp hd
  rw [show (1378475156 : ℕ) = 2 ^ 2 * (19 * (311 * (58321))) by rfl] at hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hp prime_w2_2).mp (hp.dvd_of_dvd_pow h1)
    simp [this]
  · rcases hp.dvd_mul.mp h2 with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp prime_w2_19).mp h1
      simp [this]
    · rcases hp.dvd_mul.mp h2 with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_w2_311).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hp prime_w2_58321).mp h2
        simp [this]

private theorem divisors_w2 : (1378475156 : ℕ).divisors.erase 1378475156 = [1, 58321, 311, 18137831, 19, 1108099, 5909, 344618789, 2, 116642, 622, 36275662, 38, 2216198, 11818, 689237578, 4, 233284, 1244, 72551324, 76, 4432396, 23636].toFinset := by
  ext m
  simp only [Finset.mem_erase, Nat.mem_divisors, List.mem_toFinset]
  constructor
  · rintro ⟨hne, hd, _⟩
    rw [show (1378475156 : ℕ) = 2 ^ 2 * (19 * (311 * (58321))) by rfl] at hd
    obtain ⟨a0, b0, ha0, hb0, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow prime_w2_2).mp ha0
    have hca0 : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := Nat.dvd_mul.mp hb0
    have hca1 : a1 = 1 ∨ a1 = 19 := (Nat.dvd_prime prime_w2_19).mp ha1
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := Nat.dvd_mul.mp hb1
    have hca2 : a2 = 1 ∨ a2 = 311 := (Nat.dvd_prime prime_w2_311).mp ha2
    have hclast : b2 = 1 ∨ b2 = 58321 := (Nat.dvd_prime prime_w2_58321).mp hb2
    rcases hca0 with rfl | rfl | rfl
    all_goals rcases hca1 with rfl | rfl
    all_goals rcases hca2 with rfl | rfl
    all_goals rcases hclast with rfl | rfl
    all_goals first | exact absurd rfl hne | decide
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

private theorem miss_w2_1 : (MissStratum 1378475156 1).card = 0 := by
  have hm : 1 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 1 = 1 := by decide
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 1)
  have hpos := hitStratum_card_pos (n := 1378475156) (m := 1) (by decide) hm
  omega

private theorem miss_w2_58321 : (MissStratum 1378475156 58321).card = 0 := by
  have hm : 58321 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 58321 = 58320 := by rw [show (58321 : ℕ) = 58321 by rfl, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 58321)
  have hge : 58320 ≤ (HitStratum 1378475156 58321).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 58320 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (58320 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5] hpfs rfl rfl
  omega

private theorem miss_w2_311 : (MissStratum 1378475156 311).card = 0 := by
  have hm : 311 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 311 = 310 := by rw [show (311 : ℕ) = 311 by rfl, Nat.totient_prime prime_w2_311]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 311)
  have hge : 310 ≤ (HitStratum 1378475156 311).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 310 → r ∈ [2, 5, 31] := by
      intro r hr hd
      rw [show (310 : ℕ) = 2 * (5 * (31)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 5, 31] hpfs rfl rfl
  omega

private theorem miss_w2_18137831 : (MissStratum 1378475156 18137831).card = 16271280 := by
  have hm : 18137831 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 18137831 = 18079200 := by rw [show (18137831 : ℕ) = 311 * (58321) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_311, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 18137831)
  have hge : 1807920 ≤ (HitStratum 1378475156 18137831).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 1807920 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (1807920 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 18137831).card ≤ 1807920 := by
    have h := hitStratum_card_le_chain (by decide) hm [(2, 1, [(19, 293326)]), (19, 1807920, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨1, [(19, 293326)], by simp⟩
      · exact ⟨1807920, [], by simp⟩
      · exact absurd (by decide : 311 ∣ 18137831) hpm
      · exact absurd (by decide : 58321 ∣ 18137831) hpm
  omega

private theorem miss_w2_19 : (MissStratum 1378475156 19).card = 0 := by
  have hm : 19 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 19 = 18 := by rw [show (19 : ℕ) = 19 by rfl, Nat.totient_prime prime_w2_19]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 19)
  have hge : 18 ≤ (HitStratum 1378475156 19).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 18 → r ∈ [2, 3] := by
      intro r hr hd
      rw [show (18 : ℕ) = 2 * (3 ^ 2) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h2)
        simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_2 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3] hpfs rfl rfl
  omega

private theorem miss_w2_1108099 : (MissStratum 1378475156 1108099).card = 699840 := by
  have hm : 1108099 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 1108099 = 1049760 := by rw [show (1108099 : ℕ) = 19 * (58321) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 1108099)
  have hge : 349920 ≤ (HitStratum 1378475156 1108099).card := by
    have hpfs1 : ∀ r, r.Prime → r ∣ 18 → r ∈ [2, 3] := by
      intro r hr hd
      rw [show (18 : ℕ) = 2 * (3 ^ 2) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h2)
        simp [this]
    have hpfs2 : ∀ r, r.Prime → r ∣ 19440 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (19440 : ℕ) = 2 ^ 4 * (3 ^ 5 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    have h := hitStratum_card_ge_triangular (by decide) hm [(2, 18, 19, 1), (333933707264, 19440, 58321, 1)] ?_ ?_
    · simpa using h
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_2).mp hpd
        subst this; exact ⟨by decide, by decide⟩
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        rw [show (333933707264 : ℕ) = 2 ^ 30 * 311 by rfl] at hpd
        rcases hp.dvd_mul.mp hpd with ha | hb
        · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_2).mp (hp.dvd_of_dvd_pow ha)
          subst this; exact ⟨by decide, by decide⟩
        · have : p = 311 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_311).mp hb
          subst this; exact ⟨by decide, by decide⟩
    · intro L₁ h k d E rest heq
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        refine ⟨by decide, by decide, by decide, ?_, ?_⟩
        · intro st' hst'; simp only [List.mem_singleton] at hst'; subst hst'; decide
        · intro u hu hult; simpa only [one_mul] using order_min_fast (q := 2) (m := 19) (k := 18) (by decide) (by decide) [2, 3] hpfs1 rfl rfl u hu hult
      | cons a L₂ =>
        cases L₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨by decide, by decide, by decide, by simp, ?_⟩
          intro u hu hult; simpa only [one_mul] using order_min_fast (q := 333933707264) (m := 58321) (k := 19440) (by decide) (by decide) [2, 3, 5] hpfs2 rfl rfl u hu hult
        | cons _ _ => simp at heq
  have hle : (HitStratum 1378475156 1108099).card ≤ 349920 := by
    have h := hitStratum_card_le_chain (by decide) hm [(311, 12, [(2, 24606)]), (2, 29160, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨29160, [], by simp⟩
      · exact absurd (by decide : 19 ∣ 1108099) hpm
      · exact ⟨12, [(2, 24606)], by simp⟩
      · exact absurd (by decide : 58321 ∣ 1108099) hpm
  omega

private theorem miss_w2_5909 : (MissStratum 1378475156 5909).card = 0 := by
  have hm : 5909 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 5909 = 5580 := by rw [show (5909 : ℕ) = 19 * (311) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_311]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 5909)
  have hge : 5580 ≤ (HitStratum 1378475156 5909).card := by
    have hpfs1 : ∀ r, r.Prime → r ∣ 18 → r ∈ [2, 3] := by
      intro r hr hd
      rw [show (18 : ℕ) = 2 * (3 ^ 2) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h2)
        simp [this]
    have hpfs2 : ∀ r, r.Prime → r ∣ 310 → r ∈ [2, 5, 31] := by
      intro r hr hd
      rw [show (310 : ℕ) = 2 * (5 * (31)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
          simp [this]
    have h := hitStratum_card_ge_triangular (by decide) hm [(2, 18, 19, 1), (116642, 310, 311, 1)] ?_ ?_
    · simpa using h
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_2).mp hpd
        subst this; exact ⟨by decide, by decide⟩
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        rw [show (116642 : ℕ) = 2 * 58321 by rfl] at hpd
        rcases hp.dvd_mul.mp hpd with ha | hb
        · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_2).mp ha
          subst this; exact ⟨by decide, by decide⟩
        · have : p = 58321 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_58321).mp hb
          subst this; exact ⟨by decide, by decide⟩
    · intro L₁ h k d E rest heq
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        refine ⟨by decide, by decide, by decide, ?_, ?_⟩
        · intro st' hst'; simp only [List.mem_singleton] at hst'; subst hst'; decide
        · intro u hu hult; simpa only [one_mul] using order_min_fast (q := 2) (m := 19) (k := 18) (by decide) (by decide) [2, 3] hpfs1 rfl rfl u hu hult
      | cons a L₂ =>
        cases L₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨by decide, by decide, by decide, by simp, ?_⟩
          intro u hu hult; simpa only [one_mul] using order_min_fast (q := 116642) (m := 311) (k := 310) (by decide) (by decide) [2, 5, 31] hpfs2 rfl rfl u hu hult
        | cons _ _ => simp at heq
  omega

private theorem miss_w2_344618789 : (MissStratum 1378475156 344618789).card = 324521640 := by
  have hm : 344618789 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 344618789 = 325425600 := by rw [show (344618789 : ℕ) = 19 * (311 * (58321)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_311, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 344618789)
  have hge : 903960 ≤ (HitStratum 1378475156 344618789).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 903960 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (903960 : ℕ) = 2 ^ 3 * (3 ^ 6 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_2 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 344618789).card ≤ 903960 := by
    have h := hitStratum_card_le_chain (by decide) hm [(2, 903960, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨903960, [], List.mem_cons_self⟩
      · exact absurd (by decide : 19 ∣ 344618789) hpm
      · exact absurd (by decide : 311 ∣ 344618789) hpm
      · exact absurd (by decide : 58321 ∣ 344618789) hpm
  omega

private theorem miss_w2_2 : (MissStratum 1378475156 2).card = 0 := by
  have hm : 2 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 2 = 1 := by rw [show (2 : ℕ) = 2 by rfl, Nat.totient_prime prime_w2_2]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 2)
  have hpos := hitStratum_card_pos (n := 1378475156) (m := 2) (by decide) hm
  omega

private theorem miss_w2_116642 : (MissStratum 1378475156 116642).card = 0 := by
  have hm : 116642 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 116642 = 58320 := by rw [show (116642 : ℕ) = 2 * (58321) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 116642)
  have hge : 58320 ≤ (HitStratum 1378475156 116642).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 58320 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (58320 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5] hpfs rfl rfl
  omega

private theorem miss_w2_622 : (MissStratum 1378475156 622).card = 0 := by
  have hm : 622 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 622 = 310 := by rw [show (622 : ℕ) = 2 * (311) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_311]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 622)
  have hge : 310 ≤ (HitStratum 1378475156 622).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 310 → r ∈ [2, 5, 31] := by
      intro r hr hd
      rw [show (310 : ℕ) = 2 * (5 * (31)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 5, 31] hpfs rfl rfl
  omega

private theorem miss_w2_36275662 : (MissStratum 1378475156 36275662).card = 16271280 := by
  have hm : 36275662 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 36275662 = 18079200 := by rw [show (36275662 : ℕ) = 2 * (311 * (58321)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_311, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 36275662)
  have hge : 1807920 ≤ (HitStratum 1378475156 36275662).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 1807920 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (1807920 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 36275662).card ≤ 1807920 := by
    have h := hitStratum_card_le_chain (by decide) hm [(19, 1807920, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 36275662) hpm
      · exact ⟨1807920, [], List.mem_cons_self⟩
      · exact absurd (by decide : 311 ∣ 36275662) hpm
      · exact absurd (by decide : 58321 ∣ 36275662) hpm
  omega

private theorem miss_w2_38 : (MissStratum 1378475156 38).card = 0 := by
  have hm : 38 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 38 = 18 := by rw [show (38 : ℕ) = 2 * (19) by rfl, Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_19]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 38)
  have hge : 18 ≤ (HitStratum 1378475156 38).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 18 → r ∈ [2, 3] := by
      intro r hr hd
      rw [show (18 : ℕ) = 2 * (3 ^ 2) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h2)
        simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_58321 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3] hpfs rfl rfl
  omega

private theorem miss_w2_2216198 : (MissStratum 1378475156 2216198).card = 1030320 := by
  have hm : 2216198 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 2216198 = 1049760 := by rw [show (2216198 : ℕ) = 2 * (19 * (58321)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 2216198)
  have hge : 19440 ≤ (HitStratum 1378475156 2216198).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 19440 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (19440 : ℕ) = 2 ^ 4 * (3 ^ 5 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_311 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5] hpfs rfl rfl
  have hle : (HitStratum 1378475156 2216198).card ≤ 19440 := by
    have h := hitStratum_card_le_chain (by decide) hm [(311, 19440, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 2216198) hpm
      · exact absurd (by decide : 19 ∣ 2216198) hpm
      · exact ⟨19440, [], List.mem_cons_self⟩
      · exact absurd (by decide : 58321 ∣ 2216198) hpm
  omega

private theorem miss_w2_11818 : (MissStratum 1378475156 11818).card = 2790 := by
  have hm : 11818 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 11818 = 5580 := by rw [show (11818 : ℕ) = 2 * (19 * (311)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_311]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 11818)
  have hge : 2790 ≤ (HitStratum 1378475156 11818).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 2790 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (2790 : ℕ) = 2 * (3 ^ 2 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_58321 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 11818).card ≤ 2790 := by
    have h := hitStratum_card_le_chain (by decide) hm [(58321, 2790, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 11818) hpm
      · exact absurd (by decide : 19 ∣ 11818) hpm
      · exact absurd (by decide : 311 ∣ 11818) hpm
      · exact ⟨2790, [], List.mem_cons_self⟩
  omega

private theorem miss_w2_689237578 : (MissStratum 1378475156 689237578).card = 325425599 := by
  have hm : 689237578 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 689237578 = 325425600 := by rw [show (689237578 : ℕ) = 2 * (19 * (311 * (58321))) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime prime_w2_2, Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_311, Nat.totient_prime prime_w2_58321]
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 689237578)
  have hhit : (HitStratum 1378475156 689237578).card = 1 := by
    apply hitStratum_card_blind (by decide) hm
    intro p hp hd
    have hmem := primes_w2_complete p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  omega

private theorem miss_w2_4 : (MissStratum 1378475156 4).card = 0 := by
  have hm : 4 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.totient_prime_pow prime_w2_2 (by decide)]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 4)
  have hge : 2 ≤ (HitStratum 1378475156 4).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 2 → r ∈ [2] := by
      intro r hr hd
      rw [show (2 : ℕ) = 2 by rfl] at hd
      have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp hd
      simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2] hpfs rfl rfl
  omega

private theorem miss_w2_233284 : (MissStratum 1378475156 233284).card = 58320 := by
  have hm : 233284 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 233284 = 116640 := by rw [show (233284 : ℕ) = 2 ^ 2 * (58321) by rfl, Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_58321]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 233284)
  have hge : 58320 ≤ (HitStratum 1378475156 233284).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 58320 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (58320 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5] hpfs rfl rfl
  have hle : (HitStratum 1378475156 233284).card ≤ 58320 := by
    have h := hitStratum_card_le_chain (by decide) hm [(311, 1, [(19, 54543)]), (19, 58320, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 233284) hpm
      · exact ⟨58320, [], by simp⟩
      · exact ⟨1, [(19, 54543)], by simp⟩
      · exact absurd (by decide : 58321 ∣ 233284) hpm
  omega

private theorem miss_w2_1244 : (MissStratum 1378475156 1244).card = 0 := by
  have hm : 1244 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 1244 = 620 := by rw [show (1244 : ℕ) = 2 ^ 2 * (311) by rfl, Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_311]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 1244)
  have hge : 620 ≤ (HitStratum 1378475156 1244).card := by
    have hpfs1 : ∀ r, r.Prime → r ∣ 2 → r ∈ [2] := by
      intro r hr hd
      rw [show (2 : ℕ) = 2 by rfl] at hd
      have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp hd
      simp [this]
    have hpfs2 : ∀ r, r.Prime → r ∣ 310 → r ∈ [2, 5, 31] := by
      intro r hr hd
      rw [show (310 : ℕ) = 2 * (5 * (31)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
          simp [this]
    have h := hitStratum_card_ge_triangular (by decide) hm [(19, 2, 4, 1), (58321, 310, 311, 1)] ?_ ?_
    · simpa using h
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        have : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_19).mp hpd
        subst this; exact ⟨by decide, by decide⟩
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        rw [show (58321 : ℕ) = 58321 by rfl] at hpd
        have : p = 58321 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_58321).mp hpd
        subst this; exact ⟨by decide, by decide⟩
    · intro L₁ h k d E rest heq
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        refine ⟨by decide, by decide, by decide, ?_, ?_⟩
        · intro st' hst'; simp only [List.mem_singleton] at hst'; subst hst'; decide
        · intro u hu hult; simpa only [one_mul] using order_min_fast (q := 19) (m := 4) (k := 2) (by decide) (by decide) [2] hpfs1 rfl rfl u hu hult
      | cons a L₂ =>
        cases L₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨by decide, by decide, by decide, by simp, ?_⟩
          intro u hu hult; simpa only [one_mul] using order_min_fast (q := 58321) (m := 311) (k := 310) (by decide) (by decide) [2, 5, 31] hpfs2 rfl rfl u hu hult
        | cons _ _ => simp at heq
  omega

private theorem miss_w2_72551324 : (MissStratum 1378475156 72551324).card = 34350480 := by
  have hm : 72551324 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 72551324 = 36158400 := by rw [show (72551324 : ℕ) = 2 ^ 2 * (311 * (58321)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_311, Nat.totient_prime prime_w2_58321]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 72551324)
  have hge : 1807920 ≤ (HitStratum 1378475156 72551324).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 1807920 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (1807920 : ℕ) = 2 ^ 4 * (3 ^ 6 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_19 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 72551324).card ≤ 1807920 := by
    have h := hitStratum_card_le_chain (by decide) hm [(19, 1807920, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 72551324) hpm
      · exact ⟨1807920, [], List.mem_cons_self⟩
      · exact absurd (by decide : 311 ∣ 72551324) hpm
      · exact absurd (by decide : 58321 ∣ 72551324) hpm
  omega

private theorem miss_w2_76 : (MissStratum 1378475156 76).card = 0 := by
  have hm : 76 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 76 = 36 := by rw [show (76 : ℕ) = 2 ^ 2 * (19) by rfl, Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_19]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 76)
  have hge : 36 ≤ (HitStratum 1378475156 76).card := by
    have hpfs1 : ∀ r, r.Prime → r ∣ 2 → r ∈ [2] := by
      intro r hr hd
      rw [show (2 : ℕ) = 2 by rfl] at hd
      have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp hd
      simp [this]
    have hpfs2 : ∀ r, r.Prime → r ∣ 18 → r ∈ [2, 3] := by
      intro r hr hd
      rw [show (18 : ℕ) = 2 * (3 ^ 2) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h2)
        simp [this]
    have h := hitStratum_card_ge_triangular (by decide) hm [(311, 2, 4, 1), (58321, 18, 19, 1)] ?_ ?_
    · simpa using h
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        have : p = 311 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_311).mp hpd
        subst this; exact ⟨by decide, by decide⟩
      · refine ⟨by decide, fun p hp hpd => ?_⟩
        rw [show (58321 : ℕ) = 58321 by rfl] at hpd
        have : p = 58321 := (Nat.prime_dvd_prime_iff_eq hp prime_w2_58321).mp hpd
        subst this; exact ⟨by decide, by decide⟩
    · intro L₁ h k d E rest heq
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        refine ⟨by decide, by decide, by decide, ?_, ?_⟩
        · intro st' hst'; simp only [List.mem_singleton] at hst'; subst hst'; decide
        · intro u hu hult; simpa only [one_mul] using order_min_fast (q := 311) (m := 4) (k := 2) (by decide) (by decide) [2] hpfs1 rfl rfl u hu hult
      | cons a L₂ =>
        cases L₂ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨by decide, by decide, by decide, by simp, ?_⟩
          intro u hu hult; simpa only [one_mul] using order_min_fast (q := 58321) (m := 19) (k := 18) (by decide) (by decide) [2, 3] hpfs2 rfl rfl u hu hult
        | cons _ _ => simp at heq
  omega

private theorem miss_w2_4432396 : (MissStratum 1378475156 4432396).card = 2080080 := by
  have hm : 4432396 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 4432396 = 2099520 := by rw [show (4432396 : ℕ) = 2 ^ 2 * (19 * (58321)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_58321]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 4432396)
  have hge : 19440 ≤ (HitStratum 1378475156 4432396).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 19440 → r ∈ [2, 3, 5] := by
      intro r hr hd
      rw [show (19440 : ℕ) = 2 ^ 4 * (3 ^ 5 * (5)) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h1)
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h2
          simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_311 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5] hpfs rfl rfl
  have hle : (HitStratum 1378475156 4432396).card ≤ 19440 := by
    have h := hitStratum_card_le_chain (by decide) hm [(311, 19440, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 4432396) hpm
      · exact absurd (by decide : 19 ∣ 4432396) hpm
      · exact ⟨19440, [], List.mem_cons_self⟩
      · exact absurd (by decide : 58321 ∣ 4432396) hpm
  omega

private theorem miss_w2_23636 : (MissStratum 1378475156 23636).card = 8370 := by
  have hm : 23636 ∈ (1378475156 : ℕ).divisors.erase 1378475156 := by rw [divisors_w2]; decide
  have htot : Nat.totient 23636 = 11160 := by rw [show (23636 : ℕ) = 2 ^ 2 * (19 * (311)) by rfl, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_prime_pow prime_w2_2 (by decide), Nat.totient_prime prime_w2_19, Nat.totient_prime prime_w2_311]; rfl
  have hadd := hit_add_miss_eq_totient (n := 1378475156) (m := 23636)
  have hge : 2790 ≤ (HitStratum 1378475156 23636).card := by
    have hpfs : ∀ r, r.Prime → r ∣ 2790 → r ∈ [2, 3, 5, 31] := by
      intro r hr hd
      rw [show (2790 : ℕ) = 2 * (3 ^ 2 * (5 * (31))) by rfl] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 2)).mp h1
        simp [this]
      · rcases hr.dvd_mul.mp h2 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h1)
          simp [this]
        · rcases hr.dvd_mul.mp h2 with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 5)).mp h1
            simp [this]
          · have := (Nat.prime_dvd_prime_iff_eq hr (prime_of_isPrimeTrial rfl : Nat.Prime 31)).mp h2
            simp [this]
    apply hitStratum_card_ge_order (by decide) hm prime_w2_58321 (by decide) (by decide)
    exact order_min_fast (by decide) (by decide) [2, 3, 5, 31] hpfs rfl rfl
  have hle : (HitStratum 1378475156 23636).card ≤ 2790 := by
    have h := hitStratum_card_le_chain (by decide) hm [(58321, 2790, [])] ?_ rfl
    · simpa using h
    · intro p hp hpn hpm
      have hmem := primes_w2_complete p hp hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ 23636) hpm
      · exact absurd (by decide : 19 ∣ 23636) hpm
      · exact absurd (by decide : 311 ∣ 23636) hpm
      · exact ⟨2790, [], List.mem_cons_self⟩
  omega

theorem D_1378475156 : D 1378475156 = 720719999 := by
  rw [D_eq_sum_strata (by decide), divisors_w2]
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    miss_w2_1, miss_w2_58321, miss_w2_311, miss_w2_18137831, miss_w2_19, miss_w2_1108099, miss_w2_5909, miss_w2_344618789, miss_w2_2, miss_w2_116642, miss_w2_622, miss_w2_36275662, miss_w2_38, miss_w2_2216198, miss_w2_11818, miss_w2_689237578, miss_w2_4, miss_w2_233284, miss_w2_1244, miss_w2_72551324, miss_w2_76, miss_w2_4432396, miss_w2_23636]
  rfl

theorem inner_1378475156 : 1378475156 ∈ inner 720719999 := by
  refine ⟨⟨?_, D_1378475156⟩, by decide⟩
  intro hsq
  exact (by decide : ¬IsUnit (2 : ℕ)) (hsq 2 (by decide))

theorem largeWitnesses19_card : largeWitnesses19.card = 19 := by
  unfold largeWitnesses19
  have h1 : (133970916977 : ℕ) ∉ largeWitnesses := by decide
  have h2 : (1378475156 : ℕ) ∉ insert 133970916977 largeWitnesses := by decide
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, largeCard]

theorem largeWitnesses19_subset : (largeWitnesses19 : Set ℕ) ⊆ inner 720719999 := by
  intro n hn
  change n ∈ largeWitnesses19 at hn
  simp only [largeWitnesses19, Finset.mem_insert] at hn
  rcases hn with rfl | rfl | hmem
  · exact inner_1378475156
  · exact inner_133970916977
  · exact largeInside hmem

/-- Lower bound for the non-squarefree fiber (no size cutoff). -/
theorem fiber_720719999_ge_34 : 34 ≤ (fiber 720719999).ncard := by
  have h := combined largeWitnesses19_subset
  rw [exactOuter Spectrum.Records.exact_records.2, largeWitnesses19_card] at h
  exact h

end A381803.Witnesses720M
