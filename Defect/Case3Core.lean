module

public import Defect.Case2Core

/-!
# Case 3 Core Structural Reduction & Closed-Form Strata Bounds

Proves:
1. `repeatBound_strata` (`p^2 ∣ n → (n / p).totient ≤ D n + 1`).
2. `two_odd_primes_half_bound` (`m.totient ≤ 2 * D n` when `m` misses 1 prime and has 2 odd primes).
3. `case3_rep_prime_le_127` and `case3_smooth_decomp` (every Case 3 `n` with `D n = 16799` factors as
   `n = u * q` with `u` 127-smooth, nonsquarefree, `ω(u) ≥ 2`, `q = 1 ∨ (q.Prime ∧ 127 < q)`,
   and `(u / p).totient * q.totient ≤ 16800` for every repeated prime `p ∣ u`).
4. `ValidFac`, `facTotient`, `facTau`, `blind_strata_sum`, `oneMissClosed_sound`, and `trivial_D_ub`.
-/

@[expose] public section

namespace A381803.Case3

open scoped BigOperators
open A381803.Strata
open A381803.Case2

/-! ### 1. Structural Reduction for Case 3 -/

def IsCase3 (n : ℕ) : Prop :=
  ¬Squarefree n ∧ 1 < n ∧
  (∀ p a, p.Prime → 2 ≤ a → n ≠ p ^ a) ∧
  (∀ p q a, p.Prime → q.Prime → p ≠ q → 2 ≤ a → n ≠ p ^ a * q)

theorem totient_le_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) : a.totient ≤ b.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr hb) (Nat.totient_dvd_of_dvd hab)

theorem repeatBound_strata {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hp2 : p ^ 2 ∣ n) :
    (n / p).totient ≤ D n + 1 := by
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide)) hp2
  have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  have hm_mem : n / p ∈ n.divisors.erase n := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    refine ⟨?_, Nat.div_dvd_of_dvd hpn, Nat.ne_of_gt hn_pos⟩
    have hlt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
    exact Nat.ne_of_lt hlt
  have hblind : (HitStratum n (n / p)).card = 1 := by
    apply hitStratum_card_blind hn hm_mem
    intro r hr hrn
    by_cases hrp : r = p
    · subst hrp
      rcases hp2 with ⟨c, hc⟩
      have hdiv : n / r = r * c := by
        rw [hc, pow_two, mul_assoc, Nat.mul_div_right _ hr.pos]
      exact ⟨c, hdiv⟩
    · have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).mpr hrp
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hrn)
  have htot := hit_add_miss_eq_totient (n := n) (m := n / p)
  have hle : (MissStratum n (n / p)).card ≤ D n := by
    rw [D_eq_sum_strata hn]
    exact Finset.single_le_sum (f := fun x => (MissStratum n x).card) (fun _ _ => Nat.zero_le _) hm_mem
  omega

theorem two_odd_primes_half_bound {n m q p₁ p₂ : ℕ} (hn : 1 < n) (hm : m ∈ n.divisors.erase n)
    (hq : q.Prime) (_hqn : q ∣ n) (hqm : ¬(q ∣ m))
    (huniq : ∀ r, r.Prime → r ∣ n → ¬(r ∣ m) → r = q)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hpne : p₁ ≠ p₂)
    (hp₁_odd : 2 < p₁) (hp₂_odd : 2 < p₂) (hp₁m : p₁ ∣ m) (hp₂m : p₂ ∣ m) :
    m.totient ≤ 2 * D n := by
  have hm' := hm
  rw [Finset.mem_erase, Nat.mem_divisors] at hm'
  have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm'.2.1 hn_pos
  have hm_ne0 : m ≠ 0 := Nat.ne_of_gt hm_pos
  set e := m.factorization p₁
  set A := p₁ ^ e
  set B := m / A
  have hA_dvd : A ∣ m := Nat.ordProj_dvd m p₁
  have hAB : A * B = m := Nat.mul_div_cancel' hA_dvd
  have hA_pos : 0 < A := pow_pos hp₁.pos e
  have hB_pos : 0 < B := Nat.pos_of_mul_pos_left (hAB ▸ hm_pos)
  have hcopAB : Nat.Coprime A B := by
    have hc : Nat.Coprime p₁ B := Nat.coprime_ordCompl hp₁ hm_ne0
    exact hc.pow_left e
  have he_pos : 0 < e := by
    have : p₁ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁, hp₁m, hm_ne0⟩
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
  have hp₁_dvd_A : p₁ ∣ A := dvd_pow_self p₁ (Nat.ne_of_gt he_pos)
  have hp₂_dvd_B : p₂ ∣ B := by
    have hcop_p2A : Nat.Coprime p₂ A := ((Nat.coprime_primes hp₂ hp₁).mpr hpne.symm).pow_right e
    exact hcop_p2A.dvd_of_dvd_mul_left (hAB.symm ▸ hp₂m)
  have h2_dvd_Atot : 2 ∣ A.totient := by
    have h2p1 : 2 ∣ p₁ - 1 := by
      rcases hp₁.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hd : p₁.totient ∣ A.totient := Nat.totient_dvd_of_dvd hp₁_dvd_A
    rw [Nat.totient_prime hp₁] at hd
    exact dvd_trans h2p1 hd
  have h2_dvd_Btot : 2 ∣ B.totient := by
    have h2p2 : 2 ∣ p₂ - 1 := by
      rcases hp₂.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hd : p₂.totient ∣ B.totient := Nat.totient_dvd_of_dvd hp₂_dvd_B
    rw [Nat.totient_prime hp₂] at hd
    exact dvd_trans h2p2 hd
  rcases h2_dvd_Atot with ⟨a, ha⟩
  rcases h2_dvd_Btot with ⟨b, hb⟩
  have ha_pos : 0 < a := by have := Nat.totient_pos.mpr hA_pos; omega
  have hb_pos : 0 < b := by have := Nat.totient_pos.mpr hB_pos; omega
  have hmtot : m.totient = 4 * (a * b) := by
    rw [← hAB, Nat.totient_mul hcopAB, ha, hb]; ring
  set E := m.totient / 2
  have hE_eq : E = 2 * a * b := by rw [show E = m.totient / 2 from rfl, hmtot, show 4 * (a * b) = 2 * (2 * a * b) by ring, Nat.mul_div_right _ (by decide)]
  have hE_pos : 0 < E := by rw [hE_eq]; exact Nat.mul_pos (Nat.mul_pos (by decide) ha_pos) hb_pos
  have hcop_qm : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have hcop_qA : Nat.Coprime q A := hcop_qm.coprime_dvd_right hA_dvd
  have hcop_qB : Nat.Coprime q B := hcop_qm.coprime_dvd_right ⟨A, by rw [mul_comm, hAB]⟩
  have hmodA : q ^ E ≡ 1 [MOD A] := by
    have h1 : q ^ A.totient ≡ 1 [MOD A] :=
      (zmod_pow_eq_one_iff hA_pos).mp (zmod_pow_totient_eq_one hA_pos hcop_qA)
    have hEA : E = A.totient * b := by rw [hE_eq, ha]
    rw [hEA, pow_mul]
    simpa using h1.pow b
  have hmodB : q ^ E ≡ 1 [MOD B] := by
    have h1 : q ^ B.totient ≡ 1 [MOD B] :=
      (zmod_pow_eq_one_iff hB_pos).mp (zmod_pow_totient_eq_one hB_pos hcop_qB)
    have hEB : E = B.totient * a := by rw [hE_eq, hb]; ring
    rw [hEB, pow_mul]
    simpa using h1.pow a
  have hmodm : q ^ E % m = 1 % m := by
    rw [← hAB]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcopAB).mp ⟨hmodA, hmodB⟩
  have hhit_le : (HitStratum n m).card ≤ E := by
    have h := hitStratum_card_le_prod_pow hn hm [(q, E)]
      (fun r hr hrn hrm => ⟨E, by rw [huniq r hr hrn hrm]; simp⟩)
      (fun qe hqe => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        subst hqe
        exact ⟨hE_pos, hmodm⟩)
    simpa using h
  have htot := hit_add_miss_eq_totient (n := n) (m := m)
  have hle : (MissStratum n m).card ≤ D n := by
    rw [D_eq_sum_strata hn]
    exact Finset.single_le_sum (f := fun x => (MissStratum n x).card) (fun _ _ => Nat.zero_le _) hm
  omega

private theorem prime_pow_eq_of_unique_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (honly : ∀ r, r.Prime → r ∣ n → r = p) : n = p ^ n.factorization p := by
  have hpf : n.primeFactors ⊆ {p} := by
    intro r hr
    rw [Finset.mem_singleton]
    have hr' := Nat.mem_primeFactors.mp hr
    exact honly r hr'.1 hr'.2.1
  have hprod := Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn)
  by_cases hmem : p ∈ n.primeFactors
  · have heq : n.primeFactors = {p} := Finset.Subset.antisymm hpf (Finset.singleton_subset_iff.mpr hmem)
    rw [heq, Finset.prod_singleton] at hprod
    exact hprod
  · have hemp : n.primeFactors = ∅ := by
      ext r; simp only [Finset.notMem_empty, iff_false]
      intro hr
      have := Finset.mem_singleton.mp (hpf hr)
      subst this; exact hmem hr
    rw [hemp, Finset.prod_empty] at hprod
    simp [hprod]

private theorem prime_pow_mul_eq_of_two_primes {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hp_dvd : p ∣ n) (hq_dvd : q ∣ n)
    (honly : ∀ r, r.Prime → r ∣ n → r = p ∨ r = q) :
    n = p ^ n.factorization p * q ^ n.factorization q := by
  have hne0 : n ≠ 0 := Nat.ne_of_gt hn
  have hpf : n.primeFactors = {p, q} := by
    ext r
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hrd, _⟩; exact honly r hr hrd
    · rintro (rfl | rfl)
      · exact ⟨hp, hp_dvd, hne0⟩
      · exact ⟨hq, hq_dvd, hne0⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hne0
  rw [hpf, Finset.prod_pair hne] at hprod
  exact hprod

theorem case3_rep_prime_le_127 {n p : ℕ} (hc3 : IsCase3 n) (hD : D n = 16799)
    (hp : p.Prime) (hp2 : p ^ 2 ∣ n) : p ≤ 127 := by
  rcases hc3 with ⟨_, hn1, hno1, hno2⟩
  have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn1
  by_contra hgt
  have hp131 : 131 ≤ p := by
    rcases (show p = 128 ∨ p = 129 ∨ p = 130 ∨ 131 ≤ p by omega) with rfl | rfl | rfl | h
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact h
  by_cases hother_rep : ∃ q, q.Prime ∧ q ≠ p ∧ q ^ 2 ∣ n
  · rcases hother_rep with ⟨q, hq, hqne, hq2⟩
    have hrb := repeatBound_strata hn1 hq hq2
    rw [hD] at hrb
    have hqn : q ∣ n := dvd_trans (dvd_pow_self q (by decide)) hq2
    have hp2_div : p ^ 2 ∣ n / q := by
      have hcop : Nat.Coprime (p ^ 2) q := ((Nat.coprime_primes hp hq).mpr hqne.symm).pow_left 2
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqn
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hp2)
    have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqn) hq.pos
    have htot_le : (p ^ 2).totient ≤ (n / q).totient := totient_le_of_dvd hnq_pos hp2_div
    rw [Nat.totient_prime_pow hp (by decide), pow_one] at htot_le
    have h17030 : 131 * 130 ≤ p * (p - 1) := Nat.mul_le_mul hp131 (by omega)
    omega
  · push Not at hother_rep
    -- n must have at least two other distinct prime factors q, r (both simple)
    have hex_q : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ p := by
      by_contra hnoq
      push Not at hnoq
      have heq := prime_pow_eq_of_unique_prime hn_pos hp hnoq
      have h2le : 2 ≤ n.factorization p := by
        have h1 := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp.pos 2)) (Nat.ne_of_gt hn_pos)).mpr hp2
        have h2 := h1 p
        simpa [hp.factorization] using h2
      exact hno1 p (n.factorization p) hp h2le heq
    rcases hex_q with ⟨q, hq, hqn, hqne⟩
    have hnq2 : ¬(q ^ 2 ∣ n) := hother_rep q hq hqne
    have hex_r : ∃ r, r.Prime ∧ r ∣ n ∧ r ≠ p ∧ r ≠ q := by
      by_contra hnor
      push Not at hnor
      have honly : ∀ r, r.Prime → r ∣ n → r = p ∨ r = q := by
        intro r hr hrn
        by_cases hrp : r = p
        · exact .inl hrp
        · exact .inr (hnor r hr hrn hrp)
      have heq := prime_pow_mul_eq_of_two_primes hn_pos hp hq hqne.symm
        (dvd_trans (dvd_pow_self p (by decide)) hp2) hqn honly
      have hfq1 : n.factorization q = 1 := by
        have hpos : 0 < n.factorization q := by
          have : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, Nat.ne_of_gt hn_pos⟩
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
        have hlt2 : n.factorization q < 2 := by
          by_contra hge2
          have : q ^ 2 ∣ n := by
            have hle : (q ^ 2).factorization ≤ n.factorization := by
              intro s
              by_cases hsq : s = q
              · subst hsq; simp [hq.factorization]; omega
              · simp [hq.factorization, hsq]
            exact (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hq.pos 2)) (Nat.ne_of_gt hn_pos)).mp hle
          exact hnq2 this
        omega
      have hfp2 : 2 ≤ n.factorization p := by
        have h1 := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp.pos 2)) (Nat.ne_of_gt hn_pos)).mpr hp2
        have h2 := h1 p
        simpa [hp.factorization] using h2
      rw [hfq1, pow_one] at heq
      exact hno2 p q (n.factorization p) hp hq hqne.symm hfp2 heq
    rcases hex_r with ⟨r, hr, hrn, hrnep, hrneq⟩
    -- Order {q, r} so the smaller is s (simple in n) and the larger is t (odd, ≥ 3)
    have hst : ∃ s t, s.Prime ∧ t.Prime ∧ s ∣ n ∧ t ∣ n ∧ s ≠ p ∧ t ≠ p ∧ s ≠ t ∧ 2 < t ∧ ¬(s ^ 2 ∣ n) := by
      rcases lt_or_gt_of_ne hrneq with hlt | hgt'
      · exact ⟨r, q, hr, hq, hrn, hqn, hrnep, hqne, hrneq, by have := hr.two_le; omega, hother_rep r hr hrnep⟩
      · exact ⟨q, r, hq, hr, hqn, hrn, hqne, hrnep, hrneq.symm, by have := hq.two_le; omega, hnq2⟩
    rcases hst with ⟨s, t, hs, ht, hsn, htn, hsnep, htnep, hsnet, ht_odd, hns2⟩
    set m := n / s
    have hsm : s * m = n := Nat.mul_div_cancel' hsn
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hsn) hs.pos
    have hm_mem : m ∈ n.divisors.erase n := by
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨Nat.ne_of_lt (Nat.div_lt_self hn_pos hs.one_lt), Nat.div_dvd_of_dvd hsn, Nat.ne_of_gt hn_pos⟩
    have hnsm : ¬(s ∣ m) := by
      rintro ⟨c, hc⟩
      exact hns2 ⟨c, by rw [← hsm, hc, pow_two, mul_assoc]⟩
    have huniq : ∀ x, x.Prime → x ∣ n → ¬(x ∣ m) → x = s := by
      intro x hx hxn hxnm
      by_contra hxs
      have hcop : Nat.Coprime x s := (Nat.coprime_primes hx hs).mpr hxs
      exact hxnm (hcop.dvd_of_dvd_mul_left (hsm.symm ▸ hxn))
    have hp2m : p ^ 2 ∣ m :=
      (((Nat.coprime_primes hp hs).mpr hsnep.symm).pow_left 2).dvd_of_dvd_mul_left (hsm.symm ▸ hp2)
    have hpm : p ∣ m := dvd_trans (dvd_pow_self p (by decide)) hp2m
    have htm : t ∣ m := ((Nat.coprime_primes ht hs).mpr hsnet.symm).dvd_of_dvd_mul_left (hsm.symm ▸ htn)
    have hhalf := two_odd_primes_half_bound hn1 hm_mem hs hsn hnsm huniq hp ht htnep.symm
      (by omega) ht_odd hpm htm
    rw [hD] at hhalf
    have hp2tm : p ^ 2 * t ∣ m :=
      (((Nat.coprime_primes hp ht).mpr htnep.symm).pow_left 2).mul_dvd_of_dvd_of_dvd hp2m htm
    have htot_le := totient_le_of_dvd hm_pos hp2tm
    rw [Nat.totient_mul (((Nat.coprime_primes hp ht).mpr htnep.symm).pow_left 2),
        Nat.totient_prime_pow hp (by decide), pow_one, Nat.totient_prime ht] at htot_le
    have hge : 131 * 130 * 2 ≤ p * (p - 1) * (t - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp131 (by omega)) (by omega)
    omega

private theorem prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) : p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

theorem case3_smooth_decomp {n : ℕ} (hc3 : IsCase3 n) (hD : D n = 16799) :
    ∃ u q : ℕ, n = u * q ∧ 0 < u ∧
      (∀ p, p.Prime → p ∣ u → p ≤ 127) ∧
      (∃ p, p.Prime ∧ p ^ 2 ∣ u) ∧
      (∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ∣ u ∧ p₂ ∣ u) ∧
      (q = 1 ∨ (q.Prime ∧ 127 < q)) ∧
      (∀ p, p.Prime → p ^ 2 ∣ u → (u / p).totient * q.totient ≤ 16800) ∧
      (q = 1 → IsCase3 u) := by
  have hc3' := hc3
  rcases hc3 with ⟨hnsq, hn1, hno1, hno2⟩
  have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn1
  have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  set u := ∏ p ∈ n.primeFactors.filter (· ≤ 127), p ^ n.factorization p
  set q := ∏ p ∈ n.primeFactors.filter (fun p => ¬(p ≤ 127)), p ^ n.factorization p
  have hnuq : n = u * q := by
    have h1 := Nat.prod_primeFactors_pow_factorization hn_ne0
    rw [h1]
    exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ≤ 127) (fun p => p ^ n.factorization p)).symm
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hnuq ▸ hn_pos)
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left (hnuq ▸ hn_pos)
  have hu_smooth : ∀ p, p.Prime → p ∣ u → p ≤ 127 := by
    intro p hp hpu
    have hmem : ∃ r ∈ n.primeFactors.filter (· ≤ 127), p ∣ r ^ n.factorization r :=
      prime_dvd_finset_prod hp _ _ hpu
    rcases hmem with ⟨r, hr, hpr⟩
    rw [Finset.mem_filter] at hr
    have hrp := (Nat.mem_primeFactors.mp hr.1).1
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpr)
    exact heq ▸ hr.2
  have hq_gt : ∀ p, p.Prime → p ∣ q → 127 < p := by
    intro p hp hpq
    have hmem : ∃ r ∈ n.primeFactors.filter (fun x => ¬(x ≤ 127)), p ∣ r ^ n.factorization r :=
      prime_dvd_finset_prod hp _ _ hpq
    rcases hmem with ⟨r, hr, hpr⟩
    rw [Finset.mem_filter] at hr
    have hrp := (Nat.mem_primeFactors.mp hr.1).1
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpr)
    have : ¬(p ≤ 127) := heq ▸ hr.2
    omega
  have hcop_uq : Nat.Coprime u q :=
    Nat.coprime_of_dvd fun p hp hpu hpq => by
      have h1 := hu_smooth p hp hpu
      have h2 := hq_gt p hp hpq
      omega
  -- Extract a repeated prime p₀ of n; it must be ≤ 127 so p₀^2 ∣ u
  have hex_rep : ∃ p, p.Prime ∧ p ^ 2 ∣ n := by
    by_contra hnorep
    push Not at hnorep
    apply hnsq
    intro x hx
    rcases eq_or_ne x 1 with rfl | hx1
    · exact isUnit_one
    · exfalso
      obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
      have hp2x : p ^ 2 ∣ x * x := by rw [pow_two]; exact Nat.mul_dvd_mul hpx hpx
      exact hnorep p hp (dvd_trans hp2x hx)
  rcases hex_rep with ⟨p₀, hp₀, hp₀2⟩
  have hp₀_le : p₀ ≤ 127 := case3_rep_prime_le_127 hc3' hD hp₀ hp₀2
  have hp₀2_u : p₀ ^ 2 ∣ u := by
    have hcop : Nat.Coprime (p₀ ^ 2) q :=
      (Nat.coprime_of_dvd fun r hr hrp hrq => by
        have : r = p₀ := (Nat.prime_dvd_prime_iff_eq hr hp₀).mp hrp
        have := hq_gt r hr hrq; omega).pow_left 2
    exact hcop.dvd_of_dvd_mul_right (hnuq.symm ▸ hp₀2)
  -- Show q = 1 ∨ (q.Prime ∧ 127 < q)
  have hq_case : q = 1 ∨ (q.Prime ∧ 127 < q) := by
    rcases eq_or_ne q 1 with hq1 | hq1
    · exact .inl hq1
    · right
      obtain ⟨q₁, hq₁, hq₁q⟩ := Nat.exists_prime_and_dvd hq1
      have hq₁_gt : 127 < q₁ := hq_gt q₁ hq₁ hq₁q
      have hq₁n : q₁ ∣ n := hnuq ▸ dvd_mul_of_dvd_right hq₁q u
      have hnq₁2 : ¬(q₁ ^ 2 ∣ n) := fun h => by
        have := case3_rep_prime_le_127 hc3' hD hq₁ h; omega
      have honly_q₁ : ∀ r, r.Prime → r ∣ q → r = q₁ := by
        intro r hr hrq
        by_contra hrne
        have hr_gt : 127 < r := hq_gt r hr hrq
        have hq₁_131 : 131 ≤ q₁ := by
          rcases (show q₁ = 128 ∨ q₁ = 129 ∨ q₁ = 130 ∨ 131 ≤ q₁ by omega) with rfl | rfl | rfl | h
          · exact absurd hq₁ (by decide)
          · exact absurd hq₁ (by decide)
          · exact absurd hq₁ (by decide)
          · exact h
        have hr_131 : 131 ≤ r := by
          rcases (show r = 128 ∨ r = 129 ∨ r = 130 ∨ 131 ≤ r by omega) with rfl | rfl | rfl | h
          · exact absurd hr (by decide)
          · exact absurd hr (by decide)
          · exact absurd hr (by decide)
          · exact h
        have hrb := repeatBound_strata hn1 hp₀ hp₀2
        rw [hD] at hrb
        have hp₀n : p₀ ∣ n := dvd_trans (dvd_pow_self p₀ (by decide)) hp₀2
        have hcop_qr : Nat.Coprime q₁ r := (Nat.coprime_primes hq₁ hr).mpr (Ne.symm hrne)
        have hqr_q : q₁ * r ∣ q := hcop_qr.mul_dvd_of_dvd_of_dvd hq₁q hrq
        have hqr_np0 : q₁ * r ∣ n / p₀ := by
          have hcop_p0 : Nat.Coprime (q₁ * r) p₀ :=
            ((Nat.coprime_primes hq₁ hp₀).mpr (by omega)).mul_left ((Nat.coprime_primes hr hp₀).mpr (by omega))
          have hmul : p₀ * (n / p₀) = n := Nat.mul_div_cancel' hp₀n
          exact hcop_p0.dvd_of_dvd_mul_left (hmul.symm ▸ hnuq ▸ dvd_mul_of_dvd_right hqr_q u)
        have htot_le := totient_le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn_pos hp₀n) hp₀.pos) hqr_np0
        rw [Nat.totient_mul hcop_qr, Nat.totient_prime hq₁, Nat.totient_prime hr] at htot_le
        have hge : 130 * 131 ≤ (q₁ - 1) * (r - 1) := by
          rcases lt_or_gt_of_ne hrne with hlt | hgt'
          · rw [mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
          · exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have hq_eq_pow := prime_pow_eq_of_unique_prime hq_pos hq₁ honly_q₁
      have hfq : q.factorization q₁ = 1 := by
        have hpos : 0 < q.factorization q₁ := by
          have : q₁ ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₁, hq₁q, Nat.ne_of_gt hq_pos⟩
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
        have hlt2 : q.factorization q₁ < 2 := by
          by_contra hge2
          have hq₁2_q : q₁ ^ 2 ∣ q := by
            rw [hq_eq_pow]; exact Nat.pow_dvd_pow q₁ (by omega)
          exact hnq₁2 (hnuq ▸ dvd_mul_of_dvd_right hq₁2_q u)
        omega
      rw [hfq, pow_one] at hq_eq_pow
      rw [hq_eq_pow]
      exact ⟨hq₁, hq₁_gt⟩
  -- Show ω(u) ≥ 2
  have hu_two : ∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ∣ u ∧ p₂ ∣ u := by
    by_contra hno_two
    push Not at hno_two
    have honly : ∀ r, r.Prime → r ∣ u → r = p₀ := by
      intro r hr hru
      by_contra hrne
      exact hno_two p₀ r hp₀ hr (Ne.symm hrne) (dvd_trans (dvd_pow_self p₀ (by decide)) hp₀2_u) hru
    have hu_pow := prime_pow_eq_of_unique_prime hu_pos hp₀ honly
    have ha2 : 2 ≤ u.factorization p₀ := by
      have h1 := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (pow_pos hp₀.pos 2)) (Nat.ne_of_gt hu_pos)).mpr hp₀2_u
      have h2 := h1 p₀
      simpa [hp₀.factorization] using h2
    rcases hq_case with hq1 | ⟨hqpr, hqgt⟩
    · rw [hq1, mul_one, hu_pow] at hnuq
      exact hno1 p₀ (u.factorization p₀) hp₀ ha2 hnuq
    · rw [hu_pow] at hnuq
      exact hno2 p₀ q (u.factorization p₀) hp₀ hqpr (by omega) ha2 hnuq
  -- Repeat bound on u * q
  have hrb_all : ∀ p, p.Prime → p ^ 2 ∣ u → (u / p).totient * q.totient ≤ 16800 := by
    intro p hp hp2u
    have hpu : p ∣ u := dvd_trans (dvd_pow_self p (by decide)) hp2u
    have hp2n : p ^ 2 ∣ n := hnuq ▸ dvd_mul_of_dvd_left hp2u q
    have hrb := repeatBound_strata hn1 hp hp2n
    rw [hD] at hrb
    have hdiv_eq : n / p = (u / p) * q := by
      rw [hnuq, mul_comm u q, Nat.mul_div_assoc q hpu, mul_comm]
    have hcop_div : Nat.Coprime (u / p) q := hcop_uq.coprime_dvd_left (Nat.div_dvd_of_dvd hpu)
    rw [hdiv_eq, Nat.totient_mul hcop_div] at hrb
    exact hrb
  refine ⟨u, q, hnuq, hu_pos, hu_smooth, ⟨p₀, hp₀, hp₀2_u⟩, hu_two, hq_case, hrb_all, ?_⟩
  intro hq1
  rw [hq1, mul_one] at hnuq
  exact hnuq ▸ hc3'

/-! ### 2. Valid Factorizations, Totient, Divisor Count, and Blind/1-Missing Closed-Form Bounds -/

def ValidFac (fac : List (ℕ × ℕ)) : Prop :=
  (∀ pe ∈ fac, pe.1.Prime ∧ 0 < pe.2) ∧ (fac.map Prod.fst).Nodup

def facTotient : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ (e - 1) * (p - 1) * facTotient rest

def facTau : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => (e + 1) * facTau rest

def facPhiRad : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: rest => (p - 1) * facPhiRad rest

def facK : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ (e - 1) * facK rest

def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => sigmaPow p k + p ^ (k + 1)

def facSigmaK : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => sigmaPow p (e - 1) * facSigmaK rest

def facTauK : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => e * facTauK rest

theorem facProd_pos {fac : List (ℕ × ℕ)} (hf : ValidFac fac) : 0 < facProd fac := by
  induction fac with
  | nil => simp [facProd]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hp := (hf.1 (p, e) List.mem_cons_self).1
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    exact Nat.mul_pos (pow_pos hp.pos e) (ih hrest)

theorem coprime_head_facProd {p e : ℕ} {rest : List (ℕ × ℕ)} (hf : ValidFac ((p, e) :: rest)) :
    Nat.Coprime (p ^ e) (facProd rest) := by
  have hp : p.Prime := (hf.1 (p, e) List.mem_cons_self).1
  have hnot : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
  have hrest_pr : ∀ x ∈ rest, x.1.Prime := fun x hx => (hf.1 x (List.mem_cons.mpr (.inr hx))).1
  have hndvd : ¬(p ∣ facProd rest) := by
    intro hd
    obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac rest hrest_pr p hp hd
    exact hnot (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
  exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e

theorem facTotient_eq {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    facTotient fac = (facProd fac).totient := by
  induction fac with
  | nil => simp [facTotient, facProd]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    simp only [facTotient, facProd]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hpe.1 hpe.2, ih hrest]

theorem facTau_eq {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    facTau fac = (facProd fac).divisors.card := by
  induction fac with
  | nil => simp [facTau, facProd]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    have hpos_r := facProd_pos hrest
    have hpos_p : 0 < p ^ e := pow_pos hpe.1.pos e
    have hdiv_mul : (p ^ e * facProd rest).divisors =
        ((p ^ e).divisors ×ˢ (facProd rest).divisors).image (fun x => x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hd, _⟩
        rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
        exact ⟨a, b, ⟨⟨ha, Nat.ne_of_gt hpos_p⟩, ⟨hb, Nat.ne_of_gt hpos_r⟩⟩, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨Nat.mul_dvd_mul ha hb, Nat.ne_of_gt (Nat.mul_pos hpos_p hpos_r)⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
        (↑((p ^ e).divisors ×ˢ (facProd rest).divisors) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      dsimp only at heq
      have hc1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
      have hc2 : Nat.Coprime a₂ b₁ := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
      have ha : a₁ = a₂ := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
        (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
      subst ha
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h1.1.1 hpos_p
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
    simp only [facTau, facProd]
    rw [hdiv_mul, Finset.card_image_of_injOn hinj, Finset.card_product,
        Nat.divisors_prime_pow hpe.1, Finset.card_map, Finset.card_range, ih hrest]

theorem trivial_D_ub {n : ℕ} (hn : 1 < n) :
    D n + (n.divisors.card - 1) + n.totient ≤ n := by
  have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  have hmem_n : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, Nat.ne_of_gt hn_pos⟩
  have hcard : (n.divisors.erase n).card = n.divisors.card - 1 := Finset.card_erase_of_mem hmem_n
  have hsum_tot : ∑ m ∈ n.divisors.erase n, m.totient + n.totient = n := by
    rw [Finset.sum_erase_add _ _ hmem_n, Nat.sum_totient]
  have hsum_hit : (n.divisors.erase n).card ≤ ∑ m ∈ n.divisors.erase n, (HitStratum n m).card := by
    calc (n.divisors.erase n).card = ∑ _m ∈ n.divisors.erase n, (1 : ℕ) := by simp
      _ ≤ ∑ m ∈ n.divisors.erase n, (HitStratum n m).card :=
          Finset.sum_le_sum fun m hm => hitStratum_card_pos hn hm
  have hpart : D n + ∑ m ∈ n.divisors.erase n, (HitStratum n m).card =
      ∑ m ∈ n.divisors.erase n, m.totient := by
    rw [D_eq_sum_strata hn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hit_add_miss_eq_totient (n := n) (m := m)
    omega
  omega

/-! ### 3. Half-Lambda Theorem (Zero-LCM Closed-Form 1-Missing Bounds) -/

def halfLam (p f : ℕ) : ℕ :=
  if p == 2 then (if f ≤ 2 then 1 else 2 ^ (f - 3))
  else p ^ (f - 1) * ((p - 1) / 2)

def shPe (p e : ℕ) : ℕ :=
  if p == 2 then
    if e == 1 then 1
    else if e == 2 then 2
    else 2 ^ (e - 2) + 1
  else (p ^ e - 1) / 2

theorem sum_halfLam_eq_shPe {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∑ f ∈ Finset.Icc 1 e, halfLam p f = shPe p e := by
  by_cases hp2 : p = 2
  · subst hp2
    have haux : ∀ k : ℕ, 0 < k → ∑ f ∈ Finset.Icc 1 k, halfLam 2 f = shPe 2 k := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · decide
        · rcases Nat.eq_or_lt_of_le hkpos with rfl | hk2
          · decide
          · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_insert hnot, ih hkpos]
            rcases Nat.eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
            · decide
            · simp only [halfLam, shPe, beq_self_eq_true, ↓reduceIte]
              have h1 : ¬(k + 1 ≤ 2) := by omega
              have h2 : (k == 1) = false := beq_false_of_ne (by omega)
              have h3 : (k == 2) = false := beq_false_of_ne (by omega)
              have h4 : (k + 1 == 1) = false := beq_false_of_ne (by omega)
              have h5 : (k + 1 == 2) = false := beq_false_of_ne (by omega)
              simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
              have hexp : 2 ^ (k + 1 - 2) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
                rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
              have heq1 : k + 1 - 3 = k - 2 := by omega
              rw [heq1, hexp]; omega
    exact haux e he
  · have hbeq : (p == 2) = false := beq_false_of_ne hp2
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | ho
      · exact absurd rfl hp2
      · exact ho
    have h2mul : 2 * ∑ f ∈ Finset.Icc 1 e, halfLam p f = p ^ e - 1 := by
      rw [Finset.mul_sum]
      have hterm : ∀ f ∈ Finset.Icc 1 e, 2 * halfLam p f = (p ^ f).totient := by
        intro f hf
        rw [Finset.mem_Icc] at hf
        simp only [halfLam, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.totient_prime_pow hp (by omega)]
        have hpm1 : 2 * ((p - 1) / 2) = p - 1 := by omega
        calc 2 * (p ^ (f - 1) * ((p - 1) / 2)) = p ^ (f - 1) * (2 * ((p - 1) / 2)) := by ring
          _ = p ^ (f - 1) * (p - 1) := by rw [hpm1]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 e := by simp
      have htot_all : 1 + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient = p ^ e := by
        have h0 : (p ^ 0).totient = 1 := by simp
        calc 1 + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient
            = (p ^ 0).totient + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient := by rw [h0]
          _ = ∑ f ∈ Finset.range (e + 1), (p ^ f).totient := by rw [hsplit, Finset.sum_insert h0not]
          _ = ∑ d ∈ (p ^ e).divisors, d.totient := by rw [Nat.divisors_prime_pow hp, Finset.sum_map]; rfl
          _ = p ^ e := Nat.sum_totient (p ^ e)
      omega
    simp only [shPe, hbeq, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem pow_two_pow_mod_two_pow {a : ℕ} (ha : a % 2 = 1) :
    ∀ k : ℕ, a ^ (2 ^ (k + 1)) % (2 ^ (k + 3)) = 1 := by
  intro k
  induction k with
  | zero =>
    have hmod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    rw [show 2 ^ (0 + 1) = 2 by rfl, show 2 ^ (0 + 3) = 8 by rfl, Nat.pow_mod]
    rcases hmod8 with h | h | h | h <;> rw [h]
  | succ k ih =>
    set M := 2 ^ (k + 3)
    set x := a ^ (2 ^ (k + 1))
    have hMpos : 1 < M := one_lt_pow₀ (by decide) (by omega)
    have hx_eq : x = (x / M) * M + 1 := by
      have hdm := Nat.div_add_mod x M
      rw [ih, mul_comm M (x / M)] at hdm
      omega
    set c := x / M
    have hsq : a ^ (2 ^ (k + 1 + 1)) = x * x := by
      rw [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) by rw [pow_succ]; ring, pow_add]
    have h2M : 2 ^ (k + 1 + 3) = 2 * M := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
    have h2dvdM : 2 ∣ M := dvd_pow_self 2 (by omega)
    rcases h2dvdM with ⟨M2, hM2⟩
    rw [hsq, hx_eq, h2M]
    have hexp : (c * M + 1) * (c * M + 1) = 1 + (2 * M) * (c + c * c * M2) := by
      have : M = 2 * M2 := hM2
      nlinarith
    rw [hexp, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem pow_two_halfLam_prime_pow {a p f : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hcop : Nat.Coprime a (p ^ f)) :
    a ^ (2 * halfLam p f) ≡ 1 [MOD p ^ f] := by
  by_cases hp2 : p = 2
  · subst hp2
    have haodd : a % 2 = 1 := by
      have hc2 : Nat.Coprime a 2 := hcop.coprime_dvd_right (dvd_pow_self 2 (Nat.ne_of_gt hf))
      have hnd : ¬(2 ∣ a) := fun hd => by
        have := Nat.dvd_gcd hd (dvd_refl 2); rw [hc2.gcd_eq_one] at this; omega
      omega
    simp only [halfLam, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i hle2
      rcases (show f = 1 ∨ f = 2 by omega) with rfl | rfl
      · change a ^ 2 % 2 = 1 % 2
        rw [Nat.pow_mod, haodd]
      · change a ^ 2 % 4 = 1 % 4
        have hm4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rw [Nat.pow_mod]; rcases hm4 with h | h <;> rw [h]
    · rename_i hgt2
      have hf3 : 3 ≤ f := by omega
      have heq1 : 2 * 2 ^ (f - 3) = 2 ^ ((f - 3) + 1) := by rw [pow_succ']
      have heq2 : 2 ^ f = 2 ^ ((f - 3) + 3) := congrArg (2 ^ ·) (by omega)
      change a ^ (2 * 2 ^ (f - 3)) % 2 ^ f = 1 % 2 ^ f
      rw [heq1, heq2, pow_two_pow_mod_two_pow haodd (f - 3)]
      exact (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
  · have hbeq : (p == 2) = false := beq_false_of_ne hp2
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | ho
      · exact absurd rfl hp2
      · exact ho
    simp only [halfLam, hbeq, Bool.false_eq_true, ↓reduceIte]
    have hpm1 : 2 * ((p - 1) / 2) = p - 1 := by omega
    have htot : 2 * (p ^ (f - 1) * ((p - 1) / 2)) = (p ^ f).totient := by
      rw [Nat.totient_prime_pow hp hf]
      calc 2 * (p ^ (f - 1) * ((p - 1) / 2)) = p ^ (f - 1) * (2 * ((p - 1) / 2)) := by ring
        _ = p ^ (f - 1) * (p - 1) := by rw [hpm1]
    rw [htot]
    exact (zmod_pow_eq_one_iff (pow_pos hp.pos f)).mp (zmod_pow_totient_eq_one (pow_pos hp.pos f) hcop)

theorem halfLam_pos {p f : ℕ} (hp : p.Prime) : 0 < halfLam p f := by
  unfold halfLam
  by_cases hp2 : p = 2
  · subst hp2
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · exact Nat.zero_lt_one
    · exact pow_pos (by decide) _
  · have hbeq : (p == 2) = false := beq_false_of_ne hp2
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact Nat.mul_pos (pow_pos hp.pos _) (by omega)

/-! ### 4. Full Positive-Exponent Divisor Enumeration & Closed-Form Bounds -/

/-- All divisors of `fac` with EVERY prime having exponent `1 ≤ f_i ≤ e_i`. -/
def fullDivs : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p, e) :: rest =>
    let ds := fullDivs rest
    ((Finset.Icc 1 e) ×ˢ ds).image (fun x => p ^ x.1 * x.2)

theorem mem_fullDivs {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∀ m, m ∈ fullDivs fac ↔ m ∣ facProd fac ∧ ∀ pe ∈ fac, pe.1 ∣ m := by
  induction fac with
  | nil =>
    intro m
    simp only [fullDivs, facProd, Finset.mem_singleton, List.not_mem_nil, false_implies,
      implies_true, and_true, Nat.dvd_one]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    have hnot : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
    intro m
    simp only [fullDivs, facProd, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨f, d, ⟨⟨hf1, hfe⟩, hdmem⟩, rfl⟩
      obtain ⟨hdvd, hdall⟩ := (ih hrest d).mp hdmem
      refine ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow p hfe) hdvd, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d
      · exact dvd_mul_of_dvd_right (hdall x hxr) (p ^ f)
    · rintro ⟨hmdvd, hmall⟩
      rcases Nat.dvd_mul.mp hmdvd with ⟨a, b, ha, hb, rfl⟩
      obtain ⟨f, hfe, rfl⟩ := (Nat.dvd_prime_pow hpe.1).mp ha
      have hf1 : 1 ≤ f := by
        have hpm := hmall (p, e) List.mem_cons_self
        rcases Nat.eq_zero_or_pos f with rfl | hpos
        · exfalso
          simp only [pow_zero, one_mul] at hpm
          have hpnr : ¬(p ∣ facProd rest) := by
            intro hpr
            obtain ⟨x, hx, rfl⟩ := mem_primesOfFac rest (fun y hy => (hrest.1 y hy).1) p hpe.1 hpr
            exact hnot (List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact hpnr (dvd_trans hpm hb)
        · exact hpos
      have hb_all : ∀ x ∈ rest, x.1 ∣ b := by
        intro x hx
        have hxm := hmall x (List.mem_cons.mpr (.inr hx))
        have hxpr := (hrest.1 x hx).1
        have hxne : x.1 ≠ p := fun h => hnot (h ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hcop_x : Nat.Coprime x.1 (p ^ f) := ((Nat.coprime_primes hxpr hpe.1).mpr hxne).pow_right f
        exact hcop_x.dvd_of_dvd_mul_left hxm
      exact ⟨f, b, ⟨⟨hf1, hfe⟩, (ih hrest b).mpr ⟨hb, hb_all⟩⟩, rfl⟩

private theorem fullDivs_inj {p e : ℕ} {rest : List (ℕ × ℕ)} (hf : ValidFac ((p, e) :: rest)) :
    Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2) (↑((Finset.Icc 1 e) ×ˢ fullDivs rest) : Set (ℕ × ℕ)) := by
  have hpe := hf.1 (p, e) List.mem_cons_self
  have hrest : ValidFac rest :=
    ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
  have hcop := coprime_head_facProd hf
  rintro ⟨f₁, d₁⟩ h1 ⟨f₂, d₂⟩ h2 heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at h1 h2
  have hd1 := ((mem_fullDivs hrest d₁).mp h1.2).1
  have hd2 := ((mem_fullDivs hrest d₂).mp h2.2).1
  dsimp only at heq
  have hc1 : Nat.Coprime (p ^ f₁) d₂ :=
    (hcop.coprime_dvd_left (Nat.pow_dvd_pow p h1.1.2)).coprime_dvd_right hd2
  have hc2 : Nat.Coprime (p ^ f₂) d₁ :=
    (hcop.coprime_dvd_left (Nat.pow_dvd_pow p h2.1.2)).coprime_dvd_right hd1
  have hpow : p ^ f₁ = p ^ f₂ := Nat.dvd_antisymm
    (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
    (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
  have hf_eq : f₁ = f₂ := Nat.pow_right_injective hpe.1.two_le hpow
  subst hf_eq
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hpe.1.pos f₁) heq)

theorem fullDivs_card {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    (fullDivs fac).card = facTauK fac := by
  induction fac with
  | nil => simp [fullDivs, facTauK]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    simp only [fullDivs, facTauK]
    rw [Finset.card_image_of_injOn (fullDivs_inj hf), Finset.card_product, Nat.card_Icc, ih hrest]
    simp

private theorem sum_totient_Icc {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient = (p - 1) * sigmaPow p (e - 1) := by
  have haux : ∀ k : ℕ, ∑ f ∈ Finset.Icc 1 (k + 1), (p ^ f).totient = (p - 1) * sigmaPow p k := by
    intro k
    induction k with
    | zero =>
      have hset : Finset.Icc 1 1 = {1} := by decide
      rw [hset, Finset.sum_singleton, pow_one, Nat.totient_prime hp, sigmaPow, mul_one]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 + 1 ∉ Finset.Icc 1 (k + 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih, Nat.totient_prime_pow hp (by omega), sigmaPow]
      have : k + 1 + 1 - 1 = k + 1 := by omega
      rw [this]; ring
  have hk := haux (e - 1)
  rwa [show e - 1 + 1 = e by omega] at hk

private theorem sum_totient_Icc_eq_pow_sub_one {p e : ℕ} (hp : p.Prime) :
    ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient = p ^ e - 1 := by
  have hsplit : Finset.range (e + 1) = insert 0 (Finset.Icc 1 e) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 e := by simp
  have h0 : (p ^ 0).totient = 1 := by simp
  have htot_all : 1 + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient = p ^ e := by
    calc 1 + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient
        = (p ^ 0).totient + ∑ f ∈ Finset.Icc 1 e, (p ^ f).totient := by rw [h0]
      _ = ∑ f ∈ Finset.range (e + 1), (p ^ f).totient := by rw [hsplit, Finset.sum_insert h0not]
      _ = ∑ d ∈ (p ^ e).divisors, d.totient := by rw [Nat.divisors_prime_pow hp, Finset.sum_map]; rfl
      _ = p ^ e := Nat.sum_totient (p ^ e)
  omega

theorem fullDivs_sum_totient {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∑ m ∈ fullDivs fac, m.totient = facPhiRad fac * facSigmaK fac := by
  induction fac with
  | nil => simp [fullDivs, facPhiRad, facSigmaK]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    simp only [fullDivs, facPhiRad, facSigmaK]
    rw [Finset.sum_image (fullDivs_inj hf), Finset.sum_product]
    have hmul : ∀ f ∈ Finset.Icc 1 e,
        ∑ d ∈ fullDivs rest, (p ^ f * d).totient = (p ^ f).totient * ∑ d ∈ fullDivs rest, d.totient := by
      intro f hf_mem
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := ((mem_fullDivs hrest d).mp hd).1
      have hcf : Nat.Coprime (p ^ f) d :=
        (hcop.coprime_dvd_left (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hf_mem).2)).coprime_dvd_right hdvd
      exact Nat.totient_mul hcf
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, sum_totient_Icc hpe.1 hpe.2, ih hrest]
    ring

theorem fullDivs_sum_totient_eq_prod {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∑ m ∈ fullDivs fac, m.totient = (fac.map (fun pe => pe.1 ^ pe.2 - 1)).prod := by
  induction fac with
  | nil => simp [fullDivs]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    simp only [fullDivs, List.map_cons, List.prod_cons]
    rw [Finset.sum_image (fullDivs_inj hf), Finset.sum_product]
    have hmul : ∀ f ∈ Finset.Icc 1 e,
        ∑ d ∈ fullDivs rest, (p ^ f * d).totient = (p ^ f).totient * ∑ d ∈ fullDivs rest, d.totient := by
      intro f hf_mem
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := ((mem_fullDivs hrest d).mp hd).1
      have hcf : Nat.Coprime (p ^ f) d :=
        (hcop.coprime_dvd_left (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hf_mem).2)).coprime_dvd_right hdvd
      exact Nat.totient_mul hcf
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, sum_totient_Icc_eq_pow_sub_one hpe.1, ih hrest]

theorem facPhiRad_mul_facK {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    facPhiRad fac * facK fac = (facProd fac).totient := by
  rw [← facTotient_eq hf]
  induction fac with
  | nil => simp [facPhiRad, facK, facTotient]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    simp only [facPhiRad, facK, facTotient]
    rw [← ih hrest]; ring

/-- Blind strata of `u = facProd fac`: `fullDivs fac` minus `u` itself. -/
def blindDivs (fac : List (ℕ × ℕ)) : Finset ℕ := (fullDivs fac).erase (facProd fac)

theorem facProd_mem_fullDivs {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    facProd fac ∈ fullDivs fac := by
  rw [mem_fullDivs hf]
  refine ⟨dvd_refl _, fun pe hpe => ?_⟩
  have hpos := (hf.1 pe hpe).2
  clear hf
  induction fac with
  | nil => simp at hpe
  | cons x rest ih =>
    rcases List.mem_cons.mp hpe with rfl | hxr
    · simp only [facProd]
      exact dvd_mul_of_dvd_left (dvd_pow_self pe.1 (Nat.ne_of_gt hpos)) _
    · simp only [facProd]
      exact dvd_mul_of_dvd_right (ih hxr) _

theorem blindDivs_card {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    (blindDivs fac).card = facTauK fac - 1 := by
  unfold blindDivs
  rw [Finset.card_erase_of_mem (facProd_mem_fullDivs hf), fullDivs_card hf]

theorem blindDivs_sum_totient {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∑ m ∈ blindDivs fac, m.totient = facPhiRad fac * (facSigmaK fac - facK fac) := by
  unfold blindDivs
  have h1 := Finset.sum_erase_add (fullDivs fac) Nat.totient (facProd_mem_fullDivs hf)
  rw [fullDivs_sum_totient hf, ← facPhiRad_mul_facK hf] at h1
  have hle : facK fac ≤ facSigmaK fac := by
    have hphi_pos : 0 < facPhiRad fac := by
      clear h1
      induction fac with
      | nil => simp [facPhiRad]
      | cons pe rest ih =>
        rcases pe with ⟨p, e⟩
        have hp := (hf.1 (p, e) List.mem_cons_self).1
        have hrest : ValidFac rest :=
          ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
        simp only [facPhiRad]
        exact Nat.mul_pos (by have := hp.two_le; omega) (ih hrest)
    have hmul : facPhiRad fac * facK fac ≤ facPhiRad fac * facSigmaK fac := by omega
    exact Nat.le_of_mul_le_mul_left hmul hphi_pos
  have hsub : facPhiRad fac * (facSigmaK fac - facK fac) + facPhiRad fac * facK fac =
      facPhiRad fac * facSigmaK fac := by
    rw [← mul_add, Nat.sub_add_cancel hle]
  omega

theorem blind_strata_sum {fac : List (ℕ × ℕ)} (hf : ValidFac fac) {v : ℕ} (hv : 0 < v)
    (hcop : Nat.Coprime (facProd fac) v) (hgt1 : 1 < facProd fac * v) :
    ∑ d ∈ blindDivs fac, (MissStratum (facProd fac * v) (d * v)).card + (facTauK fac - 1) =
      facPhiRad fac * (facSigmaK fac - facK fac) * v.totient := by
  have hu_pos : 0 < facProd fac := facProd_pos hf
  have hprod_pos : 0 < facProd fac * v := Nat.mul_pos hu_pos hv
  have hterm : ∀ d ∈ blindDivs fac, (MissStratum (facProd fac * v) (d * v)).card + 1 = d.totient * v.totient := by
    intro d hd
    have hd' := Finset.mem_erase.mp hd
    have hfull := (mem_fullDivs hf d).mp hd'.2
    have hmem : d * v ∈ (facProd fac * v).divisors.erase (facProd fac * v) := by
      rw [Finset.mem_erase, Nat.mem_divisors]
      refine ⟨fun h => hd'.1 (Nat.eq_of_mul_eq_mul_right hv h), Nat.mul_dvd_mul_right hfull.1 v,
        Nat.ne_of_gt hprod_pos⟩
    have hhit : (HitStratum (facProd fac * v) (d * v)).card = 1 := by
      apply hitStratum_card_blind hgt1 hmem
      intro r hr hrn
      rcases hr.dvd_mul.mp hrn with hru | hrv
      · obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac (fun x hx => (hf.1 x hx).1) r hr hru
        exact dvd_mul_of_dvd_left (hfull.2 pe hpe) v
      · exact dvd_mul_of_dvd_right hrv d
    have htot := hit_add_miss_eq_totient (n := facProd fac * v) (m := d * v)
    rw [hhit, Nat.totient_mul (hcop.coprime_dvd_left hfull.1)] at htot
    omega
  have hcard := blindDivs_card hf
  calc ∑ d ∈ blindDivs fac, (MissStratum (facProd fac * v) (d * v)).card + (facTauK fac - 1)
      = ∑ d ∈ blindDivs fac, (MissStratum (facProd fac * v) (d * v)).card +
          ∑ _d ∈ blindDivs fac, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    _ = ∑ d ∈ blindDivs fac, ((MissStratum (facProd fac * v) (d * v)).card + 1) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ d ∈ blindDivs fac, (d.totient * v.totient) := Finset.sum_congr rfl hterm
    _ = (∑ d ∈ blindDivs fac, d.totient) * v.totient := (Finset.sum_mul ..).symm
    _ = facPhiRad fac * (facSigmaK fac - facK fac) * v.totient := by rw [blindDivs_sum_totient hf]

theorem blind_le_D {fac : List (ℕ × ℕ)} (hf : ValidFac fac) {v : ℕ} (hv : 0 < v)
    (hcop : Nat.Coprime (facProd fac) v) (hgt1 : 1 < facProd fac * v) :
    facPhiRad fac * (facSigmaK fac - facK fac) * v.totient ≤ D (facProd fac * v) + (facTauK fac - 1) := by
  have hsum := blind_strata_sum hf hv hcop hgt1
  have hu_pos : 0 < facProd fac := facProd_pos hf
  have hprod_pos : 0 < facProd fac * v := Nat.mul_pos hu_pos hv
  have hinj : Set.InjOn (· * v) (blindDivs fac : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hv h
  have hsub : (blindDivs fac).image (· * v) ⊆ (facProd fac * v).divisors.erase (facProd fac * v) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hd' := Finset.mem_erase.mp hd
    have hfull := (mem_fullDivs hf d).mp hd'.2
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨fun h => hd'.1 (Nat.eq_of_mul_eq_mul_right hv h), Nat.mul_dvd_mul_right hfull.1 v,
      Nat.ne_of_gt hprod_pos⟩
  have hle : ∑ d ∈ blindDivs fac, (MissStratum (facProd fac * v) (d * v)).card ≤ D (facProd fac * v) := by
    rw [D_eq_sum_strata hgt1, ← Finset.sum_image (f := fun x => (MissStratum (facProd fac * v) x).card) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

/-! ### 5. Multiplicative `halfLamOf` & Closed-Form 1-Missing-Prime Lower Bound -/

noncomputable def halfLamOf (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, halfLam p (m.factorization p)

theorem halfLamOf_one : halfLamOf 1 = 1 := by
  simp [halfLamOf]

theorem halfLamOf_mul_prime_pow {p f d : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hd : 0 < d) (hnd : ¬(p ∣ d)) :
    halfLamOf (p ^ f * d) = halfLam p f * halfLamOf d := by
  have hcop : Nat.Coprime (p ^ f) d := (hp.coprime_iff_not_dvd.mpr hnd).pow_left f
  have hpf : (p ^ f * d).primeFactors = insert p d.primeFactors := by
    ext r
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    have hne : p ^ f * d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (pow_pos hp.pos f) hd)
    have hdne : d ≠ 0 := Nat.ne_of_gt hd
    constructor
    · rintro ⟨hr, hrd, _⟩
      rcases hr.dvd_mul.mp hrd with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
      · right; exact ⟨hr, h2, hdne⟩
    · rintro (rfl | ⟨hr, hrd, _⟩)
      · exact ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self r (Nat.ne_of_gt hf)) d, hne⟩
      · exact ⟨hr, dvd_mul_of_dvd_right hrd _, hne⟩
  have hpnot : p ∉ d.primeFactors := fun h => hnd (Nat.mem_primeFactors.mp h).2.1
  have hfac_p : (p ^ f * d).factorization p = f := by
    rw [Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos f)) (Nat.ne_of_gt hd),
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hfac_d : ∀ r ∈ d.primeFactors, (p ^ f * d).factorization r = d.factorization r := by
    intro r hr
    have hrne : r ≠ p := fun h => hpnot (h ▸ hr)
    rw [Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos f)) (Nat.ne_of_gt hd),
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hrne, zero_add]
  unfold halfLamOf
  rw [hpf, Finset.prod_insert hpnot, hfac_p]
  congr 1
  exact Finset.prod_congr rfl fun r hr => by rw [hfac_d r hr]

theorem fullDivs_sum_halfLam {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∑ m ∈ fullDivs fac, halfLamOf m = (fac.map (fun pe => shPe pe.1 pe.2)).prod := by
  induction fac with
  | nil => simp [fullDivs, halfLamOf_one]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    have hnot : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
    simp only [fullDivs, List.map_cons, List.prod_cons]
    rw [Finset.sum_image (fullDivs_inj hf), Finset.sum_product]
    have hmul : ∀ f ∈ Finset.Icc 1 e,
        ∑ d ∈ fullDivs rest, halfLamOf (p ^ f * d) = halfLam p f * ∑ d ∈ fullDivs rest, halfLamOf d := by
      intro f hf_mem
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := ((mem_fullDivs hrest d).mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (facProd_pos hrest)
      have hnd : ¬(p ∣ d) := by
        intro hpd
        obtain ⟨x, hx, rfl⟩ := mem_primesOfFac rest (fun y hy => (hrest.1 y hy).1) p hpe.1 (dvd_trans hpd hdvd)
        exact hnot (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact halfLamOf_mul_prime_pow hpe.1 (Finset.mem_Icc.mp hf_mem).1 hdpos hnd
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, sum_halfLam_eq_shPe hpe.1 hpe.2, ih hrest]

theorem halfLamOf_pos {m : ℕ} : 0 < halfLamOf m := by
  unfold halfLamOf
  exact Finset.prod_pos fun p hp => halfLam_pos (Nat.mem_primeFactors.mp hp).1

theorem pow_two_halfLamOf_eq_one {fac : List (ℕ × ℕ)} (hf : ValidFac fac) :
    ∀ m ∈ fullDivs fac, ∀ a, Nat.Coprime a m → a ^ (2 * halfLamOf m) ≡ 1 [MOD m] := by
  induction fac with
  | nil =>
    intro m hm a _
    rw [fullDivs, Finset.mem_singleton] at hm
    subst hm
    exact Nat.modEq_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    have hpe := hf.1 (p, e) List.mem_cons_self
    have hrest : ValidFac rest :=
      ⟨fun x hx => hf.1 x (List.mem_cons.mpr (.inr hx)), (List.nodup_cons.mp hf.2).2⟩
    have hcop := coprime_head_facProd hf
    have hnot : p ∉ rest.map Prod.fst := (List.nodup_cons.mp hf.2).1
    intro m hm a hcopa
    simp only [fullDivs, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists] at hm
    rcases hm with ⟨f, d, ⟨⟨hf1, hfe⟩, hdmem⟩, rfl⟩
    have hdvd := ((mem_fullDivs hrest d).mp hdmem).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (facProd_pos hrest)
    have hnd : ¬(p ∣ d) := by
      intro hpd
      obtain ⟨x, hx, rfl⟩ := mem_primesOfFac rest (fun y hy => (hrest.1 y hy).1) p hpe.1 (dvd_trans hpd hdvd)
      exact hnot (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hcop_pd : Nat.Coprime (p ^ f) d := (hpe.1.coprime_iff_not_dvd.mpr hnd).pow_left f
    rw [halfLamOf_mul_prime_pow hpe.1 hf1 hdpos hnd]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop_pd).mp
    constructor
    · have h1 := pow_two_halfLam_prime_pow hpe.1 hf1 (hcopa.coprime_dvd_right (dvd_mul_right _ _))
      have heq : 2 * (halfLam p f * halfLamOf d) = (2 * halfLam p f) * halfLamOf d := by ring
      rw [heq, pow_mul]
      simpa using h1.pow (halfLamOf d)
    · have h2 := ih hrest d hdmem a (hcopa.coprime_dvd_right (dvd_mul_left _ _))
      have heq : 2 * (halfLam p f * halfLamOf d) = (2 * halfLamOf d) * halfLam p f := by ring
      rw [heq, pow_mul]
      simpa using h2.pow (halfLam p f)

theorem pow_q_halfLamOf_eq_one {fac : List (ℕ × ℕ)} (hf : ValidFac fac)
    {q : ℕ} (hq : q.Prime) (hq_odd : 2 < q) (hq_nd : ¬(q ∣ facProd fac))
    {m a : ℕ} (hm : m ∈ fullDivs fac) (hcopa : Nat.Coprime a (m * q)) :
    a ^ ((q - 1) * halfLamOf m) ≡ 1 [MOD m * q] := by
  have hdvd := ((mem_fullDivs hf m).mp hm).1
  have hcop_mq : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr fun h => hq_nd (dvd_trans h hdvd)).symm
  have h2_dvd_qm1 : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with rfl | ho
    · omega
    · omega
  rcases h2_dvd_qm1 with ⟨c, hc⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop_mq).mp
  constructor
  · have h1 := pow_two_halfLamOf_eq_one hf m hm a (hcopa.coprime_dvd_right (dvd_mul_right _ _))
    have heq : (q - 1) * halfLamOf m = (2 * halfLamOf m) * c := by rw [hc]; ring
    rw [heq, pow_mul]
    simpa using h1.pow c
  · have h2 : a ^ (q - 1) ≡ 1 [MOD q] := by
      have ht := zmod_pow_totient_eq_one hq.pos (hcopa.coprime_dvd_right (dvd_mul_left _ _))
      rw [Nat.totient_prime hq] at ht
      exact (zmod_pow_eq_one_iff hq.pos).mp ht
    rw [pow_mul]
    simpa using h2.pow (halfLamOf m)

def oneMissClosed (preSp preSh : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (p, e) :: post =>
    let postSp := post.foldl (fun acc pe => acc * (pe.1 ^ pe.2 - 1)) 1
    let postSh := post.foldl (fun acc pe => acc * shPe pe.1 pe.2) 1
    let sp := preSp * postSp
    let sh := preSh * postSh
    let dl := sp - 2 * sh
    let au := sp - sh
    let (dl2, au2) := oneMissClosed (preSp * (p ^ e - 1)) (preSh * shPe p e) post
    (dl + dl2, au + au2)

private theorem foldl_mul_eq_prod {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (init : ℕ),
      L.foldl (fun acc x => acc * f x) init = init * (L.map f).prod := by
  intro L
  induction L with
  | nil => intro init; simp
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private theorem validFac_append {L₁ L₂ : List (ℕ × ℕ)} (h : ValidFac (L₁ ++ L₂)) :
    ValidFac L₁ ∧ ValidFac L₂ := by
  rcases h with ⟨h1, h2⟩
  rw [List.map_append, List.nodup_append] at h2
  exact ⟨⟨fun x hx => h1 x (List.mem_append.mpr (.inl hx)), h2.1⟩,
         ⟨fun x hx => h1 x (List.mem_append.mpr (.inr hx)), h2.2.1⟩⟩

private theorem validFac_remove_mid {pre post : List (ℕ × ℕ)} {pe : ℕ × ℕ}
    (h : ValidFac (pre ++ pe :: post)) : ValidFac (pre ++ post) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨fun x hx => h1 x (by
    rcases List.mem_append.mp hx with hL | hR
    · exact List.mem_append.mpr (.inl hL)
    · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hR)))), ?_⟩
  rw [List.map_append, List.map_cons, List.nodup_append] at h2
  rw [List.map_append, List.nodup_append]
  refine ⟨h2.1, (List.nodup_cons.mp h2.2.1).2, fun a ha b hb => h2.2.2 a ha b (List.mem_cons.mpr (.inr hb))⟩

private theorem facProd_remove_mid (pre post : List (ℕ × ℕ)) (p e : ℕ) :
    facProd (pre ++ post) * p ^ e = facProd (pre ++ (p, e) :: post) := by
  induction pre with
  | nil => simp [facProd, mul_comm]
  | cons y tl ih =>
    rcases y with ⟨py, ey⟩
    simp only [List.cons_append, facProd]
    rw [← ih]; ring

private theorem oneMissClosed_split_bound {fac : List (ℕ × ℕ)} (hf : ValidFac fac)
    {q : ℕ} (hq_case : q = 1 ∨ (q.Prime ∧ 2 < q ∧ ¬(q ∣ facProd fac))) (hgt1 : 1 < facProd fac * q) :
    ∀ (pre post : List (ℕ × ℕ)), fac = pre ++ post →
      ∃ S : Finset ℕ, S ⊆ (facProd fac * q).divisors.erase (facProd fac * q) ∧
        (∀ x ∈ S, ∃ pe ∈ post, ¬(pe.1 ∣ x)) ∧
        (∀ x ∈ S, ∀ pe ∈ pre, pe.1 ∣ x) ∧
        (q = 1 → (oneMissClosed (pre.map (fun pe => pe.1 ^ pe.2 - 1)).prod
            (pre.map (fun pe => shPe pe.1 pe.2)).prod post).1 ≤ ∑ x ∈ S, (MissStratum (facProd fac * q) x).card) ∧
        (q.Prime → 2 < q →
          (oneMissClosed (pre.map (fun pe => pe.1 ^ pe.2 - 1)).prod
            (pre.map (fun pe => shPe pe.1 pe.2)).prod post).2 * (q - 1) ≤
            ∑ x ∈ S, (MissStratum (facProd fac * q) x).card) := by
  intro pre post
  induction post generalizing pre with
  | nil =>
    intro _
    refine ⟨∅, Finset.empty_subset _, by simp, by simp, by simp [oneMissClosed], by simp [oneMissClosed]⟩
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro heq
    have hfac_eq : fac = (pre ++ [(p, e)]) ++ rest := by simp [heq]
    obtain ⟨S2, hS2_sub, hS2_miss, hS2_pre, hS2_q1, hS2_qp⟩ := ih (pre ++ [(p, e)]) hfac_eq
    have hf_mid : ValidFac (pre ++ rest) := validFac_remove_mid (heq ▸ hf)
    have hpe_mem : (p, e) ∈ fac := heq ▸ List.mem_append.mpr (.inr List.mem_cons_self)
    have hpe_v := hf.1 (p, e) hpe_mem
    have hp_not_mid : p ∉ (pre ++ rest).map Prod.fst := by
      have hnd := hf.2
      rw [heq, List.map_append, List.map_cons, List.nodup_append] at hnd
      rw [List.map_append, List.mem_append]
      rintro (h1 | h2)
      · exact hnd.2.2 p h1 p List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 h2
    have hq_pos : 0 < q := by
      rcases hq_case with rfl | ⟨hq, _, _⟩
      · exact Nat.zero_lt_one
      · exact hq.pos
    have hq_nd_mid : q = 1 ∨ (q.Prime ∧ 2 < q ∧ ¬(q ∣ facProd (pre ++ rest))) := by
      rcases hq_case with rfl | ⟨hq, hq2, hqnd⟩
      · exact .inl rfl
      · right
        refine ⟨hq, hq2, fun hd => hqnd ?_⟩
        have hmid_dvd : facProd (pre ++ rest) ∣ facProd fac :=
          ⟨p ^ e, by rw [heq, facProd_remove_mid]⟩
        exact dvd_trans hd hmid_dvd
    -- Build S1 = (fullDivs (pre ++ rest)).image (· * q)
    let S1 : Finset ℕ := (fullDivs (pre ++ rest)).image (· * q)
    have hinj : Set.InjOn (· * q) (fullDivs (pre ++ rest) : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq_pos h
    have hmid_dvd_fac : facProd (pre ++ rest) * p ^ e = facProd fac := by
      rw [heq, facProd_remove_mid]
    have hp_nd_mid : ¬(p ∣ facProd (pre ++ rest)) := by
      intro hd
      obtain ⟨x, hx, rfl⟩ := mem_primesOfFac (pre ++ rest) (fun y hy => (hf_mid.1 y hy).1) p hpe_v.1 hd
      exact hp_not_mid (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hS1_sub : S1 ⊆ (facProd fac * q).divisors.erase (facProd fac * q) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have hm_dvd := ((mem_fullDivs hf_mid m).mp hm).1
      have hmn_dvd : m * q ∣ facProd fac * q :=
        Nat.mul_dvd_mul_right (dvd_trans hm_dvd ⟨p ^ e, hmid_dvd_fac.symm⟩) q
      have hne : m * q ≠ facProd fac * q := by
        intro heq_mq
        have hm_eq := Nat.eq_of_mul_eq_mul_right hq_pos heq_mq
        have hp_dvd_m : p ∣ m := hm_eq ▸ ⟨facProd (pre ++ rest) * p ^ (e - 1), by
          rw [← hmid_dvd_fac]
          have : p ^ e = p * p ^ (e - 1) := by
            have he1 : 1 ≤ e := hpe_v.2
            conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
          rw [this]; ring⟩
        exact hp_nd_mid (dvd_trans hp_dvd_m hm_dvd)
      rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨hne, hmn_dvd, Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hgt1)⟩
    have hS1_np : ∀ x ∈ S1, ¬(p ∣ x) := by
      intro x hx hpx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      rcases hpe_v.1.dvd_mul.mp hpx with hpm | hpq
      · exact hp_nd_mid (dvd_trans hpm ((mem_fullDivs hf_mid m).mp hm).1)
      · rcases hq_case with rfl | ⟨hq, _, hqnd⟩
        · exact hpe_v.1.not_dvd_one hpq
        · have heqpq : p = q := (Nat.prime_dvd_prime_iff_eq hpe_v.1 hq).mp hpq
          subst heqpq
          exact hqnd ⟨facProd (pre ++ rest) * p ^ (e - 1), by
            rw [← hmid_dvd_fac]
            have he1 : 1 ≤ e := hpe_v.2
            have : p ^ e = p * p ^ (e - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
            rw [this]; ring⟩
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hS1_np x hx1 (hS2_pre x hx2 (p, e) (List.mem_append.mpr (.inr List.mem_cons_self)))
    have hS1_uniq : ∀ m ∈ fullDivs (pre ++ rest), ∀ r, r.Prime → r ∣ facProd fac * q → ¬(r ∣ m * q) → r = p := by
      intro m hm r hr hrn hrnm
      rcases hr.dvd_mul.mp hrn with hru | hrq
      · obtain ⟨x, hx, rfl⟩ := mem_primesOfFac fac (fun y hy => (hf.1 y hy).1) r hr hru
        rw [heq, List.mem_append, List.mem_cons] at hx
        rcases hx with hxL | rfl | hxR
        · exact absurd (dvd_mul_of_dvd_left (((mem_fullDivs hf_mid m).mp hm).2 x (List.mem_append.mpr (.inl hxL))) q) hrnm
        · rfl
        · exact absurd (dvd_mul_of_dvd_left (((mem_fullDivs hf_mid m).mp hm).2 x (List.mem_append.mpr (.inr hxR))) q) hrnm
      · exact absurd (dvd_mul_of_dvd_right hrq m) hrnm
    have hsp_eq : (pre.map (fun x => x.1 ^ x.2 - 1)).prod *
        rest.foldl (fun acc x => acc * (x.1 ^ x.2 - 1)) 1 =
        ((pre ++ rest).map (fun x => x.1 ^ x.2 - 1)).prod := by
      rw [foldl_mul_eq_prod, one_mul, List.map_append, List.prod_append]
    have hsh_eq : (pre.map (fun x => shPe x.1 x.2)).prod *
        rest.foldl (fun acc x => acc * shPe x.1 x.2) 1 =
        ((pre ++ rest).map (fun x => shPe x.1 x.2)).prod := by
      rw [foldl_mul_eq_prod, one_mul, List.map_append, List.prod_append]
    have hpre_sp : (pre.map (fun x => x.1 ^ x.2 - 1)).prod * (p ^ e - 1) =
        ((pre ++ [(p, e)]).map (fun x => x.1 ^ x.2 - 1)).prod := by
      simp [List.map_append, List.prod_append]
    have hpre_sh : (pre.map (fun x => shPe x.1 x.2)).prod * shPe p e =
        ((pre ++ [(p, e)]).map (fun x => shPe x.1 x.2)).prod := by
      simp [List.map_append, List.prod_append]
    refine ⟨S1 ∪ S2, Finset.union_subset hS1_sub hS2_sub, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ⟨(p, e), List.mem_cons_self, hS1_np x hx1⟩
      · obtain ⟨y, hy, hny⟩ := hS2_miss x hx2
        exact ⟨y, List.mem_cons.mpr (.inr hy), hny⟩
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨m, hm, rfl⟩
        exact dvd_mul_of_dvd_left (((mem_fullDivs hf_mid m).mp hm).2 y (List.mem_append.mpr (.inl hy))) q
      · exact hS2_pre x hx2 y (List.mem_append.mpr (.inl hy))
    · intro hq1
      subst hq1
      rw [Finset.sum_union hdisj]
      simp only [oneMissClosed, hsp_eq, hsh_eq, hpre_sp, hpre_sh]
      have hS1_lb : ((pre ++ rest).map (fun x => x.1 ^ x.2 - 1)).prod -
          2 * ((pre ++ rest).map (fun x => shPe x.1 x.2)).prod ≤
          ∑ x ∈ S1, (MissStratum (facProd fac * 1) x).card := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ m ∈ fullDivs (pre ++ rest),
            m.totient ≤ (MissStratum (facProd fac * 1) (m * 1)).card + 2 * halfLamOf m := by
          intro m hm
          have hmem : m * 1 ∈ (facProd fac * 1).divisors.erase (facProd fac * 1) :=
            hS1_sub (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
          have hnpm : ¬(p ∣ m * 1) := hS1_np (m * 1) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
          have hcop_pm : Nat.Coprime p m := hpe_v.1.coprime_iff_not_dvd.mpr (by simpa using hnpm)
          have hpow := pow_two_halfLamOf_eq_one hf_mid m hm p hcop_pm
          have hhit := hitStratum_card_le_prod_pow hgt1 hmem [(p, 2 * halfLamOf m)]
            (fun r hr hrn hrnm => ⟨2 * halfLamOf m, by rw [hS1_uniq m hm r hr hrn hrnm]; simp⟩)
            (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              subst hx
              exact ⟨Nat.mul_pos (by decide) halfLamOf_pos, by rw [mul_one]; exact hpow⟩)
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhit
          have htot := hit_add_miss_eq_totient (n := facProd fac * 1) (m := m * 1)
          simp only [mul_one] at hhit htot ⊢
          omega
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            fullDivs_sum_totient_eq_prod hf_mid, fullDivs_sum_halfLam hf_mid] at hsum_le
        omega
      have h2 := hS2_q1 rfl
      omega
    · intro hqpr hq2
      rw [Finset.sum_union hdisj]
      simp only [oneMissClosed, hsp_eq, hsh_eq, hpre_sp, hpre_sh]
      have hqnd_mid : ¬(q ∣ facProd (pre ++ rest)) := by
        rcases hq_nd_mid with h1 | ⟨_, _, hnd⟩
        · omega
        · exact hnd
      have hS1_lb : (((pre ++ rest).map (fun x => x.1 ^ x.2 - 1)).prod -
          ((pre ++ rest).map (fun x => shPe x.1 x.2)).prod) * (q - 1) ≤
          ∑ x ∈ S1, (MissStratum (facProd fac * q) x).card := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ m ∈ fullDivs (pre ++ rest),
            m.totient * (q - 1) ≤ (MissStratum (facProd fac * q) (m * q)).card + halfLamOf m * (q - 1) := by
          intro m hm
          have hmem : m * q ∈ (facProd fac * q).divisors.erase (facProd fac * q) :=
            hS1_sub (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
          have hnpmq : ¬(p ∣ m * q) := hS1_np (m * q) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
          have hcop_pmq : Nat.Coprime p (m * q) := hpe_v.1.coprime_iff_not_dvd.mpr hnpmq
          have hpow := pow_q_halfLamOf_eq_one hf_mid hqpr hq2 hqnd_mid hm hcop_pmq
          have hhit := hitStratum_card_le_prod_pow hgt1 hmem [(p, (q - 1) * halfLamOf m)]
            (fun r hr hrn hrnm => ⟨(q - 1) * halfLamOf m, by rw [hS1_uniq m hm r hr hrn hrnm]; simp⟩)
            (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              subst hx
              exact ⟨Nat.mul_pos (by omega) halfLamOf_pos, hpow⟩)
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhit
          have hcop_mq : Nat.Coprime m q :=
            (hqpr.coprime_iff_not_dvd.mpr fun h => hqnd_mid (dvd_trans h ((mem_fullDivs hf_mid m).mp hm).1)).symm
          have htot := hit_add_miss_eq_totient (n := facProd fac * q) (m := m * q)
          rw [Nat.totient_mul hcop_mq, Nat.totient_prime hqpr] at htot
          rw [mul_comm (q - 1) (halfLamOf m)] at hhit
          omega
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            fullDivs_sum_totient_eq_prod hf_mid, fullDivs_sum_halfLam hf_mid] at hsum_le
        rw [Nat.sub_mul]
        omega
      have h2 := hS2_qp hqpr hq2
      rw [add_mul]
      omega

theorem oneMissClosed_q1_le_D {fac : List (ℕ × ℕ)} (hf : ValidFac fac) (hgt1 : 1 < facProd fac) :
    facPhiRad fac * (facSigmaK fac - facK fac) + (oneMissClosed 1 1 fac).1 ≤
      D (facProd fac) + (facTauK fac - 1) := by
  have hgt1' : 1 < facProd fac * 1 := by simpa using hgt1
  obtain ⟨S, hS_sub, hS_miss, _, hS_q1, _⟩ := oneMissClosed_split_bound hf (.inl rfl) hgt1' [] fac rfl
  simp only [List.map_nil, List.prod_nil] at hS_q1
  have hdisj : Disjoint (blindDivs fac) S := by
    rw [Finset.disjoint_left]
    intro x hxb hxS
    obtain ⟨pe, hpe, hnd⟩ := hS_miss x hxS
    exact hnd (((mem_fullDivs hf x).mp (Finset.mem_erase.mp hxb).2).2 pe hpe)
  have hsub_blind : blindDivs fac ⊆ (facProd fac).divisors.erase (facProd fac) := by
    intro d hd
    have hd' := Finset.mem_erase.mp hd
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨hd'.1, ((mem_fullDivs hf d).mp hd'.2).1, Nat.ne_of_gt (facProd_pos hf)⟩
  have hS_sub' : S ⊆ (facProd fac).divisors.erase (facProd fac) := by simpa using hS_sub
  have hsum_D : ∑ x ∈ blindDivs fac, (MissStratum (facProd fac) x).card +
      ∑ x ∈ S, (MissStratum (facProd fac) x).card ≤ D (facProd fac) := by
    rw [D_eq_sum_strata hgt1, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub_blind hS_sub') (fun _ _ _ => Nat.zero_le _)
  have hblind := blind_strata_sum hf Nat.zero_lt_one (Nat.coprime_one_right _) hgt1'
  simp only [mul_one, Nat.totient_one] at hblind
  have hq1_le := hS_q1 trivial
  simp only [mul_one] at hq1_le
  omega

theorem oneMissClosed_qgt_le_D {fac : List (ℕ × ℕ)} (hf : ValidFac fac)
    {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hqnd : ¬(q ∣ facProd fac)) :
    (facPhiRad fac * (facSigmaK fac - facK fac) + (oneMissClosed 1 1 fac).2) * (q - 1) ≤
      D (facProd fac * q) + (facTauK fac - 1) := by
  have hu_pos : 0 < facProd fac := facProd_pos hf
  have hgt1 : 1 < facProd fac * q := by
    have : 1 < q := hq.one_lt; nlinarith
  obtain ⟨S, hS_sub, hS_miss, _, _, hS_qp⟩ :=
    oneMissClosed_split_bound hf (.inr ⟨hq, hq2, hqnd⟩) hgt1 [] fac rfl
  simp only [List.map_nil, List.prod_nil] at hS_qp
  let B : Finset ℕ := (blindDivs fac).image (· * q)
  have hinj : Set.InjOn (· * q) (blindDivs fac : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hq.pos h
  have hB_sub : B ⊆ (facProd fac * q).divisors.erase (facProd fac * q) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hd' := Finset.mem_erase.mp hd
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨fun h => hd'.1 (Nat.eq_of_mul_eq_mul_right hq.pos h),
      Nat.mul_dvd_mul_right ((mem_fullDivs hf d).mp hd'.2).1 q, Nat.ne_of_gt (Nat.mul_pos hu_pos hq.pos)⟩
  have hdisj : Disjoint B S := by
    rw [Finset.disjoint_left]
    intro x hxB hxS
    rcases Finset.mem_image.mp hxB with ⟨d, hd, rfl⟩
    obtain ⟨pe, hpe, hnd⟩ := hS_miss (d * q) hxS
    exact hnd (dvd_mul_of_dvd_left (((mem_fullDivs hf d).mp (Finset.mem_erase.mp hd).2).2 pe hpe) q)
  have hsum_D : ∑ d ∈ blindDivs fac, (MissStratum (facProd fac * q) (d * q)).card +
      ∑ x ∈ S, (MissStratum (facProd fac * q) x).card ≤ D (facProd fac * q) := by
    rw [D_eq_sum_strata hgt1, ← Finset.sum_image (f := fun x => (MissStratum (facProd fac * q) x).card) hinj, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hB_sub hS_sub) (fun _ _ _ => Nat.zero_le _)
  have hcop : Nat.Coprime (facProd fac) q := (hq.coprime_iff_not_dvd.mpr hqnd).symm
  have hblind := blind_strata_sum hf hq.pos hcop hgt1
  rw [Nat.totient_prime hq] at hblind
  have hqp_le := hS_qp hq hq2
  rw [add_mul]
  omega

end A381803.Case3
