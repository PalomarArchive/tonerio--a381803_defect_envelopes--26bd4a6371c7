module

public import Defect.Strata
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Reusable Core Lemmas for Case 2 (`p^a * q`) and Case 3 Completeness

Provides:
1. `prime_iff_isPrimeTrial` (`p < 363609 → (p.Prime ↔ isPrimeTrial p = true)`).
2. `facProd`, `divsOfFac`, `mem_divsOfFac`, `mem_primesOfFac`.
3. `hitStratum_card_eq_orderOf`, `D_prime_pow_mul_prime`, and lifting `pow_p_mod_sq`.
4. Pure kernel `Bool` checkers (`checkOrderLe`, `checkOrderEq`, `Refute2`, `Refute2C`)
   and their soundness theorems.
-/

@[expose] public section

namespace A381803.Case2

open scoped BigOperators
open A381803.Strata

/-! ### 1. Exact Primality Equivalence below 363,609 -/

private theorem noDivAux_true_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → noDivAux p fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro d hd2
    simp only [noDivAux]
    split
    · rfl
    · rename_i hle
      have hdd : d * d ≤ p := Nat.not_lt.mp hle
      have hdlt : d < p := by
        have : d * 1 < d * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hndvd : ¬(d ∣ p) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
      have hmod : p % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hmod, ih (d + 2) (by omega)⟩

theorem prime_iff_isPrimeTrial {p : ℕ} (hlt : p < 363609) :
    p.Prime ↔ isPrimeTrial p = true := by
  refine ⟨fun hp => ?_, prime_of_isPrimeTrial⟩
  unfold isPrimeTrial
  have hge2 : ¬(p < 2) := Nat.not_lt.mpr hp.two_le
  rw [ite_eq_right_iff.mpr (fun h => absurd h hge2)]
  by_cases hp2 : p = 2
  · subst hp2; rfl
  · have hbeq : (p == 2) = false := beq_false_of_ne hp2
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq]
    have hpodd : p % 2 ≠ 0 := by
      intro h0
      have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | h2 <;> omega
    exact ⟨⟨hlt, hpodd⟩, noDivAux_true_of_prime hp 300 3 (by omega)⟩

/-! ### 2. Factorization-Driven Divisor and Prime Enumeration -/

def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * facProd rest

def divsOfFac : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divsOfFac rest
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => p ^ i * d))

theorem mem_divsOfFac : ∀ (fac : List (ℕ × ℕ)),
    (∀ pe ∈ fac, pe.1.Prime) →
    ∀ d, d ∣ facProd fac → d ∈ divsOfFac fac := by
  intro fac
  induction fac with
  | nil =>
    intro _ d hd
    have hd1 : d = 1 := Nat.dvd_one.mp hd
    subst hd1; simp [divsOfFac]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro hpr d hd
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (List.mem_cons.mpr (.inr hx))
    rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hbmem : b ∈ divsOfFac rest := ih hrest b hb
    simp only [divsOfFac, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, Nat.lt_succ_of_le hi, b, hbmem, rfl⟩

theorem mem_primesOfFac : ∀ (fac : List (ℕ × ℕ)),
    (∀ pe ∈ fac, pe.1.Prime) →
    ∀ p, p.Prime → p ∣ facProd fac → ∃ pe ∈ fac, p = pe.1 := by
  intro fac
  induction fac with
  | nil =>
    intro _ p hp hd
    exact absurd hd hp.not_dvd_one
  | cons qe rest ih =>
    rcases qe with ⟨q, e⟩
    intro hpr p hp hd
    have hq : q.Prime := hpr (q, e) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (List.mem_cons.mpr (.inr hx))
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1)
      exact ⟨(q, e), List.mem_cons_self, hpq⟩
    · obtain ⟨pe, hmem, heq⟩ := ih hrest p hp h2
      exact ⟨pe, List.mem_cons.mpr (.inr hmem), heq⟩

/-! ### 3. Exact Order Characterization of 1-Missing-Prime Strata -/

theorem zmod_pow_eq_one_iff {a m k : ℕ} (hm : 0 < m) :
    (a : ZMod m) ^ k = 1 ↔ a ^ k % m = 1 % m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]
  rfl

theorem zmod_pow_totient_eq_one {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    (a : ZMod m) ^ m.totient = 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h1 := pow_card_eq_one (x := ZMod.unitOfCoprime a hcop)
  rw [ZMod.card_units_eq_totient] at h1
  simpa using congrArg Units.val h1

theorem orderOf_pos_of_coprime {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    0 < orderOf (a : ZMod m) := by
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hdvd : orderOf (a : ZMod m) ∣ m.totient :=
    orderOf_dvd_of_pow_eq_one (zmod_pow_totient_eq_one hm hcop)
  exact Nat.pos_of_dvd_of_pos hdvd htot_pos

theorem orderOf_dvd_totient_of_coprime {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    orderOf (a : ZMod m) ∣ m.totient :=
  orderOf_dvd_of_pow_eq_one (zmod_pow_totient_eq_one hm hcop)

theorem hitStratum_card_eq_orderOf {n m q : ℕ} (hn : 1 < n) (hm : m ∈ n.divisors.erase n)
    (hq : q.Prime) (hqn : q ∣ n) (hqm : ¬(q ∣ m))
    (huniq : ∀ r, r.Prime → r ∣ n → ¬(r ∣ m) → r = q) :
    (HitStratum n m).card = orderOf (q : ZMod m) := by
  have hm' := hm
  rw [Finset.mem_erase, Nat.mem_divisors] at hm'
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm'.2.1 (Nat.lt_trans Nat.zero_lt_one hn)
  have hcop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have hk_pos : 0 < orderOf (q : ZMod m) := orderOf_pos_of_coprime hm_pos hcop
  have hk_ret : q ^ orderOf (q : ZMod m) % m = 1 % m :=
    (zmod_pow_eq_one_iff hm_pos).mp (pow_orderOf_eq_one _)
  apply Nat.le_antisymm
  · have hle := hitStratum_card_le_prod_pow hn hm [(q, orderOf (q : ZMod m))]
      (fun r hr hrn hrm => ⟨orderOf (q : ZMod m), by rw [huniq r hr hrn hrm]; simp⟩)
      (fun qe hqe => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
        subst hqe
        exact ⟨hk_pos, hk_ret⟩)
    simpa using hle
  · apply hitStratum_card_ge_order hn hm hq hqn hqm
    intro i hipos hilt hi
    have hi_z : (q : ZMod m) ^ i = 1 := (zmod_pow_eq_one_iff hm_pos).mpr hi
    have hdvd : orderOf (q : ZMod m) ∣ i := orderOf_dvd_of_pow_eq_one hi_z
    have hle := Nat.le_of_dvd hipos hdvd
    omega

/-! ### 4. Exact Strata Identity for `n = p^a * q` -/

theorem D_prime_pow_mul_prime {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : 2 ≤ a) :
    D (p ^ a * q) + (a - 1) + orderOf (p : ZMod q) +
      ∑ f ∈ Finset.Icc 1 a, orderOf (q : ZMod (p ^ f)) =
      p ^ (a - 1) * (q - 1) + (p ^ a - 1) := by
  have hn_pos : 0 < p ^ a * q := Nat.mul_pos (pow_pos hp.pos a) hq.pos
  have hn : 1 < p ^ a * q := by
    have h1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
    have h2 : 1 < q := hq.one_lt
    nlinarith
  rw [D_eq_sum_strata hn]
  let fA : ℕ ↪ ℕ := ⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩
  let fB : ℕ ↪ ℕ := ⟨(fun k => p ^ k * q), fun x y hxy =>
    Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right hq.pos hxy)⟩
  let A : Finset ℕ := (Finset.range (a + 1)).map fA
  let B : Finset ℕ := (Finset.range a).map fB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    simp only [A, B, Finset.mem_map, Finset.mem_range, fA, fB, Function.Embedding.coeFn_mk] at hmA hmB
    rcases hmA with ⟨i, _, rfl⟩
    rcases hmB with ⟨j, _, heq⟩
    have hq_dvd : q ∣ p ^ i := heq ▸ dvd_mul_left q (p ^ j)
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)
    exact hne hqp.symm
  have hdiv : (p ^ a * q).divisors.erase (p ^ a * q) = A ∪ B := by
    ext m
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_union, A, B,
      Finset.mem_map, Finset.mem_range, fA, fB, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hmne, hmdvd, _⟩
      rcases Nat.dvd_mul.mp hmdvd with ⟨x, y, hx, hy, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
      rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
      · left; exact ⟨i, Nat.lt_succ_of_le hi, by simp⟩
      · right
        refine ⟨i, ?_, rfl⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · exact hlt
        · exact absurd rfl hmne
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨?_, dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hi)) q, Nat.ne_of_gt hn_pos⟩
        intro heq
        have hq_dvd : q ∣ p ^ i := heq ▸ dvd_mul_left q (p ^ a)
        exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)).symm
      · refine ⟨?_, Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.le_of_lt hj)) q, Nat.ne_of_gt hn_pos⟩
        intro heq
        have hpow := Nat.eq_of_mul_eq_mul_right hq.pos heq
        have := Nat.pow_right_injective hp.two_le hpow
        omega
  rw [hdiv, Finset.sum_union hdisj]
  -- Evaluate sum over A: split f = 0 and f ∈ Icc 1 a
  have hA_eq : ∑ m ∈ A, (MissStratum (p ^ a * q) m).card +
      ∑ f ∈ Finset.Icc 1 a, orderOf (q : ZMod (p ^ f)) = p ^ a - 1 := by
    rw [Finset.sum_map]
    dsimp only [fA, Function.Embedding.coeFn_mk]
    have hsplit : Finset.range (a + 1) = insert 0 (Finset.Icc 1 a) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 a := by simp
    rw [hsplit, Finset.sum_insert h0not]
    have hmiss0 : (MissStratum (p ^ a * q) (p ^ 0)).card = 0 := by
      have hmem : (1 : ℕ) ∈ (p ^ a * q).divisors.erase (p ^ a * q) := by
        rw [Finset.mem_erase, Nat.mem_divisors]
        exact ⟨Nat.ne_of_lt hn, one_dvd _, Nat.ne_of_gt hn_pos⟩
      have h1 := hitStratum_card_pos hn hmem
      have h2 := hit_add_miss_eq_totient (n := p ^ a * q) (m := 1)
      simp only [pow_zero, Nat.totient_one] at h2 ⊢
      omega
    rw [hmiss0, zero_add, ← Finset.sum_add_distrib]
    have hsum_tot : ∑ f ∈ Finset.Icc 1 a,
        ((MissStratum (p ^ a * q) (p ^ f)).card + orderOf (q : ZMod (p ^ f))) =
        ∑ f ∈ Finset.Icc 1 a, (p ^ f).totient := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_Icc] at hf
      have hmem : p ^ f ∈ (p ^ a * q).divisors.erase (p ^ a * q) := by
        rw [hdiv, Finset.mem_union]
        left
        exact Finset.mem_map.mpr ⟨f, Finset.mem_range.mpr (by omega), rfl⟩
      have hhit : (HitStratum (p ^ a * q) (p ^ f)).card = orderOf (q : ZMod (p ^ f)) := by
        apply hitStratum_card_eq_orderOf hn hmem hq (dvd_mul_left q _)
        · intro hqpf
          exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpf)).symm
        · intro r hr hrn hrpf
          rcases hr.dvd_mul.mp hrn with h1 | h2
          · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
            subst hrp
            exact absurd (dvd_pow_self r (by omega)) hrpf
          · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h2
      have htot := hit_add_miss_eq_totient (n := p ^ a * q) (m := p ^ f)
      rw [hhit] at htot
      omega
    rw [hsum_tot]
    have htot_all : 1 + ∑ f ∈ Finset.Icc 1 a, (p ^ f).totient = p ^ a := by
      have hins : (p ^ 0).totient + ∑ f ∈ Finset.Icc 1 a, (p ^ f).totient =
          ∑ f ∈ Finset.range (a + 1), (p ^ f).totient := by
        rw [hsplit, Finset.sum_insert h0not]
      have hd : ∑ f ∈ Finset.range (a + 1), (p ^ f).totient = ∑ d ∈ (p ^ a).divisors, d.totient := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        rfl
      have h0 : (p ^ 0).totient = 1 := by simp
      calc 1 + ∑ f ∈ Finset.Icc 1 a, (p ^ f).totient
          = (p ^ 0).totient + ∑ f ∈ Finset.Icc 1 a, (p ^ f).totient := by rw [h0]
        _ = ∑ f ∈ Finset.range (a + 1), (p ^ f).totient := hins
        _ = ∑ d ∈ (p ^ a).divisors, d.totient := hd
        _ = p ^ a := Nat.sum_totient (p ^ a)
    omega
  -- Evaluate sum over B: split f = 0 (m = q) and f ∈ Icc 1 (a - 1) (blind strata)
  have hB_eq : ∑ m ∈ B, (MissStratum (p ^ a * q) m).card +
      (a - 1) + orderOf (p : ZMod q) = p ^ (a - 1) * (q - 1) := by
    have hB_map : ∑ m ∈ B, (MissStratum (p ^ a * q) m).card =
        ∑ k ∈ Finset.range a, (MissStratum (p ^ a * q) (p ^ k * q)).card :=
      Finset.sum_map (Finset.range a) fB (fun m => (MissStratum (p ^ a * q) m).card)
    rw [hB_map]
    have hsplit : Finset.range a = insert 0 (Finset.Icc 1 (a - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 (a - 1) := by simp
    rw [hsplit, Finset.sum_insert h0not]
    have hq_mem : q ∈ (p ^ a * q).divisors.erase (p ^ a * q) := by
      rw [hdiv, Finset.mem_union]
      right
      exact Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (by omega), by change p ^ 0 * q = q; simp⟩
    have hhit_q : (HitStratum (p ^ a * q) q).card = orderOf (p : ZMod q) := by
      apply hitStratum_card_eq_orderOf hn hq_mem hp (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q)
      · intro hpq; exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
      · intro r hr hrn hrq
        rcases hr.dvd_mul.mp hrn with h1 | h2
        · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
        · exact absurd h2 hrq
    have hq_tot : (MissStratum (p ^ a * q) (p ^ 0 * q)).card + orderOf (p : ZMod q) = q - 1 := by
      simp only [pow_zero, one_mul]
      have htot := hit_add_miss_eq_totient (n := p ^ a * q) (m := q)
      rw [hhit_q, Nat.totient_prime hq] at htot
      omega
    have hblind_sum : (∑ f ∈ Finset.Icc 1 (a - 1), (MissStratum (p ^ a * q) (p ^ f * q)).card) +
        (a - 1) = ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient := by
      have ha1 : a - 1 = ∑ _f ∈ Finset.Icc 1 (a - 1), (1 : ℕ) := by simp
      calc (∑ f ∈ Finset.Icc 1 (a - 1), (MissStratum (p ^ a * q) (p ^ f * q)).card) + (a - 1)
          = (∑ f ∈ Finset.Icc 1 (a - 1), (MissStratum (p ^ a * q) (p ^ f * q)).card) +
              ∑ _f ∈ Finset.Icc 1 (a - 1), (1 : ℕ) := by rw [← ha1]
        _ = ∑ f ∈ Finset.Icc 1 (a - 1), ((MissStratum (p ^ a * q) (p ^ f * q)).card + 1) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient := by
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [Finset.mem_Icc] at hf
              have hmem : p ^ f * q ∈ (p ^ a * q).divisors.erase (p ^ a * q) := by
                rw [hdiv, Finset.mem_union]
                right
                exact Finset.mem_map.mpr ⟨f, Finset.mem_range.mpr (by omega), rfl⟩
              have hhit1 : (HitStratum (p ^ a * q) (p ^ f * q)).card = 1 := by
                apply hitStratum_card_blind hn hmem
                intro r hr hrn
                rcases hr.dvd_mul.mp hrn with h1 | h2
                · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
                  subst hrp
                  exact dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) q
                · exact dvd_mul_of_dvd_right h2 (p ^ f)
              have htot := hit_add_miss_eq_totient (n := p ^ a * q) (m := p ^ f * q)
              rw [hhit1] at htot
              omega
    have htot_B : (q - 1) + ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient =
        p ^ (a - 1) * (q - 1) := by
      have hins : (p ^ 0 * q).totient + ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient =
          ∑ f ∈ Finset.range a, (p ^ f * q).totient := by
        rw [hsplit, Finset.sum_insert h0not]
      have hmul : ∀ f ∈ Finset.range a, (p ^ f * q).totient = (p ^ f).totient * (q - 1) := by
        intro f _
        have hcop : Nat.Coprime (p ^ f) q :=
          ((Nat.coprime_primes hp hq).mpr hne).pow_left f
        rw [Nat.totient_mul hcop, Nat.totient_prime hq]
      have hd : ∑ f ∈ Finset.range a, (p ^ f).totient = ∑ d ∈ (p ^ (a - 1)).divisors, d.totient := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1]; rfl
      have h0 : (p ^ 0 * q).totient = q - 1 := by simp [Nat.totient_prime hq]
      calc (q - 1) + ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient
          = (p ^ 0 * q).totient + ∑ f ∈ Finset.Icc 1 (a - 1), (p ^ f * q).totient := by rw [h0]
        _ = ∑ f ∈ Finset.range a, (p ^ f * q).totient := hins
        _ = ∑ f ∈ Finset.range a, ((p ^ f).totient * (q - 1)) := Finset.sum_congr rfl hmul
        _ = (∑ f ∈ Finset.range a, (p ^ f).totient) * (q - 1) := (Finset.sum_mul ..).symm
        _ = (∑ d ∈ (p ^ (a - 1)).divisors, d.totient) * (q - 1) := by rw [hd]
        _ = p ^ (a - 1) * (q - 1) := by rw [Nat.sum_totient]
    omega
  omega

/-! ### 5. Binomial Lifting Lemma `(1 + k * p) ^ p ≡ 1 [MOD p ^ 2]` -/

theorem pow_p_mod_sq {p x : ℕ} (hp : p.Prime) (hx : x % p = 1 % p) :
    x ^ p % (p ^ 2) = 1 % (p ^ 2) := by
  have hp1 : 1 < p := hp.one_lt
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp1
  rw [h1mod] at hx
  have hx_eq : x = (x / p) * p + 1 := by
    have hdm := Nat.div_add_mod x p
    rw [hx, mul_comm p (x / p)] at hdm
    omega
  set k := x / p
  have hbin : (k * p + 1) ^ p = ∑ i ∈ Finset.range (p + 1), (k * p) ^ i * 1 ^ (p - i) * p.choose i :=
    add_pow (k * p) 1 p
  have hp2_dvd : p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 p, (k * p) ^ i * p.choose i := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_Icc] at hi
    rcases Nat.eq_or_lt_of_le hi.1 with rfl | hgt
    · simp only [pow_one, Nat.choose_one_right]
      exact ⟨k, by ring⟩
    · have h2le : 2 ≤ i := by omega
      have hp2i : p ^ 2 ∣ p ^ i := Nat.pow_dvd_pow p h2le
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2i _) _
  have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 p := by simp
  rw [hx_eq, hbin, hsplit, Finset.sum_insert h0not]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right]
  rcases hp2_dvd with ⟨c, hc⟩
  rw [hc, Nat.add_mul_mod_self_left]

theorem orderOf_mod_prime_of_mod_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    let t₁ := orderOf (q : ZMod p)
    let t₂ := orderOf (q : ZMod (p ^ 2))
    t₁ = if p ∣ t₂ then t₂ / p else t₂ := by
  intro t₁ t₂
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hcop1 : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
  have hcop2 : Nat.Coprime q (p ^ 2) := hcop1.pow_right 2
  have ht1_dvd_pm1 : t₁ ∣ p - 1 := by
    simpa [Nat.totient_prime hp] using orderOf_dvd_totient_of_coprime hp_pos hcop1
  have hcop_t1_p : Nat.Coprime t₁ p := by
    have hpm1 : Nat.Coprime (p - 1) p := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [← this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hpm1.coprime_dvd_left ht1_dvd_pm1
  have ht1_dvd_t2 : t₁ ∣ t₂ := by
    have h2 : q ^ t₂ % (p ^ 2) = 1 % (p ^ 2) :=
      (zmod_pow_eq_one_iff hp2_pos).mp (pow_orderOf_eq_one _)
    have h1 : q ^ t₂ % p = 1 % p := by
      have hd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      calc q ^ t₂ % p = (q ^ t₂ % (p ^ 2)) % p := (Nat.mod_mod_of_dvd _ hd).symm
        _ = (1 % (p ^ 2)) % p := by rw [h2]
        _ = 1 % p := Nat.mod_mod_of_dvd 1 hd
    exact orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hp_pos).mpr h1)
  have ht2_dvd_pt1 : t₂ ∣ t₁ * p := by
    have h1 : q ^ t₁ % p = 1 % p :=
      (zmod_pow_eq_one_iff hp_pos).mp (pow_orderOf_eq_one _)
    have hlift : (q ^ t₁) ^ p % (p ^ 2) = 1 % (p ^ 2) := pow_p_mod_sq hp h1
    rw [← pow_mul] at hlift
    exact orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hp2_pos).mpr hlift)
  split
  · rename_i hpt2
    rcases hpt2 with ⟨s, hs⟩
    have hdiv : t₂ / p = s := by rw [hs, Nat.mul_div_right s hp_pos]
    rw [hdiv]
    apply Nat.dvd_antisymm
    · exact hcop_t1_p.dvd_of_dvd_mul_left (hs ▸ ht1_dvd_t2)
    · have : p * s ∣ p * t₁ := by rw [← hs, mul_comm p t₁]; exact ht2_dvd_pt1
      exact (Nat.mul_dvd_mul_iff_left hp_pos).mp this
  · rename_i hnpt2
    have hcop_t2_p : Nat.Coprime t₂ p := (hp.coprime_iff_not_dvd.mpr hnpt2).symm
    apply Nat.dvd_antisymm ht1_dvd_t2
    exact hcop_t2_p.dvd_of_dvd_mul_right ht2_dvd_pt1

/-! ### 6. Kernel-Checked Verifiers for Subcases 2A, 2B, 2C -/

def checkOrderLe (a m k : ℕ) : Bool :=
  (0 < k) && (powMod a k m == 1 % m)

theorem orderOf_le_of_check {a m k : ℕ} (hm : 0 < m) (h : checkOrderLe a m k = true) :
    orderOf (a : ZMod m) ≤ k := by
  simp only [checkOrderLe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hdvd : orderOf (a : ZMod m) ∣ k :=
    orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hm).mpr (powMod_eq a k m ▸ h.2))
  exact Nat.le_of_dvd h.1 hdvd

def checkOrderEq (a m k : ℕ) (fac_k : List (ℕ × ℕ)) : Bool :=
  (0 < k) && (facProd fac_k == k) &&
  fac_k.all (fun pe => isPrimeTrial pe.1) &&
  (powMod a k m == 1 % m) &&
  fac_k.all (fun pe => powMod a (k / pe.1) m != 1 % m)

theorem orderOf_eq_of_check {a m k : ℕ} {fac_k : List (ℕ × ℕ)} (hm : 0 < m)
    (h : checkOrderEq a m k fac_k = true) :
    orderOf (a : ZMod m) = k := by
  simp only [checkOrderEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨hkpos, hprod⟩, hpr⟩, hret⟩, htests⟩
  have hpr' : ∀ pe ∈ fac_k, pe.1.Prime := fun pe hpe => prime_of_isPrimeTrial (hpr pe hpe)
  have hmin : ∀ i, 0 < i → i < k → a ^ i % m ≠ 1 % m := by
    apply order_min_of_prime_tests hm hkpos (powMod_eq a k m ▸ hret)
    intro r hr hrk
    obtain ⟨pe, hpe, rfl⟩ := mem_primesOfFac fac_k hpr' r hr (hprod ▸ hrk)
    rw [← powMod_eq]
    exact htests pe hpe
  have hdvd : orderOf (a : ZMod m) ∣ k :=
    orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hm).mpr (powMod_eq a k m ▸ hret))
  have hpos : 0 < orderOf (a : ZMod m) := Nat.pos_of_dvd_of_pos hdvd hkpos
  have hle : orderOf (a : ZMod m) ≤ k := Nat.le_of_dvd hkpos hdvd
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exact absurd ((zmod_pow_eq_one_iff hm).mp (pow_orderOf_eq_one _)) (hmin _ hpos hlt)

/-- Refutation certificate for a candidate `(p, q, k, t₂)` in Subcase 2A or 2B (`a = 2`). -/
inductive Refute2 where
  | witness : Refute2
  | outer : Refute2
  | compQ : Refute2
  | eqPQ : Refute2
  | badPowP : Refute2
  | smallOrdP (r : ℕ) : Refute2
  | badPowQ : Refute2
  | smallOrdQ (r : ℕ) : Refute2

def Refute2.check (p q k t₂ : ℕ) : Refute2 → Bool
  | .witness =>
      let n := p * p * q
      (n == 303739) || (n == 505441) || (n == 707701) || (n == 1214881) || (n == 4123751)
  | .outer =>
      let n := p * p * q
      decide (4 * 16801 ^ 3 ≤ n * n)
  | .compQ => (q < 363609) && !(isPrimeTrial q)
  | .eqPQ => p == q
  | .badPowP => (0 < q) && (powMod p k q != 1 % q)
  | .smallOrdP r => (1 < r) && (0 < k) && (k % r == 0) && (0 < q) && (powMod p (k / r) q == 1 % q)
  | .badPowQ => (0 < p) && (powMod q t₂ (p * p) != 1 % (p * p))
  | .smallOrdQ r => (1 < r) && (0 < t₂) && (t₂ % r == 0) && (0 < p) && (powMod q (t₂ / r) (p * p) == 1 % (p * p))

theorem Refute2.sound {p q k t₂ : ℕ} (c : Refute2)
    (hcheck : c.check p q k t₂ = true)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hk : orderOf (p : ZMod q) = k)
    (ht2 : orderOf (q : ZMod (p ^ 2)) = t₂)
    (hinner : (p ^ 2 * q) ^ 2 < 4 * 16801 ^ 3) :
    p ^ 2 * q ∈ ([303739, 505441, 707701, 1214881, 4123751] : List ℕ) := by
  have hp2 : p ^ 2 = p * p := pow_two p
  cases c with
  | witness =>
    simp only [Refute2.check, Bool.or_eq_true, beq_iff_eq] at hcheck
    rw [hp2]
    rcases hcheck with (((h | h) | h) | h) | h <;> simp [h]
  | outer =>
    simp only [Refute2.check, decide_eq_true_eq] at hcheck
    have hsq : (p ^ 2 * q) ^ 2 = (p * p * q) * (p * p * q) := by rw [hp2, pow_two]
    omega
  | compQ =>
    simp only [Refute2.check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcheck
    have ht := (prime_iff_isPrimeTrial hcheck.1).mp hq
    rw [hcheck.2] at ht; contradiction
  | eqPQ =>
    simp only [Refute2.check, beq_iff_eq] at hcheck
    exact absurd hcheck hne
  | badPowP =>
    simp only [Refute2.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcheck
    have hret : p ^ k % q = 1 % q :=
      (zmod_pow_eq_one_iff hq.pos).mp (hk ▸ pow_orderOf_eq_one _)
    exact absurd (powMod_eq p k q ▸ hret) hcheck.2
  | smallOrdP r =>
    simp only [Refute2.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hr1, hkpos⟩, hrmod⟩, _⟩, hpow⟩
    have hret : p ^ (k / r) % q = 1 % q := powMod_eq p (k / r) q ▸ hpow
    have hdvd : orderOf (p : ZMod q) ∣ k / r :=
      orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff hq.pos).mpr hret)
    rw [hk] at hdvd
    have hdiv_pos : 0 < k / r := Nat.div_pos (Nat.le_of_dvd hkpos (Nat.dvd_of_mod_eq_zero hrmod)) (by omega)
    have hlt : k / r < k := Nat.div_lt_self hkpos hr1
    have hle := Nat.le_of_dvd hdiv_pos hdvd
    omega
  | badPowQ =>
    simp only [Refute2.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcheck
    have hret : q ^ t₂ % (p * p) = 1 % (p * p) := by
      rw [← hp2]
      exact (zmod_pow_eq_one_iff (pow_pos hp.pos 2)).mp (ht2 ▸ pow_orderOf_eq_one _)
    exact absurd (powMod_eq q t₂ (p * p) ▸ hret) hcheck.2
  | smallOrdQ r =>
    simp only [Refute2.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hr1, htpos⟩, hrmod⟩, _⟩, hpow⟩
    have hret : q ^ (t₂ / r) % (p ^ 2) = 1 % (p ^ 2) := by
      rw [hp2]; exact powMod_eq q (t₂ / r) (p * p) ▸ hpow
    have hdvd : orderOf (q : ZMod (p ^ 2)) ∣ t₂ / r :=
      orderOf_dvd_of_pow_eq_one ((zmod_pow_eq_one_iff (pow_pos hp.pos 2)).mpr hret)
    rw [ht2] at hdvd
    have hdiv_pos : 0 < t₂ / r := Nat.div_pos (Nat.le_of_dvd htpos (Nat.dvd_of_mod_eq_zero hrmod)) (by omega)
    have hlt : t₂ / r < t₂ := Nat.div_lt_self htpos hr1
    have hle := Nat.le_of_dvd hdiv_pos hdvd
    omega

/-- Refutation certificate for a concrete `(p, a, q)` triple in Subcase 2C (`3 ≤ a ≤ 15`). -/
inductive Refute2C where
  | gt (k_hi : ℕ) (ts_hi : List ℕ) : Refute2C
  | lt (k_lo : ℕ) (fac_k : List (ℕ × ℕ)) (ts_lo : List (ℕ × List (ℕ × ℕ))) : Refute2C

def checkTsLe (q p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | f, t :: rest => checkOrderLe q (p ^ f) t && checkTsLe q p (f + 1) rest

def checkTsEq (q p : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | f, (t, fac_t) :: rest => checkOrderEq q (p ^ f) t fac_t && checkTsEq q p (f + 1) rest

private theorem sum_ts_le {q p : ℕ} (hp : p.Prime) :
    ∀ (f : ℕ) (ts : List ℕ), 1 ≤ f →
      checkTsLe q p f ts = true →
      ∑ i ∈ Finset.Icc f (f + ts.length - 1), orderOf (q : ZMod (p ^ i)) ≤ ts.sum := by
  intro f ts
  induction ts generalizing f with
  | nil =>
    intro hf _
    have hempty : Finset.Icc f (f + ([] : List ℕ).length - 1) = ∅ := by
      ext x; simp only [List.length_nil, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty]; simp
  | cons t rest ih =>
    intro hf h
    simp only [checkTsLe, Bool.and_eq_true] at h
    have h1 : orderOf (q : ZMod (p ^ f)) ≤ t := orderOf_le_of_check (pow_pos hp.pos f) h.1
    cases rest with
    | nil =>
      have heq : Finset.Icc f (f + 1 - 1) = {f} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      simpa [heq] using h1
    | cons t2 rest2 =>
      have hih := ih (f + 1) (by omega) h.2
      have hsplit : Finset.Icc f (f + (t :: t2 :: rest2).length - 1) =
          insert f (Finset.Icc (f + 1) (f + 1 + (t2 :: rest2).length - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, List.length_cons]
        omega
      have hfnot : f ∉ Finset.Icc (f + 1) (f + 1 + (t2 :: rest2).length - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hfnot, List.sum_cons]
      omega

private theorem sum_ts_eq {q p : ℕ} (hp : p.Prime) :
    ∀ (f : ℕ) (ts : List (ℕ × List (ℕ × ℕ))), 1 ≤ f →
      checkTsEq q p f ts = true →
      ∑ i ∈ Finset.Icc f (f + ts.length - 1), orderOf (q : ZMod (p ^ i)) =
        (ts.map Prod.fst).sum := by
  intro f ts
  induction ts generalizing f with
  | nil =>
    intro hf _
    have hempty : Finset.Icc f (f + ([] : List (ℕ × List (ℕ × ℕ))).length - 1) = ∅ := by
      ext x; simp only [List.length_nil, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty]; simp
  | cons st rest ih =>
    rcases st with ⟨t, fac_t⟩
    intro hf h
    simp only [checkTsEq, Bool.and_eq_true] at h
    have h1 : orderOf (q : ZMod (p ^ f)) = t := orderOf_eq_of_check (pow_pos hp.pos f) h.1
    cases rest with
    | nil =>
      have heq : Finset.Icc f (f + 1 - 1) = {f} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      simpa [heq] using h1
    | cons st2 rest2 =>
      have hih := ih (f + 1) (by omega) h.2
      have hsplit : Finset.Icc f (f + ((t, fac_t) :: st2 :: rest2).length - 1) =
          insert f (Finset.Icc (f + 1) (f + 1 + (st2 :: rest2).length - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, List.length_cons]
        omega
      have hfnot : f ∉ Finset.Icc (f + 1) (f + 1 + (st2 :: rest2).length - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hfnot, List.map_cons, List.sum_cons, h1, hih]

def Refute2C.check (p a q : ℕ) : Refute2C → Bool
  | .gt k_hi ts_hi =>
      (ts_hi.length == a) &&
      checkOrderLe p q k_hi &&
      checkTsLe q p 1 ts_hi &&
      decide (16799 + (a - 1) + k_hi + ts_hi.sum < p ^ (a - 1) * (q - 1) + (p ^ a - 1))
  | .lt k_lo fac_k ts_lo =>
      (ts_lo.length == a) &&
      checkOrderEq p q k_lo fac_k &&
      checkTsEq q p 1 ts_lo &&
      decide (p ^ (a - 1) * (q - 1) + (p ^ a - 1) < 16799 + (a - 1) + k_lo + (ts_lo.map Prod.fst).sum)

theorem Refute2C.sound {p a q : ℕ} (c : Refute2C) (hcheck : c.check p a q = true)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (ha : 2 ≤ a) :
    D (p ^ a * q) ≠ 16799 := by
  have heq := D_prime_pow_mul_prime hp hq hne ha
  intro hD
  rw [hD] at heq
  cases c with
  | gt k_hi ts_hi =>
    simp only [Refute2C.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hlen, hk⟩, hts⟩, hlt⟩
    have hk_le : orderOf (p : ZMod q) ≤ k_hi := orderOf_le_of_check hq.pos hk
    have hts_le : ∑ f ∈ Finset.Icc 1 a, orderOf (q : ZMod (p ^ f)) ≤ ts_hi.sum := by
      have h := sum_ts_le hp 1 ts_hi (le_refl 1) hts
      rwa [hlen, Nat.add_sub_cancel_left] at h
    omega
  | lt k_lo fac_k ts_lo =>
    simp only [Refute2C.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hlen, hk⟩, hts⟩, hlt⟩
    have hk_eq : orderOf (p : ZMod q) = k_lo := orderOf_eq_of_check hq.pos hk
    have hts_eq : ∑ f ∈ Finset.Icc 1 a, orderOf (q : ZMod (p ^ f)) = (ts_lo.map Prod.fst).sum := by
      have h := sum_ts_eq hp 1 ts_lo (le_refl 1) hts
      rwa [hlen, Nat.add_sub_cancel_left] at h
    omega

end A381803.Case2
