module

public import Defect.Counting

/-! # The first positive return time as a Mathlib multiplicative order -/

@[expose] public section

set_option Elab.async false
namespace A381803

variable {n p q m a b k : ℕ}

theorem congruence : Arithmetic.Cong m a b ↔ a % m = b % m := by
  constructor
  · rintro ⟨s, t, h⟩
    simpa only [Nat.add_mul_mod_self_left] using congrArg (· % m) h
  · intro e
    refine ⟨b / m, a / m, ?_⟩
    calc
      a + m * (b / m) = a % m + m * (a / m) + m * (b / m) := by rw [Nat.mod_add_div]
      _ = b + m * (a / m) := by rw [e, Nat.add_right_comm, Nat.mod_add_div]

theorem castReturn : Arithmetic.Cong m (a ^ k) 1 ↔ (a : ZMod m) ^ k = 1 := by
  rw [congruence, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]
  rfl

theorem order (hk : 0 < k) : Arithmetic.Order a m k ↔ orderOf (a : ZMod m) = k := by
  rw [orderOf_eq_iff hk]
  constructor
  · exact fun h => ⟨castReturn.mp h.2.1, fun i hi pos => mt castReturn.mpr (h.2.2 i pos hi)⟩
  · exact fun h => ⟨hk, castReturn.mpr h.1, fun i pos hi => mt castReturn.mp (h.2 i hi pos)⟩

theorem fullSquare (hp : p.Prime) : Full q (p ^ 2) ↔ Arithmetic.Full2 p q := by
  unfold Full
  rw [← order (Nat.totient_pos.mpr (pow_pos hp.pos _)), Nat.totient_prime_pow hp (by decide),
    show 2 - 1 = (1 : ℕ) from rfl, pow_one, pow_two]
  constructor
  · exact fun h => ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm, h⟩
  · rintro ⟨a, rfl, h⟩
    exact h

theorem cube (p : ℕ) : p ^ 3 = p * (p * p) := by rw [pow_succ', pow_two]

theorem fullCube (hp : p.Prime) : Full q (p ^ 3) ↔
    Arithmetic.Order q (p * (p * p)) (p * p * (p - 1)) := by
  unfold Full
  rw [← order (Nat.totient_pos.mpr (pow_pos hp.pos _)), Nat.totient_prime_pow hp (by decide),
    show 3 - 1 = (2 : ℕ) from rfl, pow_two, cube]

theorem modThree : Arithmetic.Order p 3 2 ↔ p % 3 = 2 := by
  unfold Arithmetic.Order
  simp only [congruence, Nat.pow_mod p]
  have l := Nat.mod_lt p (by decide : 0 < 3)
  constructor
  · intro h
    have h1 := h.2.2 1 (by decide) (by decide)
    rw [pow_one, Nat.mod_mod] at h1
    have h0 := h.2.1
    by_cases z : p % 3 = 0
    · rw [z] at h0; exact False.elim ((by decide : ¬ (0 : ℕ) ^ 2 % 3 = 1 % 3) h0)
    omega
  · intro e
    refine ⟨by decide, ?_, ?_⟩
    · rw [e]
    · intro i hi lt
      rw [show i = 1 by omega, e]
      decide

theorem square : PrimeSquare n ↔ Arithmetic.Square n := by
  simp only [PrimeSquare, Arithmetic.Square, primeArithmetic, pow_two]

theorem double : Double n ↔ Arithmetic.Double n := by
  unfold Double Arithmetic.Double
  refine exists_congr fun p => ?_
  rw [← primeArithmetic, pow_two]
  exact and_congr_right fun hp => and_congr_right fun _ =>
    and_congr_right fun _ => by rw [← pow_two, fullSquare hp]

theorem doubleRay : Double n ↔ Spectrum.DoubleRay n := by
  rw [double]
  exact exists_congr fun p => by
    rw [← primeArithmetic, ← primeSpectrum]
    exact and_congr_right fun hp => and_congr_right fun h =>
      and_congr_right fun _ => (Spectrum.full_iff (primeSpectrum.mp hp)
        Spectrum.primeTwo (Nat.ne_of_gt h)).symm

theorem triple : Triple n ↔ Arithmetic.TripleRay n := by
  unfold Triple Arithmetic.TripleRay
  refine exists_congr fun p => ?_
  rw [← primeArithmetic]
  exact and_congr_right fun hp => by rw [fullSquare hp, pow_two]

theorem residual : R n ↔ Arithmetic.Residual n := by
  unfold R Arithmetic.Residual Arithmetic.Exceptional
  rw [ns, and_assoc, square]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    not_congr (exists_congr fun p => exists_congr fun q => ?_)
  rw [← primeArithmetic, ← primeArithmetic]
  exact and_congr_right fun hp => by rw [fullSquare hp, pow_two]

theorem doubleCube : DoubleCube n ↔ Arithmetic.Tower n := by
  unfold DoubleCube Arithmetic.Tower Arithmetic.Full3
  refine exists_congr fun p => ?_
  rw [← primeArithmetic]
  refine and_congr_right fun hp => ?_
  rw [fullCube hp, cube]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h =>
    ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm, h⟩, ?_⟩
  rintro ⟨a, rfl, h⟩
  exact h

theorem revised : RStar n ↔ Arithmetic.Revised n := and_congr residual (not_congr doubleCube)

theorem tripleCube : TripleCube n ↔ Arithmetic.Third n := by
  constructor
  · rintro ⟨p, hp, h, e, o, t⟩
    rw [cube] at e
    exact ⟨p, p - 1, primeArithmetic.mp hp, h, e, (Nat.sub_add_cancel hp.pos).symm,
      (fullCube hp).mp o, modThree.mpr t⟩
  · rintro ⟨p, a, hp, h, e, rfl, o, t⟩
    have g := primeArithmetic.mpr hp
    exact ⟨_, g, h, by rw [cube, e], (fullCube g).mpr o, modThree.mp t⟩

end A381803
