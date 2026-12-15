module

public import Defect.Statement
public import Defect.Definition
public import Defect.SpectrumBridge

/-!
# From residue counts to finite witnesses

The two arithmetic developments count by selecting a witness and excluding it
at the next step. Here we convert maximal selections to ordinary finite sets,
and relate the supported integers to products of multisets.
-/

@[expose] public section

set_option Elab.async false
namespace A381803

variable {p a n r k : ℕ} {P : ℕ → Prop}

theorem primeSpectrum : p.Prime ↔ Spectrum.Prime p := Nat.prime_def

theorem primeArithmetic : p.Prime ↔ Arithmetic.Prime p :=
  primeSpectrum.trans ⟨Spectrum.Prime.arith, Spectrum.home⟩

theorem repeated : Spectrum.Repeated n ↔ 0 < n ∧ ¬Squarefree n := by
  constructor
  · rintro ⟨hn, p, hp, hd⟩
    exact ⟨hn, fun h => (primeSpectrum.mpr hp).ne_one (Nat.isUnit_iff.mp (h p hd))⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    by_contra bad
    apply h
    intro d hd
    rw [Nat.isUnit_iff]
    by_contra h1
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd h1
    exact bad ⟨p, primeSpectrum.mp hp, (mul_dvd_mul dvd dvd).trans hd⟩

theorem ns : Arithmetic.Ns n ↔ 0 < n ∧ ¬Squarefree n := by
  rw [← repeated]
  exact ⟨fun ⟨h, p, hp, d⟩ => ⟨h, p, Spectrum.home hp, d⟩, Spectrum.domain_out⟩

theorem coprime : Nat.Coprime r n ↔ Arithmetic.RelPrime n r := by
  constructor
  · intro h p hp u v
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, primeArithmetic.mpr hp, v, u⟩) h
  · exact fun h => Nat.coprime_of_dvd fun p hp v u => h p (primeArithmetic.mp hp) u v

theorem word : Arithmetic.Word n a ↔
    ∃ S : Multiset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∣ n) ∧ S.prod = a := by
  constructor
  · intro w
    induction w with
    | empty => exact ⟨0, by simp, Multiset.prod_zero⟩
    | @prepend p b hp hd _ ih =>
      obtain ⟨S, hS, rfl⟩ := ih
      refine ⟨p ::ₘ S, ?_, Multiset.prod_cons _ _⟩
      intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | h
      · exact ⟨primeArithmetic.mpr hp, hd⟩
      · exact hS q h
  · rintro ⟨S, hS, rfl⟩
    induction S using Multiset.induction_on with
    | empty => rw [Multiset.prod_zero]; exact .empty
    | cons p S ih =>
      rw [Multiset.prod_cons]
      have h := hS p (Multiset.mem_cons_self _ _)
      exact .prepend (primeArithmetic.mp h.1) h.2 (ih fun q hq => hS q (Multiset.mem_cons.mpr (.inr hq)))

theorem reachable (hr : r < n) : Arithmetic.Reach n r ↔
    ∃ S : Multiset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∣ n) ∧ S.prod % n = r := by
  rw [← Arithmetic.rowIff hr]
  constructor
  · rintro ⟨a, t, w, e⟩
    obtain ⟨S, hS, he⟩ := word.mp w
    exact ⟨S, hS, by rw [he, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  · rintro ⟨S, hS, he⟩
    exact ⟨S.prod, S.prod / n, word.mpr ⟨S, hS, rfl⟩, by rw [← he, Nat.mod_add_div]⟩

theorem selection (h : Arithmetic.Many P k) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ x ∈ s, P x) ∧ Arithmetic.Many (· ∈ s) k := by
  induction h with
  | nil => exact ⟨∅, rfl, by simp, .nil _⟩
  | @cons Q m x hx _ ih =>
    obtain ⟨s, hs, sub, hm⟩ := ih
    have out : x ∉ s := fun h => (sub x h).2 rfl
    refine ⟨insert x s, by rw [Finset.card_insert_of_notMem out, hs], ?_,
      .cons (Finset.mem_insert_self x s) (hm.mono ?_)⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact hx
      · exact (sub y h).1
    · exact fun y hy => ⟨Finset.mem_insert_of_mem hy, (sub y hy).2⟩

theorem ncard_of_size (h : Arithmetic.Size P k) : {x | P x}.ncard = k := by
  obtain ⟨s, hs, sub, hm⟩ := selection h.1
  have eq : {x | P x} = (s : Set ℕ) := by
    ext x
    exact ⟨fun hx => hm.full h.2 sub hx (Classical.em _), sub x⟩
  rw [eq, Set.ncard_coe_finset, hs]

theorem count (n : ℕ) : D n = Spectrum.defect n := by
  apply ncard_of_size
  apply Arithmetic.sizeEquiv (Spectrum.counts_exact n)
  · exact fun r h => ⟨h.1, mt coprime.mp h.2.1, mt (reachable h.1).mpr h.2.2⟩
  · exact fun r h => ⟨h.1, mt coprime.mpr h.2.1, mt (reachable h.1).mp h.2.2⟩

theorem counted (n : ℕ) : Arithmetic.Defect n (D n) := by
  rw [count]
  exact Spectrum.counts_exact n

theorem countPos (hn : 0 < n) : D n = Arithmetic.defect n :=
  Arithmetic.defectUnique (counted n) (Arithmetic.defectCorrect hn)

end A381803
