module

public import Defect.Orders
public import Defect.Inner
public import Defect.AllRecords

/-! # The cubic cutoff and the non-squarefree fiber (no size cutoff) -/

@[expose] public section

set_option Elab.async false
namespace A381803

open Spectrum.Records

variable {n d : ℕ}

theorem cubeLeft (x : ℕ) : x ^ 3 = x * x * x := by rw [pow_succ, pow_two]

theorem outer_spec : n ∈ outer d ↔ Spectrum.Preimage d n := by
  change (¬Squarefree n ∧ D n = d) ∧ 4 * (d + 2) ^ 3 ≤ n ^ 2 ↔ _
  rw [count, pow_two, cubeLeft]
  constructor
  · rintro ⟨⟨hn, e⟩, far⟩
    have pos : 0 < n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.zero_mul] at far
      have a : 0 < d + 2 := Nat.zero_lt_succ _
      exact Nat.not_le_of_lt (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos a a) a)) far
    exact ⟨repeated.mpr ⟨pos, hn⟩, e, far⟩
  · exact fun h => ⟨⟨(repeated.mp h.1).2, h.2.1⟩, h.2.2⟩

theorem inner_mem (h : Inner d n) : n ∈ inner d := by
  exact ⟨⟨(repeated.mp h.1).2, (count n).trans h.2.1⟩, by rw [pow_two, cubeLeft]; exact h.2.2⟩

theorem exactOuter {k : ℕ} (h : Arithmetic.Size (Spectrum.Preimage d) k) :
    (outer d).ncard = k := by
  have e : outer d = {n | Spectrum.Preimage d n} := Set.ext fun _ => outer_spec
  rw [e]
  exact ncard_of_size h

theorem finiteFiber (d : ℕ) : (fiber d).Finite := by
  apply (Set.finite_Iic (2 * (d + 2) ^ 2)).subset
  intro n hn
  show n ≤ 2 * (d + 2) ^ 2
  rcases Nat.eq_zero_or_pos n with e | h
  · rw [e]; exact Nat.zero_le _
  · rw [← hn.2, count, pow_two]
    exact Spectrum.envelope (repeated.mpr ⟨h, hn.1⟩)

theorem combined {s : Finset ℕ} (inside : (s : Set ℕ) ⊆ inner d) :
    (outer d).ncard + s.card ≤ (fiber d).ncard := by
  have left : outer d ⊆ fiber d := fun _ h => h.1
  have right : (s : Set ℕ) ⊆ fiber d := fun _ h => (inside h).1
  have dis : Disjoint (outer d) (s : Set ℕ) :=
    Set.disjoint_left.mpr fun _ h g => Nat.not_le_of_lt (inside g).2 h.2
  rw [← Set.ncard_coe_finset, ← Set.ncard_union_eq dis ((finiteFiber d).subset left) s.finite_toSet]
  exact Set.ncard_le_ncard (Set.union_subset left right) (finiteFiber d)

theorem largest : IsGreatest (outer 720719999) 519437319841440001 := by
  refine ⟨outer_spec.mpr hit_519437319841440001, ?_⟩
  intro n hn
  obtain ⟨i, hi, rfl⟩ := Large.cover n (outer_spec.mp hn)
  exact (show ∀ j : Fin 15, Large.key j ≤ 519437319841440001 by decide) ⟨i, hi⟩

theorem smallInside : (smallWitnesses : Set ℕ) ⊆ inner 16799 := by
  intro n hn
  change n ∈ smallWitnesses at hn
  simp only [smallWitnesses, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact inner_mem inner_303739
  · exact inner_mem inner_505441
  · exact inner_mem inner_707701
  · exact inner_mem inner_1214881
  · exact inner_mem inner_4123751

theorem smallCard : smallWitnesses.card = 5 := by
  unfold smallWitnesses
  rw [List.toFinset_card_of_nodup (by decide)]
  rfl

theorem largeInside : (largeWitnesses : Set ℕ) ⊆ inner 720719999 := by
  intro n hn
  change n ∈ largeWitnesses at hn
  simp only [largeWitnesses, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inner_mem inner_51902141041
  · exact inner_mem inner_57666846241
  · exact inner_mem inner_82168527769
  · exact inner_mem inner_113878404649
  · exact inner_mem inner_239281333561
  · exact inner_mem inner_405771352009
  · exact inner_mem inner_423303361069
  · exact inner_mem inner_541982964961
  · exact inner_mem inner_788469534649
  · exact inner_mem inner_1154596453651
  · exact inner_mem inner_1817662481441
  · exact inner_mem inner_2062709077321
  · exact inner_mem inner_2379828555001
  · exact inner_mem inner_2884337628181
  · exact inner_mem inner_5154640677601
  · exact inner_mem inner_18553436867081
  · exact inner_mem inner_20182385521741

theorem largeCard : largeWitnesses.card = 17 := by
  unfold largeWitnesses
  rw [List.toFinset_card_of_nodup (by decide)]
  rfl

end A381803
