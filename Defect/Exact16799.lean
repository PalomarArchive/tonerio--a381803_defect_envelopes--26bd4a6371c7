module

public import Defect.Fibers
public import Defect.Strata
public import Defect.Witnesses16799
public import Defect.Witnesses720M
public import Defect.Case1_16799
public import Defect.Case2_16799
public import Defect.Case3_16799

/-!
# The non-squarefree fiber (no size cutoff) at defect 16,799

Three cases exhaust the inner region. The seven inner moduli and the four
outer moduli are disjoint and together account for the whole fiber.
-/

@[expose] public section

namespace A381803.Exact

open A381803
open A381803.Witnesses16799
open A381803.Witnesses720M
open A381803.Case1
open A381803.Case2
open A381803.Case3

private theorem D_zero : D 0 = 0 := by
  unfold D
  have hemp : {r : ℕ | r < 0 ∧ ¬Nat.Coprime r 0 ∧
      ¬∃ S : Multiset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∣ 0) ∧ S.prod % 0 = r} = ∅ := by
    ext r; simp
  rw [hemp, Set.ncard_empty]

theorem inner_16799_subset : inner 16799 ⊆ (smallWitnesses7 : Set ℕ) := by
  intro n hmem
  change n ∈ smallWitnesses7
  have hnsq : ¬Squarefree n := hmem.1.1
  have hD : D n = 16799 := hmem.1.2
  have hn1 : 1 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [D_zero] at hD; omega
    · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
      · have hn1' : n = 1 := h1.symm
        subst hn1'
        exact absurd (squarefree_one : Squarefree (1 : ℕ)) hnsq
      · exact hgt
  by_cases h1 : ∃ p a, p.Prime ∧ 2 ≤ a ∧ n = p ^ a
  · rcases h1 with ⟨p, a, hp, ha, rfl⟩
    exact absurd hmem (case1_no_inner_16799 hp ha)
  · by_cases h2 : ∃ p q a, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ≤ a ∧ n = p ^ a * q
    · rcases h2 with ⟨p, q, a, hp, hq, hne, ha, rfl⟩
      exact case2_inner_16799 hp hq hne ha hmem
    · push Not at h1 h2
      exact case3_inner_16799 hmem ⟨hnsq, hn1, h1, h2⟩

theorem inner_16799_eq : inner 16799 = (smallWitnesses7 : Set ℕ) :=
  Set.Subset.antisymm inner_16799_subset smallWitnesses7_subset

theorem inner_16799_card : (inner 16799).ncard = 7 := by
  rw [inner_16799_eq, Set.ncard_coe_finset, smallWitnesses7_card]

theorem fiber_eq_outer_union_inner (d : ℕ) : fiber d = outer d ∪ inner d := by
  ext n
  simp only [Set.mem_union, outer, inner, Set.mem_ofPred]
  constructor
  · intro hf
    rcases le_or_gt (4 * (d + 2) ^ 3) (n ^ 2) with hge | hlt
    · exact .inl ⟨hf, hge⟩
    · exact .inr ⟨hf, hlt⟩
  · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf

theorem disjoint_outer_inner (d : ℕ) : Disjoint (outer d) (inner d) :=
  Set.disjoint_left.mpr fun _ ho hi => Nat.not_le_of_lt hi.2 ho.2

theorem fiber_16799_eq_11 : (fiber 16799).ncard = 11 := by
  rw [fiber_eq_outer_union_inner 16799,
      Set.ncard_union_eq (disjoint_outer_inner 16799)
        ((finiteFiber 16799).subset fun _ h => h.1)
        ((finiteFiber 16799).subset fun _ h => h.1),
      exactOuter Spectrum.Records.exact_records.1,
      inner_16799_card]

end A381803.Exact
