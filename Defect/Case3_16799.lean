module

public import Defect.Case3Enum
public import Defect.Case3EnumData
public import Defect.Case3CertQ1
public import Defect.Case3CertQgt
public import Defect.Witnesses16799

/-!
# Case 3 Completeness for `inner 16799`

Combines `case3_in_resCase3`, `resCase3_eq`, `case3_q1_complete`, and `case3_qgt_complete`
to prove that every Case 3 element of `inner 16799` is `28960` or `78475` (`∈ smallWitnesses7`).
-/

@[expose] public section

namespace A381803.Case3

open A381803.Strata
open A381803.Case2
open A381803.Witnesses16799

theorem case3_inner_16799 {n : ℕ} (hmem : n ∈ inner 16799) (hc3 : IsCase3 n) :
    n ∈ smallWitnesses7 := by
  have hD : D n = 16799 := hmem.1.2
  have hn1 : 1 < n := hc3.2.1
  have hcov := case3_in_resCase3 hc3 hD
  rw [resCase3_eq] at hcov
  have h28_78 : n = 28960 ∨ n = 78475 := by
    rcases hcov with ⟨fac, hfac_mem, hvf, hpf⟩ | ⟨fac, lo, hi, q, hq_mem, hq, _, hlo, hhi, hvf, hpf⟩
    · subst hpf
      exact case3_q1_complete hfac_mem hvf hn1 hD
    · subst hpf
      exact case3_qgt_complete hq_mem hq hlo hhi hvf hn1 hD
  simp only [smallWitnesses7, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rcases h28_78 with rfl | rfl
  · left; rfl
  · right; left; rfl

end A381803.Case3
