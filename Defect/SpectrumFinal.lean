module

public import Defect.SpectrumDivisor
public import Defect.OuterWitnesses

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
namespace Spectrum
open Grid
variable {n d p q k b : Nat}

/-- The residual cutoff 531441/16384 is attained, not merely a convenient rounding. -/
theorem cutoff_sharp : Other 54 ∧ 27*sq (defect 54+2) = 32*54 ∧
    16384*(27*27*27)*54 = 531441*(32*32*32) := by
  rw [exact54.2]
  exact ⟨exact54.1,rfl,rfl⟩

/-- Sharp equality condition for limiting which cofactors need testing. -/
theorem cofactor_identity (h : Ray n p q) (o : Arithmetic.Order p q k)
    {s t : Nat} (a : p=s+2) (e : q=t+2) :
    p*q+s*t+2*(t+1)=2*(defect n+2)+2*k := by
  have f := ray_formula h (b:=t+1) e o
  rw [a] at f
  rw [a,e]
  nb [(mulE 2 f).symm]

theorem cofactor_tight (h : Ray n p q) (o : Arithmetic.Order p q k) (e : q=b+1) :
    p*q=2*(defect n+2) ↔ (p=2 ∨ q=2) ∧ k=b := by
  obtain ⟨s,i⟩ := Arithmetic.diff h.1.1
  obtain ⟨t,j⟩ := Arithmetic.diff h.2.1.1
  rw [Nat.add_comm 2 s] at i
  rw [Nat.add_comm 2 t] at j
  have w := cofactor_identity h o i j
  have g : b=t+1 := Nat.succ.inj (e.symm.trans j)
  rw [←g] at w
  constructor
  · intro eq
    rw [eq] at w
    -- General identity: 2x - pq = st + 2(b-k), all terms nonnegative.
    have le := order_width h.1 h.2.1 h.2.2.1 e o
    have slack : s*t+2*b=2*k := by nb [w]
    have st0 : s*t=0 := Nat.eq_zero_of_le_zero (by nb [slack,mulL 2 le])
    have kb : k=b := Nat.le_antisymm le (mLe Nat.two_pos (by nb [slack]))
    refine ⟨?_,kb⟩
    rcases Nat.eq_zero_or_pos s with v | v
    · left; rw [i,v]
    rcases Nat.eq_zero_or_pos t with z | z
    · right; rw [j,z]
    exact False.elim (Nat.ne_of_lt (Nat.mul_pos v z) st0.symm)
  · rintro ⟨u,rfl⟩
    have st0 : s*t=0 := by
      cases u with
      | inl z =>
        have a : s=0 := Grid.cancel (c:=2) (i.symm.trans z)
        rw [a,Nat.zero_mul]
      | inr z =>
        have a : t=0 := Grid.cancel (c:=2) (j.symm.trans z)
        rw [a,Nat.mul_zero]
    rw [st0,Nat.add_zero] at w
    exact Grid.cancel w

/-- Two views of exactly the same inverse set. -/
theorem equivalent_codes (far : 4*((d+2)*(d+2)*(d+2))≤n*n) :
    Code n d ↔ (Prime (d+2) ∧ n=sq (d+2)) ∨ AtTower n d ∨ DivisorRay n d :=
  (tail_iff far).symm.trans (divisor_iff far)

end Spectrum
