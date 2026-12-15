module

public import Defect.Sharp

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b d i j k m n p q r s t x y : Nat}

/-- Trial division and square-and-multiply certificates. The generators need
    not be trusted; every division step is a checked multiply-add equation. -/
def Trial (p k : Nat) := ∀ x, 1 < x → x < k → ¬x ∣ p

theorem Trial.start (p : Nat) : Trial p 2 := fun _ l h => False.elim (Nat.not_le_of_gt h l)

theorem Trial.step (h : Trial p k) (l : 0 < x) (u : x < k) (e : p = x+k*t) : Trial p (k+1) := by
  intro y L U; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ U) with eq | lt
  · rw [eq]; exact remNo l u e
  · exact h y L lt

def Residue (r m i x : Nat) := Cong m (r^i) x

theorem Residue.one (r m : Nat) : Residue r m 0 1 := Cong.refl _ _
theorem Residue.sq (h : Residue r m i x) (e : x*x=y+m*t) : Residue r m (i+i) y := by
  unfold Residue at *; rw [powerAdd]; exact (h.mul h).tr ⟨0,t,e⟩
theorem Residue.bit (h : Residue r m i x) (e : x*x*r=y+m*t) : Residue r m (i+i+1) y := by
  unfold Residue at *; rw [Nat.pow_succ,powerAdd]; exact ((h.mul h).mul (.refl _ r)).tr ⟨0,t,e⟩
theorem Residue.miss (h : Residue r m i x) (l : x<m) (b : 1<m) (e : x≠1) : ¬Cong m (r^i) 1 := by
  unfold Residue at h; exact fun H => e ((h.sym.tr H).unique l b)

theorem returnMultiple (h : Cong m (r^k) 1) (u : Nat) : Cong m (r^(k*u)) 1 := by
  induction u with
  | zero => exact Cong.refl _ _
  | succ u ih => rw [Nat.mul_succ,powerAdd]; exact ih.mul h

theorem returnDivides (o : Order r m k) (h : Cong m (r^i) 1) : k ∣ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases discr i 0 with e | e
    · exact ⟨0,e⟩
    have L := Nat.le_of_not_lt (fun l => o.2.2 i (Nat.zero_lt_of_ne_zero e) l h)
    obtain ⟨u,U⟩ := diff L; rw [U,powerAdd] at h
    have H := (o.2.1.mul (Cong.refl m (r^u))).sym.tr h
    rw [Nat.one_mul] at H
    rw [U]; exact dvdAdd (dvdRefl _) (ih u (by nb [o.1,U.symm]) H)

/-- Product-tree certificate: for each prime factor of `s`, dropping that
    factor from `k` destroys the claimed return. Multiplicity is immaterial. -/
def Tests (r m k s : Nat) := ∀ p, Prime p → p ∣ s → ∀ t, k=p*t → ¬Cong m (r^t) 1

theorem Tests.leaf (hp : Prime p) (e : k=p*t) (h : ¬Cong m (r^t) 1) : Tests r m k p := by
  intro q hq hd u U; rw [hp.indiv hq.big hd] at U
  rw [mcancel hp.pos (U.symm.trans e)]; exact h

theorem Tests.pair (A : Tests r m k a) (B : Tests r m k b) : Tests r m k (a*b) := by
  intro p hp hd; rcases hp.split hd with h | h
  · exact A p hp h
  · exact B p hp h

theorem certifyOrder (hm : 0 < m) (hk : 0 < k) (ret : Residue r m k 1) (f : Tests r m k k) : Order r m k := by
  unfold Residue at ret
  have rp : RelPrime m r := by
    intro p hp hpm hpr
    obtain ⟨j,e⟩ := pred hk; rw [e,Nat.pow_succ] at ret
    exact dvdNotSmall (by decide) hp.big (ret.dvd hpm (dvdTrans hpr (dvdR _ _)))
  obtain ⟨i,o⟩ := orderExists hm rp
  obtain ⟨u,e⟩ := returnDivides o ret
  have pos := facpos (show 0 < i*u by rw [←e]; exact hk)
  rcases Nat.eq_or_lt_of_le pos with l | l
  · rw [←l,Nat.mul_one] at e; rw [e]; exact o
  obtain ⟨p,hp,hd,_⟩ := leastPrime l; obtain ⟨v,rfl⟩ := hd
  have E : k=p*(i*v) := by nb [e]
  exact False.elim (f p hp ⟨_,E⟩ _ E (returnMultiple o.2.1 _))

theorem pin (hn : 0 < n) (u : ∀ d, Defect n d → d=k) : Defect n k := by
  obtain ⟨d,D⟩ := defectExists hn; rw [←u d D]; exact D

theorem equalPin (e : d+a=b) (h : k+a=b) : d=k := cancel (e.trans h.symm)

theorem squarePin (hp : Prime p) (e : k+2=p) : Defect (p*p) k :=
  pin (Nat.mul_pos hp.pos hp.pos) fun _ D => equalPin (defectSquare hp D) e

theorem doublePin (hp : Prime p) (l : 2<p) (P : Order 2 p i) (Q : Order 2 (p*p) j)
    (e : k+3+i+j=p*p+p) : Defect (2*(p*p)) k := by
  apply pin (Nat.mul_pos two.pos (Nat.mul_pos hp.pos hp.pos)); intro d D
  exact cancel (cancel (cancel ((doubledFormula hp l P Q D).trans e.symm)))

theorem cubePin (hp : Prime p) (l : 2<p) (P : Order 2 p i) (Q : Order 2 (p*p) j)
    (V : Order 2 (p*(p*p)) s) (e : k+4+i+j+s=p*p*p+p*p) : Defect (2*(p*(p*p))) k := by
  apply pin (Nat.mul_pos two.pos (Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hp.pos))); intro d D
  exact cancel (cancel (cancel (cancel ((cubedFormula hp l P Q V D).trans e.symm))))

end Arithmetic
