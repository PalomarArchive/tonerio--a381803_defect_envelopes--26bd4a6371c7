module

public import Defect.Census
public import Defect.Witnesses

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Arithmetic
open Grid
variable {d m n p q x : Nat}

/-- Direct certificate for the troublesome t=6 branch. Gcd 2 and gcd p
    costs are disjoint. The 2-orbit sees both odd CRT factors. -/
theorem sixRescue (hp : Prime p) (l : 5 ≤ p) (D : Budget (6*(p*p)) d) : p*p+p ≤ d+3 := by
  obtain ⟨a,e⟩ := pred hp.pos
  have pp := Nat.mul_pos hp.pos hp.pos
  have rp := hp.odd (by nb [l])
  have odd : RelPrime (3*(p*p)) 2 := (rpMul (three.odd (by decide)).sym (rpMul rp.sym rp.sym)).sym
  have co := rpDistinct three hp (by apply Nat.ne_of_lt; nb [l])
  have ng : ¬Generates 2 (3*(p*p)) := noncyclic (by nb [sqMono l]) (by decide) (rpMul co co).sym odd
  obtain ⟨i,I,H⟩ := rootCost two (Nat.mul_pos three.pos pp) odd
    (phiStep (phiSquare hp e) pp three rfl) ng
  obtain ⟨j,J,K⟩ := primeCost hp (Nat.lt_of_lt_of_le hp.big (lefac _ (show 0<6 by decide)))
    (dvdL _ _) (phiStep phi6 (by decide) hp e)
  rw [show 2*(3*(p*p))=6*(p*p) by nb []] at H
  rw [show p*(p*6)=6*(p*p) by nb []] at K
  have B := H.pair K (Nat.mul_pos (by decide) pp) (Nat.ne_of_lt (show 2<p by nb [l])) D
  have L : p*a ≤ i := Nat.le_of_mul_le_mul_left (c:=2) I (by decide)
  nb [L,J,B,mulE (p+2) e]

/-- The 27/32 band is attained only at the first primitive tower. -/
theorem sharpResidual (R : Residual n) (l : 12<n) (D : Defect n d) :
    32*n=27*((d+2)*(d+2)) ↔ n=54 := by
  constructor
  · intro E
    rcases residualSplit R D.2 with s | ⟨p,hp,g,rfl,F⟩
    · exact False.elim (Nat.ne_of_lt (strictBand R.1 l s) E)
    rcases Nat.eq_or_lt_of_le g with e | e
    · rw [←e]
    have H := towerLower hp g D.2
    have A : 8*p+3 < 3*(p*p) := by
      obtain ⟨x,k⟩ := diff (show 4 ≤ p from e); rw [k]; nb []
    have B : 8*p < 3*(d+2) := by nb [A,mulL 3 H]
    have C : 8*(p*p) ≤ 9*(d+2) := by nb [sqMono (show 3 ≤ p from g),mulL 9 H]
    have G := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right B (Nat.mul_pos (show 0<8 by decide)
      (Nat.mul_pos hp.pos hp.pos))) (Nat.mul_le_mul_left _ C)
    have bad : 1 ≤ 0 := by nb [G,E.symm]
    exact False.elim (Nat.not_succ_le_zero _ bad)
  · rintro rfl; rw [defectUnique D sharp54.2.1]

/-- Rigidity of the first band below one, including p=2. -/
theorem sharpGap (S : Ns n) (l : 12<n) (D : Defect n d) (below : n<(d+2)*(d+2)) :
    27*n=25*((d+2)*(d+2)) ↔ n=75 := by
  constructor
  · intro E
    rcases select S with sq | ⟨p,q,hp,hq,ne,rfl,F⟩ | R
    · exact False.elim (Nat.not_le_of_gt below ((squareIff S l D).mpr (.inl sq)))
    · rcases discr q 2 with e | e
      · subst q
        rw [doubledExact hp (hp.other ne) F D] at below
        exact False.elim (Nat.not_le_of_gt below (by nb []))
      rcases Nat.eq_or_lt_of_le (hq.other e) with Q | Q
      · rw [←Q] at ne l E D ⊢
        have gt := hp.other (by intro h; rw [h] at l; exact Nat.lt_irrefl _ l)
        have G := hp.ge5 ((Nat.eq_or_lt_of_le gt).resolve_left (Ne.symm ne))
        obtain ⟨a,A⟩ := pred hp.pos
        have L := pairLower hp three D.2 A rfl
        have T : 5*(d+2) ≤ 9*p := squareReflect (by nb [E.symm])
        have U : p ≤ 5 := by nb [mulL 5 L,mulE 10 A,T]
        rw [Nat.le_antisymm U G]
      · have T := Nat.le_trans (Nat.mul_le_mul_right (q*(p*p)) (hq.ge5 Q)) (widePair hp hq D.2)
        have bad : 1 ≤ 0 := by nb [mulL 6 T,E.symm,l]
        exact False.elim (Nat.not_succ_le_zero _ bad)
    · have bad : 1 ≤ 0 := by nb [mulL 6 (residualBand R l D.2),mulE 7 E.symm,l]
      exact False.elim (Nat.not_succ_le_zero _ bad)
  · rintro rfl; rw [defectUnique D sharp75.2]

/-- Final results for the executable A381803 function, not abstract budgets. -/
theorem a381803_square (S : Ns n) (l : 12<n) :
    (defect n+2)*(defect n+2) ≤ n ↔ Square n ∨ Double n := squareIff S l (defectCorrect S.1)

theorem a381803_cubic (R : Residual n) :
    n*n ≤ 4*((defect n+3)*(defect n+3)*(defect n+3)) ∧
    (n*n = 4*((defect n+3)*(defect n+3)*(defect n+3)) ↔ Tower n) ∧
    (4*((defect n+2)*(defect n+2)*(defect n+2)) ≤ n*n ↔ Tower n) :=
  ⟨residualCubic R (defectCorrect R.1.1),cubicEquality R (defectCorrect R.1.1),shiftTwo R (defectCorrect R.1.1)⟩

theorem a381803_gap (S : Ns n) (l : 12<n) (b : n<(defect n+2)*(defect n+2)) :
    27*n ≤ 25*((defect n+2)*(defect n+2)) ∧ (27*n = 25*((defect n+2)*(defect n+2)) ↔ n=75) :=
  ⟨gateLt S l (defectCorrect S.1) b,sharpGap S l (defectCorrect S.1) b⟩

theorem a381803_residual_gap (R : Residual n) (l : 12<n) :
    32*n ≤ 27*((defect n+2)*(defect n+2)) ∧ (32*n = 27*((defect n+2)*(defect n+2)) ↔ n=54) :=
  ⟨residualBand R l (defectCorrect R.1.1).2,sharpResidual R l (defectCorrect R.1.1)⟩

theorem a381803_six (hp : Prime p) (l : 5 ≤ p) : p*p+p ≤ defect (6*(p*p))+3 :=
  sixRescue hp l (defectCorrect (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hp.pos))).2

end Arithmetic
