module

public import Defect.Bands

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Arithmetic
open Grid
variable {n d : Nat}

theorem point8 : Residual 8 ∧ Defect 8 1 := by
  have S : Ns 8 := ⟨by decide,2,two,2,rfl⟩
  have R : Residual 8 := by
    refine ⟨S,?_,?_⟩
    · intro h; exact (show 1≠2 by decide) (recoverSq (t:=2) two h)
    · intro h; exact (recoverExc (t:=2) two h).2.1 rfl
  have D4 : Defect 4 0 := squarePin two rfl
  obtain ⟨k,H,E⟩ := bareSize (by decide) (squareSize two rfl) D4
  have T : Defect 8 k := by
    apply sizeEquiv (imageSize two.pos H) (fun _ => pullBare two ⟨2,rfl⟩)
    intro x hx; apply pushBare two ⟨2,rfl⟩ hx
    rcases dvdEM 2 x with h | h
    · exact h
    · have r := (rpOfPrime two h).sym
      exact False.elim (hx.2.1 (rpMul r (rpMul r r)).sym)
  have k1 : k=1 := cancel (c:=1) E
  rw [k1] at T; exact ⟨R,T⟩

theorem point12 : Defect 12 1 := by
  have o : Order 3 4 2 := by
    refine ⟨by decide,⟨0,2,rfl⟩,?_⟩
    intro i l u h
    have e : i=1 := Nat.le_antisymm (Nat.le_of_lt_succ u) l
    rw [e] at h
    exact (show (3:Nat)^1 ≠ 1 by decide) (h.unique (by decide) (by decide))
  exact ribbonPin two three (by decide) rfl rfl (orderTwo three (by decide)) ord2m3 o rfl

theorem smallSplit (S : Ns n) (hi : n≤12) : Square n ∨ n=8 ∨ n=12 := by
  obtain ⟨hn,p,hp,hd⟩ := S; obtain ⟨t,rfl⟩ := hd
  rcases Nat.eq_or_lt_of_le (facpos hn) with e | l
  · left; exact ⟨p,hp,by rw [←e,Nat.mul_one]⟩
  rcases discr p 2 with e | e
  · subst p; have U : t<4 := Nat.lt_of_not_ge fun h => (show ¬(16≤12) by decide) (Nat.le_trans (mulL 4 h) hi)
    rcases Nat.eq_or_lt_of_le l with A | A
    · rw [←A]; exact .inr (.inl rfl)
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ U) A]; exact .inr (.inr rfl)
  · have T := Nat.mul_le_mul (sqMono (hp.other e)) l
    exact False.elim ((show ¬(18≤12) by decide) (Nat.le_trans T hi))

theorem residualTiny (R : Residual n) (hi : n≤12) : n=8 := by
  rcases smallSplit R.1 hi with sq | e | e
  · exact False.elim (R.2.1 sq)
  · exact e
  · subst n; exact False.elim (R.2.2 twelve)

theorem allSquare (S : Ns n) (D : Defect n d) : (d+2)*(d+2) ≤ n ↔ Square n ∨ Double n ∨ n=12 := by
  constructor
  · intro H; rcases Nat.lt_or_ge 12 n with lo | hi
    · rcases squareConclusion S lo D H with g | g
      · exact .inl g
      · exact .inr (.inl g)
    rcases smallSplit S hi with g | e | e
    · exact .inl g
    · subst n; rw [defectUnique D point8.2] at H; exact False.elim ((by decide : ¬(9≤8)) H)
    · exact .inr (.inr e)
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,l,rfl,f⟩ | e)
    · rw [defectSquare hp D]; exact Nat.le_refl _
    · rw [doubledExact hp l f D]; nb []
    · subst n; rw [defectUnique D point12]; decide

theorem allResidualBand (R : Residual n) (D : Defect n d) :
    9*n ≤ 8*((d+2)*(d+2)) ∧ (9*n = 8*((d+2)*(d+2)) ↔ n=8) ∧
    (n≠8 → 32*n ≤ 27*((d+2)*(d+2)) ∧ (32*n = 27*((d+2)*(d+2)) ↔ n=54)) := by
  rcases Nat.lt_or_ge 12 n with l | hi
  · have B := residualBand R l D.2
    have k : 9*n < 8*((d+2)*(d+2)) := by
      apply Nat.lt_of_not_ge; intro h
      have bad : 1 ≤ 0 := by nb [mulL 2 B,mulL 7 h,R.1.1]
      exact Nat.not_succ_le_zero _ bad
    have ne : n≠8 := by intro e; rw [e] at l; exact (by decide : ¬(12<8)) l
    exact ⟨Nat.le_of_lt k,⟨fun h => False.elim (Nat.ne_of_lt k h),fun h => False.elim (ne h)⟩,
      fun _ => ⟨B,sharpResidual R l D⟩⟩
  · have e := residualTiny R hi; subst n; rw [defectUnique D point8.2]; decide

theorem a381803_all_square (S : Ns n) :
    (defect n+2)*(defect n+2) ≤ n ↔ Square n ∨ Double n ∨ n=12 := allSquare S (defectCorrect S.1)

theorem a381803_all_residual (R : Residual n) :
    9*n ≤ 8*((defect n+2)*(defect n+2)) ∧ (9*n = 8*((defect n+2)*(defect n+2)) ↔ n=8) ∧
    (n≠8 → 32*n ≤ 27*((defect n+2)*(defect n+2)) ∧ (32*n = 27*((defect n+2)*(defect n+2)) ↔ n=54)) :=
  allResidualBand R (defectCorrect R.1.1)

theorem a381803_all_gap (S : Ns n) (b : n<(defect n+2)*(defect n+2)) :
    27*n ≤ 25*((defect n+2)*(defect n+2)) ∧ (27*n = 25*((defect n+2)*(defect n+2)) ↔ n=75) := by
  rcases Nat.lt_or_ge 12 n with l | hi
  · exact a381803_gap S l b
  rcases smallSplit S hi with sq | e | e
  · exact False.elim (Nat.not_le_of_gt b ((a381803_all_square S).mpr (.inl sq)))
  · subst n; rw [defectUnique (defectCorrect (by decide)) point8.2]; decide
  · exact False.elim (Nat.not_le_of_gt b ((a381803_all_square S).mpr (.inr (.inr e))))

end Arithmetic
