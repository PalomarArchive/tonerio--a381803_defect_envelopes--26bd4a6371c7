module

public import Defect.Second

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Arithmetic
open Grid
variable {a b d i j k m n p q x y : Nat}

/-- Exact 3/4 to 5/9 gap. The arithmetically delicate p=2 branch is separate. -/
def TripleRay (n : Nat) := ∃ p, Prime p ∧ 3<p ∧ n=3*(p*p) ∧ Full2 p 3
def Leading (n : Nat) := Square n ∨ Double n ∨ TripleRay n ∨ n=54
def Below (n d : Nat) := 9*n < 5*((d+2)*(d+2))
def Bands (n d : Nat) := Leading n ∨ n=20 ∨ n=45 ∨ Below n d

theorem ribbonPin (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (A : p=a+1) (B : q=b+1)
    (P : Order q p i) (Q : Order p q j) (O : Order q (p*p) k)
    (e : d+1+i+j+k = a+b+b*a+p*a) : Defect (q*(p*p)) d := by
  apply pin (Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos)); intro t D
  exact cancel (cancel (cancel (cancel ((exactRibbon hp hq ne A B P Q O D).trans e.symm))))

theorem point20 : Defect 20 4 :=
  ribbonPin two five (by decide) rfl rfl (orderTwo five (by decide)) ord2m5 ord5m4 rfl
theorem point28 : Defect 28 8 :=
  ribbonPin two seven (by decide) rfl rfl (orderTwo seven (by decide)) ord2m7 ord7m4 rfl
theorem point45 : Defect 45 7 :=
  ribbonPin three five (by decide) rfl rfl ord5m3 ord3m5 ord5m9 rfl

theorem leadingHigh (g : Leading n) (D : Defect n d) : 3*((d+2)*(d+2)) ≤ 4*n := by
  rcases g with ⟨p,hp,rfl⟩ | ⟨p,hp,l,rfl,F⟩ | ⟨p,hp,l,rfl,a,A,V⟩ | e
  · rw [defectSquare hp D]; nb []
  · rw [doubledExact hp l F D]; nb []
  · have ne := Ne.symm (Nat.ne_of_lt l)
    have co := rpDistinct hp three ne
    have G := genFull (Nat.mul_pos hp.pos hp.pos) (rpMul co.sym co.sym).sym (squareSize hp A) V
    have I := ordFull hp.pos co (primeSize hp A) (fullDown hp (dvdRefl _) G)
    obtain ⟨j,J⟩ := orderExists three.pos co.sym
    have H := exactRibbon hp three ne A rfl I J V D
    have E : d+2+j=2*p+1 := by nb [H,mulE 2 A.symm]
    have L : d+2 ≤ 2*p := by nb [E,J.1]
    nb [mulL 3 (sqMono L)]
  · subst n; rw [defectUnique D sharp54.2.1]; decide

theorem belowOf (h : k≤d+2) (num : 9*n < 5*(k*k)) : Below n d :=
  Nat.lt_of_lt_of_le num (mulL 5 (sqMono h))

theorem narrowPair (hp : Prime p) (hq : Prime q) (P : 2<p) (Q : 5≤q) (D : Budget (q*(p*p)) d) :
    q*(p*p)=45 ∨ Below (q*(p*p)) d := by
  obtain ⟨a,A⟩ := pred hp.pos; obtain ⟨b,B⟩ := pred hq.pos
  have l := pairLower hp hq D A B
  have cut (h : 2*a+b<a*b) : Below (q*(p*p)) d := by
    have C : p*(q+1)<2*(d+2) := by rw [A,B]; nb [h,mulL 2 l]
    have G : 36*q ≤ 5*((q+1)*(q+1)) := by
      obtain ⟨x,e⟩ := diff Q; rw [e]; nb []
    have S := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt C))
      (Nat.mul_lt_mul_of_pos_right C (show 0<2*(d+2) by nb []))
    unfold Below; apply Nat.lt_of_not_ge; intro bad
    have f : 1 ≤ 0 := by nb [mulL (p*p) G,Nat.mul_lt_mul_of_pos_left S (show 0<5 by decide),mulL 4 bad]
    exact False.elim (Nat.not_succ_le_zero _ f)
  rcases Nat.eq_or_lt_of_le P with e | e
  · rcases Nat.eq_or_lt_of_le Q with z | z
    · rw [←e,←z]; exact .inl rfl
    · have aa : a=2 := cancel (c:=1) (by nb [A.symm,e.symm])
      right; apply cut; rw [aa]; nb [z,B]
  · obtain ⟨u,U⟩ := diff (show 3≤a by nb [e,A])
    obtain ⟨v,V⟩ := diff (show 4≤b by nb [Q,B])
    right; apply cut; rw [U,V]; nb []

theorem rayBands (E : Exceptional n) (lo : 12<n) (D : Defect n d) : Bands n d := by
  obtain ⟨p,q,hp,hq,ne,rfl,F⟩ := E
  rcases discr q 2 with e | e
  · subst q; exact .inl (.inr (.inl ⟨p,hp,hp.other ne,rfl,F⟩))
  rcases Nat.eq_or_lt_of_le (hq.other e) with e | e
  · rw [←e] at ne lo F ⊢
    have P := hp.other (by intro a; rw [a] at lo; exact Nat.lt_irrefl _ lo)
    have G := (Nat.eq_or_lt_of_le P).resolve_left (Ne.symm ne)
    exact .inl (.inr (.inr (.inl ⟨p,hp,G,rfl,F⟩)))
  right
  rcases discr p 2 with P | P
  · subst p
    rcases Nat.eq_or_lt_of_le (hq.ge5 e) with E | E
    · rw [←E]; exact .inl rfl
    rcases Nat.eq_or_lt_of_le (hq.ge7 E) with G | G
    · rw [←G] at D ⊢; rw [defectUnique D point28]; right; right; unfold Below; decide
    have L := Nat.le_trans (Nat.mul_le_mul_right (q*(2*2)) (hq.ge11 G)) (widePair two hq D.2)
    right; right; unfold Below; nb [L,lo]
  · exact .inr (narrowPair hp hq (hp.other P) (hq.ge5 e) D.2)

theorem towerBands (T : Tower n) (D : Defect n d) : Bands n d := by
  obtain ⟨p,hp,l,rfl,F⟩ := T
  rcases Nat.eq_or_lt_of_le l with e | e
  · rw [←e]; exact .inl (.inr (.inr (.inr rfl)))
  have L := hp.ge5 e
  have H := towerExact hp l F D
  have A : 9*p+2 < 2*(p*p) := by obtain ⟨x,X⟩ := diff L; rw [X]; nb []
  have B : 9*p < 2*(d+2) := by nb [A,mulE 2 H.symm]
  have C : 4*(p*p) ≤ 5*(d+2) := by nb [sqMono L,mulE 5 H.symm]
  have J := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right B (Nat.mul_pos (show 0<4 by decide)
    (Nat.mul_pos hp.pos hp.pos))) (Nat.mul_le_mul_left _ C)
  right; right; right; unfold Below; apply Nat.lt_of_not_ge; intro bad
  have f : 1 ≤ 0 := by nb [J,mulL 2 bad]
  exact Nat.not_succ_le_zero _ f

/-- A second-envelope point at or above 5/9 must lie below 29. -/
theorem smallWindow (hn : 0<n) (G : 8*(n*n) ≤ 9*((x+2)*(x+2)*(x+2))) (h : 5*(x*x) ≤ 9*n) : n<29 := by
  rcases Nat.lt_or_ge x 8 with e | L
  · have l : x+2 ≤ 9 := by nb [e]
    apply Nat.lt_of_not_ge; intro k
    have W := Nat.le_trans (mulL 8 (sqMono k)) (Nat.le_trans G (mulL 9 (cbMono l)))
    exact (show ¬(8*(29*29) ≤ 9*(9*9*9)) by decide) W
  change 8 ≤ x at L
  have A : 4*(x+2) ≤ 5*x := by nb [L]
  have B : (x+2)*(x+2) ≤ 3*n := Nat.le_of_mul_le_mul_left (c:=16) (by nb [sqMono A,mulL 5 h]) (by decide)
  have C : 8*n ≤ 27*(x+2) := Nat.le_of_mul_le_mul_left (c:=n) (by nb [G,mulL (9*(x+2)) B]) hn
  have E : 32*(x+2) ≤ 9*n := by nb [mulL 8 A,mulL (5*x) L,h]
  have f : 1 ≤ 0 := by nb [mulL 8 E,mulL 9 C]
  exact False.elim (Nat.not_succ_le_zero _ f)

theorem windowBands (R : Residual n) (lo : 12<n) (hi : n<29) (D : Defect n d) : Bands n d := by
  obtain ⟨p,hp,hd⟩ := R.1.2; obtain ⟨t,rfl⟩ := hd
  have pos := facpos R.1.1
  rcases Nat.eq_or_lt_of_le pos with E | T
  · rw [←E,Nat.mul_one] at R; exact False.elim (R.2.1 ⟨p,hp,rfl⟩)
  rcases discr p 2 with P | P
  · subst p
    have a : 4≤t := Nat.le_of_not_lt (fun l => Nat.not_le_of_gt lo (mulL 4 (Nat.le_of_lt_succ l)))
    have b : t<8 := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt hi (Nat.le_trans (by decide) (mulL 4 h)))
    rcases Nat.eq_or_lt_of_le a with E | a
    · subst t
      have B := cubeBill two (by decide) ⟨2,rfl⟩ phi4 D.2
      exact .inr (.inr (.inr (belowOf (k:=6) (by nb [B]) (by decide))))
    rcases Nat.eq_or_lt_of_le a with E | a
    · subst t; exact .inr (.inl rfl)
    rcases Nat.eq_or_lt_of_le a with E | a
    · subst t
      have B : 7 ≤ d+2 := by
        apply Nat.le_of_not_lt; intro b
        have L : d+4 ≤ 8 := by nb [b]
        exact Nat.not_le_of_gt (tight24 D.2) (mulL 9 (cbMono L))
      exact .inr (.inr (.inr (belowOf B (by decide))))
    have E : t=7 := Nat.le_antisymm (Nat.le_of_lt_succ b) a
    subst t; rw [defectUnique D point28]; right; right; right; unfold Below; decide
  rcases Nat.eq_or_lt_of_le (hp.other P) with E | l
  · subst p
    have U : t<4 := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt hi (Nat.le_trans (by decide) (mulL 9 h)))
    rcases Nat.eq_or_lt_of_le T with e | e
    · subst t; exact .inl (.inr (.inl ⟨3,three,by decide,rfl,2,rfl,ord2m9⟩))
    have e3 : t=3 := Nat.le_antisymm (Nat.le_of_lt_succ U) e
    subst t; have B := cubeBill three three.big (dvdRefl 3) (phiPrime three rfl) D.2
    exact .inr (.inr (.inr (belowOf (k:=8) (by nb [B]) (by decide))))
  · exact False.elim (Nat.not_le_of_gt hi (Nat.le_trans (by decide) (Nat.mul_le_mul (sqMono (hp.ge5 l)) T)))

theorem allBands (S : Ns n) (lo : 12<n) (D : Defect n d) : Bands n d := by
  rcases select S with sq | E | R
  · exact .inl (.inl sq)
  · exact rayBands E lo D
  rcases residualSplit R D.2 with s | T
  · rcases discr n 162 with e | e
    · subst n; rw [defectUnique D point162.2]; right; right; right; unfold Below; decide
    have H : Revised n := ⟨R,fun T => Nat.not_le_of_gt s ((shiftTwo R D).mpr T)⟩
    rcases Nat.lt_or_ge (9*n) (5*((d+2)*(d+2))) with L | L
    · exact .inr (.inr (.inr L))
    · exact windowBands R lo (smallWindow S.1 (secondBound H e D).1 L) D
  · exact towerBands T D

theorem bandSummary (S : Ns n) (lo : 12<n) (D : Defect n d) :
    (3*((d+2)*(d+2)) ≤ 4*n ↔ Leading n) ∧
    (4*n < 3*((d+2)*(d+2)) → 9*n ≤ 5*((d+2)*(d+2)) ∧ (9*n = 5*((d+2)*(d+2)) ↔ n=20 ∨ n=45)) := by
  have W (b : 9*n ≤ 5*((d+2)*(d+2))) : 4*n < 3*((d+2)*(d+2)) := by
    apply Nat.lt_of_not_ge; intro u
    have f : 1 ≤ 0 := by nb [mulL 5 u,mulL 3 b,lo]
    exact Nat.not_succ_le_zero _ f
  have hit (g : n=20 ∨ n=45) : 9*n=5*((d+2)*(d+2)) := by
    rcases g with E | E
    · subst n; rw [defectUnique D point20]
    · subst n; rw [defectUnique D point45]
  refine ⟨⟨?_,fun h => leadingHigh h D⟩,?_⟩
  · intro G; rcases allBands S lo D with h | h | h | h
    · exact h
    · exact False.elim (Nat.not_le_of_gt (W (Nat.le_of_eq (hit (.inl h)))) G)
    · exact False.elim (Nat.not_le_of_gt (W (Nat.le_of_eq (hit (.inr h)))) G)
    · exact False.elim (Nat.not_le_of_gt (W (Nat.le_of_lt h)) G)
  · intro low; rcases allBands S lo D with h | h | h | h
    · exact False.elim (Nat.not_le_of_gt low (leadingHigh h D))
    · exact ⟨Nat.le_of_eq (hit (.inl h)),fun _ => .inl h,hit⟩
    · exact ⟨Nat.le_of_eq (hit (.inr h)),fun _ => .inr h,hit⟩
    · exact ⟨Nat.le_of_lt h,fun E => False.elim (Nat.ne_of_lt h E),hit⟩

theorem a381803_bands (S : Ns n) (lo : 12<n) :
    (3*((defect n+2)*(defect n+2)) ≤ 4*n ↔ Leading n) ∧
    (4*n < 3*((defect n+2)*(defect n+2)) → 9*n ≤ 5*((defect n+2)*(defect n+2)) ∧
      (9*n = 5*((defect n+2)*(defect n+2)) ↔ n=20 ∨ n=45)) := bandSummary S lo (defectCorrect S.1)

end Arithmetic
