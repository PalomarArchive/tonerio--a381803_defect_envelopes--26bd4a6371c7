module

public import Defect.SecondMix

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b d k m n p q r t u v w : Nat}

theorem cubeBill (hp : Prime p) (hm : 1 < m) (hd : p ∣ m) (F : Phi m k)
    (D : Budget (p*(p*m)) d) : (p+1)*k ≤ d+2 := by
  have pos : 0<m := by nb [hm]
  obtain ⟨i,I,H⟩ := primeCost hp (Nat.lt_trans hm (mulbig hp.big pos)) (dvdL _ _) (phiRepeat F pos hp hd)
  obtain ⟨j,J,K⟩ := squareCost hp hm hd F
  rw [assoc p p m] at K
  have B := H.pair K (Nat.mul_pos hp.pos (Nat.mul_pos hp.pos pos)) (Nat.ne_of_lt (mulbig hp.big hp.pos)) D
  nb [I,J,B]

theorem chargeCube (hp : Prime p) (hm : 1<m) (hd : p ∣ m) (S : Slope m (8*p*p*p*p) (9*(p+1)*(p+1)*(p+1)))
    (D : Budget (p*(p*m)) d) : Tight (p*(p*m)) d := by
  obtain ⟨k,F,H⟩ := S
  exact tightOf (k:=(p+1)*k) (by nb [H]) (by nb [cubeBill hp hm hd F D])

theorem chargeEight (hm : 2 ∣ m) (pos : 0<m) (S : Slope m 8 15) (D : Budget (2*(2*m)) d) : Tight (2*(2*m)) d :=
  chargeCube two (dvdLe hm pos) hm (S.tune (by decide) (by decide)) D

theorem tight24 (D : Budget 24 d) : Tight 24 d := by
  have rel : RelPrime 8 3 := (rpOfPrime three (remNo (x:=2) (t:=2) (by decide) (by decide) rfl)).sym
  have ng : ¬Generates 3 8 := fun G => (ordFull (by decide) rel (cubeSize two rfl) G).2.2 2
    (by decide) (by decide) ⟨0,1,rfl⟩
  obtain ⟨i,I,H⟩ := primeCost two (by decide) ⟨6,rfl⟩ phi12
  obtain ⟨j,J,K⟩ := squareCost two (by decide) ⟨3,rfl⟩ phi6
  obtain ⟨t,T,L⟩ := rootCost three (by decide) rel (phiCube two rfl) ng
  have B := H.triple K L (by decide) (by decide) (by decide) (by decide) D
  have t2 : 2 ≤ t := Nat.le_of_mul_le_mul_left (c:=2) T (by decide)
  exact tightStep (k:=10) (by decide) (by nb [I,J,B,t2])

theorem chargeEightTail (hm : 2 ∣ m) (mp : 0<m) (ht : 0<t) (S : Slope m 8 15) (C : Clear m t)
    (D : Budget (2*(2*(m*t))) d) : Tight (2*(2*(m*t))) d :=
  chargeEight (dvdMul hm t) (Nat.mul_pos mp ht) (S.extend (by decide) mp ht C) D

theorem eightSmall (F : Phi m k) (g : 1<m) (hd : 2 ∣ m) (D : Budget (2*(2*m)) d)
    (num : 8*((2*(2*m))*(2*(2*m))) < 9*((3*k+2)*(3*k+2)*(3*k+2))) : Tight (2*(2*m)) d :=
  tightStep num (by nb [cubeBill two g hd F D])

theorem chargeEightThree (hw : 0<w) (D : Budget (2*(2*(6*w))) d) : Tight (2*(2*(6*w))) d := by
  rcases Nat.eq_or_lt_of_le hw with E | l
  · rw [←E,Nat.mul_one] at D ⊢; exact tight24 D
  obtain ⟨q,hq,hd,_⟩ := leastPrime l; obtain ⟨v,rfl⟩ := hd
  have hv := facpos hw
  rw [←assoc 6 q v] at D ⊢
  rcases discr q 2 with Q | Q
  · subst q; rcases Nat.eq_or_lt_of_le hv with E | L
    · rw [←E,Nat.mul_one] at D ⊢; exact eightSmall phi12 (by decide) ⟨6,rfl⟩ D (by decide)
    have S : Slope 12 4 9 := ⟨4,phi12,by decide⟩
    exact chargeEight (dvdMul ⟨6,rfl⟩ v) (Nat.mul_pos (by decide) hv)
      (S.more (by decide) (by decide) L (clear6 2 _) (by decide) (by decide)) D
  have H : Slope (6*q) 8 15 := by
    rcases Nat.eq_or_lt_of_le (hq.other Q) with E | E
    · rw [←E]; exact ⟨6,phi18,by decide⟩
    have S : Slope 6 2 9 := ⟨2,phi6,by decide⟩
    exact S.rate (by decide) (by decide) hq (hq.ge5 E) (by nb [mulL 30 (hq.ge5 E)])
  exact chargeEightTail (dvdMul ⟨3,rfl⟩ q) (Nat.mul_pos (by decide) hq.pos) hv H (clear6 q _) D

theorem chargeEightAll (ht : 0<t) (D : Budget (2*(2*(2*t))) d) : Tight (2*(2*(2*t))) d := by
  rcases dvdEM 3 t with h | h
  · obtain ⟨w,rfl⟩ := h; rw [←assoc 2 3 w] at D ⊢; exact chargeEightThree (facpos ht) D
  rcases Nat.eq_or_lt_of_le ht with E | l
  · rw [←E,Nat.mul_one] at D ⊢; exact eightSmall phi2 (by decide) (dvdRefl _) D (by decide)
  obtain ⟨q,hq,hd,_⟩ := leastPrime l
  have nq : q≠3 := by intro e; rw [e] at hd; exact h hd
  obtain ⟨v,rfl⟩ := hd; have hv := facpos ht; have C := (clearTwo h).drop
  rw [←assoc 2 q v] at D ⊢
  rcases discr q 2 with Q | Q
  · subst q; rcases Nat.eq_or_lt_of_le hv with E | L
    · rw [←E,Nat.mul_one] at D ⊢; exact eightSmall phi4 (by decide) ⟨2,rfl⟩ D (by decide)
    have S : Slope 4 1 2 := ⟨2,phi4,by decide⟩
    exact chargeEight (dvdMul ⟨2,rfl⟩ v) (Nat.mul_pos (by decide) hv)
      (S.more (by decide) (by decide) L C (by decide) (by decide)) D
  have G := hq.ge5 ((Nat.eq_or_lt_of_le (hq.other Q)).resolve_left (Ne.symm nq))
  have S : Slope 2 1 4 := ⟨1,phi2,by decide⟩
  exact chargeEightTail (dvdL _ _) (Nat.mul_pos two.pos hq.pos) hv
    (S.rate (by decide) two.pos hq G (by nb [mulL 15 G])) C D

theorem tightTriple (hp : Prime p) (ht : 0<t) (least : Least p t) (D : Budget (p*(p*(p*t))) d) :
    Tight (p*(p*(p*t))) d := by
  rcases Nat.eq_or_lt_of_le ht with E | L
  · rw [←E,Nat.mul_one] at D ⊢
    obtain ⟨a,A⟩ := pred hp.pos
    have B := cubeBill hp hp.big (dvdRefl _) (phiPrime hp A) D
    exact tightOf (k:=p*p) (by nb []) (by nb [B,mulE (p+1) A])
  rcases discr p 2 with e | e
  · subst p; exact chargeEightAll ht D
  have lp := hp.other e
  apply chargeCube hp (Nat.lt_of_lt_of_le hp.big (lefac _ ht)) (dvdL _ _) _ D
  rcases Nat.eq_or_lt_of_le lp with P | P
  · rw [←P] at least ⊢
    have S : Slope 3 8 9 := ⟨2,phiPrime three rfl,by decide⟩
    exact S.more (by decide) three.pos L (least.with3 (dvdRefl 3)) (by decide) (by decide)
  have g := hp.ge5 P
  have S : Slope (p*t) p 1 := (atLeast5 hp g).more (by decide) hp.pos L (least.clear g p) (by decide) (by nb [])
  exact S.tune (by decide) (by nb [])

end Arithmetic
