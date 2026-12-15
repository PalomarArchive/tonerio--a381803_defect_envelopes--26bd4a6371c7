module

public import Defect.SecondCubes

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Arithmetic
open Grid
variable {a b d k m n p q r s t u v w z : Nat}

theorem bill12a (hm : 1<m) (d2 : 2 ∣ m) (d3 : 3 ∣ m) (F : Phi m k)
    (D : Budget (2*(3*m)) d) : 5*k ≤ d+2 := by
  have pos : 0<m := by nb [hm]
  obtain ⟨i,I,H⟩ := primeCost two (Nat.lt_trans hm (mulbig three.big pos)) (dvdTrans d2 (dvdR _ _))
    (phiRepeat F pos three d3)
  obtain ⟨j,J,K⟩ := primeCost three (Nat.lt_trans hm (mulbig two.big pos)) (dvdTrans d3 (dvdR _ _))
    (phiRepeat F pos two d2)
  rw [show 3*(2*m)=2*(3*m) by nb []] at K
  have B := H.pair K (Nat.mul_pos two.pos (Nat.mul_pos three.pos pos)) (by decide) D
  nb [I,J,B]

theorem bill12b (hz : 2<z) (odd : RelPrime 2 z) (h3 : ¬3 ∣ z) (F : Phi (2*z) k)
    (D : Budget (2*(3*(2*z))) d) : 3*k ≤ d+1 := by
  have h : 0<z := by nb [hz]
  have r2 := rpDistinct three two (by decide)
  have rel := (rpMul r2 (rpMul r2 (rpOfPrime three h3))).sym
  have ng : ¬Generates 3 (2*(2*z)) := by
    rw [←assoc] at rel ⊢
    exact noncyclic hz (by decide) (rpMul odd.sym odd.sym) rel
  have pos := Nat.mul_pos two.pos h
  obtain ⟨i,I,H⟩ := primeCost two (Nat.lt_of_lt_of_le three.big (lefac _ pos))
    (dvdTrans (dvdL _ _) (dvdR _ _)) (phiStep F pos three rfl)
  obtain ⟨j,J,K⟩ := rootCost three (Nat.mul_pos two.pos pos) rel (phiRepeat F pos two (dvdL _ _)) ng
  rw [show 3*(2*(2*z))=2*(3*(2*z)) by nb []] at K
  have B := H.pair K (Nat.mul_pos two.pos (Nat.mul_pos three.pos pos)) (by decide) D
  nb [I,Nat.le_of_mul_le_mul_left J (by decide),B]

theorem scaled12 (m a k : Nat) (Y : 32*(m*m) ≤ a*a*a*(k*k*k)) (b : a*k<d+4) : Tight (2*(3*m)) d :=
  tightOf (k:=a*k) (by nb [mulL 9 Y]) b

theorem tight12 (hz : 1<z) (L : Least 3 z) (D : Budget (2*(2*(3*z))) d) : Tight (2*(2*(3*z))) d := by
  rw [show 2*(3*z)=3*(2*z) by nb []] at D ⊢
  have odd : RelPrime 2 z := rpOfPrime two (fun h => Nat.not_le_of_gt (show 2<3 by decide) (L 2 two h))
  have pos : 0<z := by nb [hz]
  rcases dvdEM 3 z with h | h
  · have hd := dvdTrans h (dvdR 2 z)
    have b (k) (F : Phi (2*z) k) := bill12a (mulbig two.big pos |> Nat.lt_trans hz) (dvdL _ _) hd F D
    obtain ⟨t,rfl⟩ := h
    rcases Nat.eq_or_lt_of_le (facpos pos) with E | E
    · rw [←E] at b ⊢
      exact tightStep (k:=12) (by decide) (by nb [b 2 phi6])
    · have S : Slope 6 2 9 := ⟨2,phi6,by decide⟩
      have G : Slope (2*(3*t)) 4 9 := by
        rw [←assoc 2 3 t]
        exact S.more (by decide) (by decide) E (clearSix ⟨3,rfl⟩ ⟨2,rfl⟩ t) (by decide) (by decide)
      obtain ⟨k,F,H⟩ := G.tune (c:=32) (d:=5*5*5) (by decide) (by decide)
      exact scaled12 _ 5 k H (by nb [b k F])
  have G := L.from5 h
  have Hz : 2 < z := by
    obtain ⟨q,hq,hd,_⟩ := leastPrime hz; exact Nat.lt_of_lt_of_le (show 2<5 by decide) (Nat.le_trans (G _ hq hd) (dvdLe hd pos))
  have b (k) (F : Phi (2*z) k) := bill12b Hz odd h F D
  have base : Slope 2 1 4 := ⟨1,phi2,by decide⟩
  have applySlope (S : Slope (2*z) 32 27) : Tight (2*(3*(2*z))) d := by
    obtain ⟨k,F,H⟩ := S
    exact scaled12 _ 3 k H (by nb [b k F])
  rcases primeOrProduct hz G with prime | ⟨p,q,t,hp,hq,ht,E,P,Q,T⟩
  · rcases Nat.eq_or_lt_of_le (G _ prime (dvdRefl _)) with E | E
    · rw [←E] at b ⊢; exact tightStep (k:=15) (by decide) (by nb [b 4 phi10])
    rcases Nat.eq_or_lt_of_le (prime.ge7 E) with E | E
    · rw [←E] at b ⊢
      have F : Phi (2*7) 6 := phiStep phi2 (by decide) seven rfl
      exact tightStep (k:=21) (by decide) (by nb [b 6 F])
    exact applySlope (base.rate (by decide) two.pos prime (Nat.le_trans (by decide) (prime.ge11 E))
      (by nb [mulL 27 (prime.ge11 E)]))
  · apply applySlope; rw [E,←assoc 2 p _,←assoc (2*p) q t]
    have S : Slope (2*p) 5 8 := base.rate (by decide) two.pos hp P (by nb [mulL 8 P])
    have Y := Nat.le_trans P Q
    have W : Slope (2*p*q) 32 27 := S.rate (by decide) (Nat.mul_pos two.pos hp.pos) hq Y (by nb [mulL 135 Y])
    exact W.extend (by decide) (Nat.mul_pos (Nat.mul_pos two.pos hp.pos) hq.pos) ht (T.clear Y _)

theorem tightEvenSeed (hm : 1<m) (hd : 2 ∣ m) (F : Phi m k) (s : 2*(m*m) ≤ k*k*k)
    (num : 8*(2*m*(2*m)) < 9*((k+3)*(k+3)*(k+3))) (ht : 0<t) (C : Clear m t)
    (D : Budget (2*(m*t)) d) : Tight (2*(m*t)) d := by
  rcases Nat.eq_or_lt_of_le ht with e | l
  · rw [←e,Nat.mul_one] at D ⊢; exact tightSmall two hm hd F D num
  have S : Slope m 2 1 := ⟨k,F,by nb [s]⟩
  exact tightRepeat two (Nat.lt_of_lt_of_le hm (lefac _ ht)) (dvdMul hd t)
    (S.more (by decide) (by nb [hm]) l C (by decide) (by decide)) D

theorem smallestFive (hp : Prime p) (hq : Prime q) (P : 5 ≤ p) (Q : p ≤ q) (ht : 0<t) (T : Least q t)
    (D : Budget (2*(2*(p*(q*t)))) d) : Tight (2*(2*(p*(q*t)))) d := by
  rw [←assoc 2 p _,←assoc (2*p) q t] at D ⊢
  have pos := Nat.mul_pos two.pos hp.pos
  have C := T.clear (Nat.le_trans P Q) (2*p*q)
  have A : Slope 2 1 4 := ⟨1,phi2,by decide⟩
  have finish (S : Slope (2*p*q) 32 9) : Tight (2*(2*p*q*t)) d := by
    exact tightRepeat two (Nat.lt_of_lt_of_le two.big (Nat.le_trans (lefac 2 hp.pos)
      (Nat.le_trans (lefac _ hq.pos) (lefac _ ht)))) (dvdMul (dvdMul (dvdL _ _) _) _)
      (S.extend (by decide) (Nat.mul_pos pos hq.pos) ht C) D
  rcases Nat.eq_or_lt_of_le P with e | e
  · subst p
    rcases Nat.eq_or_lt_of_le Q with e | e
    · subst q
      have F : Phi 50 20 := phiRepeat phi10 (by decide) five ⟨2,rfl⟩
      exact tightEvenSeed (by decide) ⟨25,rfl⟩ F (by decide) (by decide) ht C D
    rcases Nat.eq_or_lt_of_le (hq.ge7 e) with e | e
    · subst q
      have F : Phi 70 24 := phiStep phi10 (by decide) seven rfl
      exact tightEvenSeed (by decide) ⟨35,rfl⟩ F (by decide) (by decide) ht C D
    have S : Slope 10 3 5 := ⟨4,phi10,by decide⟩
    apply finish; apply S.raise (by decide); intro k F
    obtain ⟨x,X⟩ := pred hq.pos
    have L : 10 ≤ x := by nb [hq.ge11 e,X]
    have G : 4*q ≤ 5*x := by nb [mulE 4 X,L]
    have H : 6*(q*q) ≤ x*x*x := Nat.le_of_mul_le_mul_left (c:=25)
      (by nb [Nat.mul_le_mul (sqMono G) L]) (by decide)
    rw [Nat.mul_comm (2*5) q]
    exact ⟨x,phiStep F (by decide) hq X,by nb [mulL 27 H]⟩
  have G := hp.ge7 e
  have S : Slope (2*p) 1 1 := A.four (by decide) two.pos hp G (by decide)
  exact finish (S.four (by decide) pos hq (Nat.le_trans G Q) (by decide))

end Arithmetic
