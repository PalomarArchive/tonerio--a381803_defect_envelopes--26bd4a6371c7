module

public import Defect.Slope

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {a b d k m n p q r t u v : Nat}

theorem phi2 : Phi 2 1 := phiPrime two rfl
theorem phi4 : Phi 4 2 := phiSquare two rfl
theorem phi6 : Phi 6 2 := phiStep phi2 (by decide) three rfl
theorem phi10 : Phi 10 4 := phiStep phi2 (by decide) five rfl
theorem phi12 : Phi 12 4 := phiRepeat phi6 (by decide) two ⟨3,rfl⟩
theorem phi18 : Phi 18 6 := phiRepeat phi6 (by decide) three ⟨2,rfl⟩
theorem phi20 : Phi 20 8 := phiStep phi4 (by decide) five rfl
theorem phi24 : Phi 24 8 := phiRepeat phi12 (by decide) two ⟨6,rfl⟩
theorem phi30 : Phi 30 8 := phiStep phi6 (by decide) five rfl
theorem phi42 : Phi 42 12 := phiStep phi6 (by decide) seven rfl

theorem twelve : Exceptional 12 := by
  refine ⟨2,3,two,three,by decide,rfl,1,rfl,by decide,⟨0,2,rfl⟩,?_⟩
  intro i l u h
  have e : i=1 := Nat.le_antisymm (Nat.le_of_lt_succ u) l
  rw [e] at h
  exact (show (3:Nat)^1 ≠ 1 by decide) (h.unique (by decide) (by decide))

theorem case24 (D : Budget 24 d) : Strict 24 d := by
  obtain ⟨i,l,H⟩ := primeCost two (by decide) ⟨6,rfl⟩ phi12
  obtain ⟨j,r,K⟩ := squareCost two (by decide) ⟨3,rfl⟩ phi6
  have L := H.pair K (by decide) (by decide) D
  exact strictStep (k:=6) (by decide) (by nb [l,r,L])

theorem case60 (D : Budget 60 d) : Strict 60 d := by
  have rp : RelPrime 20 3 := (rpOfPrime three (remNo (x:=2) (t:=6) (by decide) (by decide) rfl)).sym
  have g : ¬Generates 3 20 := noncyclic (a:=4) (b:=5) (by decide) (by decide)
    (rpOfPrime five (dvdNotSmall (by decide) (show 4<5 by decide))).sym rp
  obtain ⟨i,l,H⟩ := primeCost two (by decide) ⟨15,rfl⟩ phi30
  obtain ⟨j,r,K⟩ := rootCost three (by decide) rp phi20 g
  have L := H.pair K (by decide) (by decide) D
  have J : 4 ≤ j := Nat.le_of_mul_le_mul_left (c:=2) r (by decide)
  exact strictStep (k:=13) (by decide) (by nb [l,J,L])

theorem Clear.drop (h : Clear m (q*t)) : Clear (m*q) t := by
  intro p hp hd
  rcases h p hp (dvdTrans hd (dvdR _ _)) with e | e
  · exact .inl (dvdMul e _)
  · exact .inr e

theorem evenUse (hm : 1 < m) (h2 : 2 ∣ m) (ht : 0 < t)
    (S : Slope (m*t) 4 4) (D : Budget (2*(m*t)) d) : Strict (2*(m*t)) d :=
  repeated two (Nat.lt_of_lt_of_le hm (lefac m ht)) (dvdMul h2 t) S D

theorem evenDouble (hm : 1 < m) (h2 : 2 ∣ m) (F : Phi m k) (g : m*m ≤ 2*(k*k*k))
    (base : Budget (2*m) d → Strict (2*m) d) (ht : 0 < t) (C : Clear m t)
    (D : Budget (2*(m*t)) d) : Strict (2*(m*t)) d := by
  rcases Nat.eq_or_lt_of_le ht with e | l
  · rw [←e,Nat.mul_one] at D ⊢; exact base D
  have s : Slope m 1 2 := ⟨k,F,by nb [g]⟩
  exact evenUse hm h2 ht (s.more (by decide) (by nb [hm]) l C (by decide) (by decide)) D

theorem fourfold (l : 7 ≤ q) (e : q=a+1) : 4*(q*q) ≤ a*a*a := by
  obtain ⟨x,X⟩ := diff (show 6 ≤ a by nb [l,e]); rw [e,X]; nb []

theorem evenNoThree (h : 1 < u) (h3 : ¬3 ∣ u) (D : Budget (2*(2*u)) d) : Strict (2*(2*u)) d := by
  obtain ⟨q,hq,hd,_⟩ := leastPrime h
  have ne : q ≠ 3 := by intro e; rw [e] at hd; exact h3 hd
  obtain ⟨t,rfl⟩ := hd
  have ht := facpos (Nat.lt_trans (by decide) h)
  have C := (clearTwo h3).drop
  rw [←assoc 2 q t] at D ⊢
  rcases discr q 2 with e | e
  · subst q
    exact evenDouble (by decide) ⟨2,rfl⟩ phi4 (by decide)
      (fun B => closedSlope two (by decide) ⟨2,rfl⟩ phi4 B (by decide)) ht C D
  have l := hq.ge5 ((Nat.eq_or_lt_of_le (hq.other e)).resolve_left (Ne.symm ne))
  rcases Nat.eq_or_lt_of_le l with e | e
  · subst q
    exact evenDouble (by decide) ⟨5,rfl⟩ phi10 (by decide)
      (fun B => closedSlope two (by decide) ⟨5,rfl⟩ phi10 B (by decide)) ht C D
  have S : Slope (2*q) 4 4 := by
    rw [Nat.mul_comm]
    obtain ⟨x,he⟩ := pred hq.pos
    exact ⟨x*1,phiStep phi2 (by decide) hq he,by nb [mulL 4 (fourfold (hq.ge7 e) he)]⟩
  have m := Nat.mul_pos two.pos hq.pos
  exact evenUse (lefac 2 hq.pos) (dvdL _ _) ht (S.extend (by decide) m ht C) D

theorem clear6 (q t : Nat) : Clear (6*q) t := clearSix (dvdMul ⟨3,rfl⟩ q) (dvdMul ⟨2,rfl⟩ q) t

theorem evenTwelve (ht : 0 < t) (D : Budget (2*(12*t)) d) : Strict (2*(12*t)) d := by
  rcases Nat.eq_or_lt_of_le ht with e | l
  · rw [←e,Nat.mul_one] at D ⊢; exact case24 D
  obtain ⟨q,hq,hd,_⟩ := leastPrime l
  obtain ⟨v,rfl⟩ := hd
  have hv := facpos ht
  rw [←assoc 12 q v] at D ⊢
  rcases discr q 2 with e | e
  · subst q
    exact evenDouble (by decide) ⟨12,rfl⟩ phi24 (by decide)
      (fun B => closedSlope two (by decide) ⟨12,rfl⟩ phi24 B (by decide)) hv (clear6 4 _) D
  have c := clearSix (m:=12) ⟨6,rfl⟩ ⟨4,rfl⟩ (q*v)
  have s : Slope 12 4 9 := ⟨4,phi12,by decide⟩
  have g : Slope (12*q) 4 4 := by
    rw [Nat.mul_comm]
    exact s.step9 (by decide) (by decide) hq (c q hq (dvdL _ _)) (hq.other e) (by decide)
  exact evenUse (Nat.lt_of_lt_of_le (show 1<12 by decide) (lefac _ hq.pos)) (dvdMul ⟨6,rfl⟩ q) hv
    (g.extend (by decide) (Nat.mul_pos (by decide) hq.pos) hv c.drop) D

theorem evenSix (hv : 0 < v) (ne : ¬Exceptional (2*(6*v))) (D : Budget (2*(6*v)) d) : Strict (2*(6*v)) d := by
  rcases Nat.eq_or_lt_of_le hv with e | l
  · rw [←e] at ne; exact False.elim (ne twelve)
  obtain ⟨q,hq,hd,_⟩ := leastPrime l
  obtain ⟨t,rfl⟩ := hd; have ht := facpos hv
  rw [←assoc 6 q t] at D ⊢
  rcases discr q 2 with e | e
  · subst q; exact evenTwelve ht D
  rcases Nat.eq_or_lt_of_le (hq.other e) with e | e
  · subst q
    exact evenDouble (by decide) ⟨9,rfl⟩ phi18 (by decide)
      (fun B => closedSlope two (by decide) ⟨9,rfl⟩ phi18 B (by decide)) ht (clear6 3 _) D
  rcases Nat.eq_or_lt_of_le (hq.ge5 e) with e | e
  · subst q; exact evenDouble (by decide) ⟨15,rfl⟩ phi30 (by decide) case60 ht (clear6 5 _) D
  rcases Nat.eq_or_lt_of_le (hq.ge7 e) with e | e
  · subst q
    exact evenDouble (by decide) ⟨21,rfl⟩ phi42 (by decide)
      (fun B => closedSlope two (by decide) ⟨21,rfl⟩ phi42 B (by decide)) ht (clear6 7 _) D
  have s : Slope (6*q) 4 4 := by
    rw [Nat.mul_comm]
    obtain ⟨x,he⟩ := pred hq.pos
    have A : 3*q ≤ 4*x := by nb [hq.ge11 e,mulE 4 he]
    have B := Nat.mul_le_mul (sqMono A) (show 8 ≤ x by nb [hq.ge11 e,he])
    exact ⟨x*2,phiStep phi6 (by decide) hq he,by nb [mulL 2 B]⟩
  exact evenUse (Nat.lt_of_lt_of_le (show 1<6 by decide) (lefac _ hq.pos)) (dvdMul ⟨3,rfl⟩ q) ht
    (s.extend (by decide) (Nat.mul_pos (by decide) hq.pos) ht (clear6 _ _)) D

theorem evenRepeated (h : 1 < u) (ne : ¬Exceptional (2*(2*u))) (D : Budget (2*(2*u)) d) : Strict (2*(2*u)) d := by
  rcases dvdEM 3 u with hd | hd
  · obtain ⟨v,rfl⟩ := hd
    rw [←assoc 2 3 v] at D ne ⊢
    exact evenSix (facpos (Nat.lt_trans (by decide) h)) ne D
  · exact evenNoThree h hd D

end Arithmetic
