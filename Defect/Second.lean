module

public import Defect.SecondPowers

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Arithmetic
open Grid
variable {a b c d e m n p q r t u v w : Nat}

theorem secondPowerCut (hr : Prime r) (hp : Prime p) (lp : r < p) (sw : Supported p w)
    (ne : ¬Exceptional (r*(p*p*w))) (nt : ¬Tower (r*(p*p*w)))
    (nx : r*(p*p*w) ≠ 162) (D : Defect (r*(p*p*w)) d) : Tight (r*(p*p*w)) d ∨ Third (r*(p*p*w)) := by
  rcases Nat.eq_or_lt_of_le sw.1 with e | l
  · rw [←e,Nat.mul_one] at ne D ⊢
    exact .inl (tightRibbon hp hr (Ne.symm (Nat.ne_of_lt lp)) ne D.2)
  obtain ⟨q,hq,hd,_⟩ := leastPrime l
  have qp := hp.indiv hq.big (sw.2 q hq hd); subst q
  obtain ⟨u,rfl⟩ := hd
  have su : Supported p u := ⟨facpos sw.1,fun _ hz h => sw.2 _ hz (dvdTrans h (dvdR _ _))⟩
  rcases Nat.eq_or_lt_of_le su.1 with E | E
  · rcases discr r 2 with R | R
    · subst r; rw [←E,show p*p*(p*1)=p*(p*p) by nb []] at D nt ⊢
      exact .inl (secondDouble hp lp nt D.2)
    rcases Nat.eq_or_lt_of_le (hr.other R) with H | H
    · rw [←H,←E,show p*p*(p*1)=p*(p*p) by nb []] at D ⊢; rw [←H] at lp
      exact tripleAlt hp lp D
    · exact .inl (secondHigher hr hp lp su (.inl (hr.ge5 H)) nx D.2)
  · exact .inl (secondHigher hr hp lp su (.inr E) nx D.2)

theorem secondSplit (R : Revised n) (nx : n≠162) (D : Defect n d) : Tight n d ∨ Third n := by
  obtain ⟨⟨⟨hn,p,hp,hd⟩,ns,ne⟩,nt⟩ := R
  have pn := dvdTrans (dvdL _ _) hd
  obtain ⟨r,hr,rn,least⟩ := leastPrime (Nat.lt_of_lt_of_le hp.big (dvdLe pn hn))
  obtain ⟨m,rfl⟩ := rn
  rcases dvdEM r m with rm | rm
  · obtain ⟨u,rfl⟩ := rm
    rcases Nat.eq_or_lt_of_le (facpos (facpos hn)) with e | l
    · rw [←e,Nat.mul_one] at ns; exact False.elim (ns ⟨r,hr,rfl⟩)
    · exact .inl (tightRepeated hr l (least.onDvd (dvdTrans (dvdR _ _) (dvdR _ _))) ne D.2)
  have rp := rpOfPrime hr rm
  have pr : r ≠ p := by
    intro e; subst p
    obtain ⟨t,ht⟩ := hd; rw [assoc] at ht; exact rm ⟨t,mcancel hr.pos ht⟩
  have lp := (Nat.eq_or_lt_of_le (least p hp pn)).resolve_left pr
  have co := rpDistinct hr hp pr
  obtain ⟨t,rfl⟩ := dropRel hr.pos (rpMul co co) hd
  obtain ⟨w,v,E,S,hv,H⟩ := stripPower hp (facpos (facpos hn))
  subst t
  rcases Nat.eq_or_lt_of_le hv with e | l
  · rw [←e,Nat.mul_one] at D ne nt nx ⊢; exact secondPowerCut hr hp lp S ne nt nx D
  · exact .inl (mixCase hr hp lp S l H (least.onDvd (dvdTrans (dvdR _ _)
      (dvdTrans (dvdR _ _) (dvdR _ _)))) rp.sym D.2)

theorem compositeTail (hp : Prime p) (ha : 1<a) (hb : 1<b) : Residual (p*p*(a*b)) := by
  have l := mulbig ha (Nat.lt_trans (show 0<1 by decide) hb)
  have L := Nat.lt_trans hb l
  refine ⟨⟨Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) (Nat.lt_trans (by decide) L),p,hp,dvdL _ _⟩,
    fun s => Nat.ne_of_lt L (recoverSq hp s),?_⟩
  intro e; exact Nat.ne_of_lt l ((recoverExc hp e).1.indiv hb (dvdR _ _))

theorem point162 : Revised 162 ∧ Defect 162 23 := by
  have R : Residual 162 := compositeTail three two.big (show 1<9 by decide)
  have D : Defect 162 23 := by
    apply pin (by decide); intro d K
    have s := supportedDvd three.pos (dvdRefl 3)
    have S : Supported 3 27 := s.mul (s.mul s)
    have c : RelPrime 27 2 := (rpOfPrime two (remNo (x:=1) (t:=13) (by decide) (by decide) rfl)).sym
    have X := phiProductSize two rfl (show 0<27 by decide) c (cubeSize three rfl)
    have Y := phiPowerSize (p:=3) (m:=27) (a:=2)
      (phiRepeat (phiCube three rfl) (by decide) three ⟨9,rfl⟩) three rfl
    have H := defectStep three two (by decide) S ⟨9,rfl⟩ X Y ord2m81 sharp54.2.1 K
    exact cancel (cancel (H.trans (show 6+1*(3*3*2)+27*2=23+1+54 from rfl)))
  exact ⟨⟨R,fun t => (show 162*162 ≠ 4*((23+3)*(23+3)*(23+3)) by decide) ((cubicEquality R D).mpr t)⟩,D⟩

theorem point375 : Revised 375 ∧ Defect 375 46 ∧ Third 375 := by
  have R : Residual 375 := compositeTail five three.big five.big
  have D : Defect 375 46 := by
    apply pin (by decide); intro d K
    have H := exactCube five three (by decide) rfl rfl ord3m5 ord5m3 ord3m25 ord3m125 K
    exact cancel (cancel (cancel (cancel (cancel (H.trans
      (show 4+2+2*4+5*4+2*(5*4)+5*5*4=46+2+4+2+20+100 from rfl))))))
  exact ⟨⟨R,fun t => (show 375*375 ≠ 4*((46+3)*(46+3)*(46+3)) by decide) ((cubicEquality R D).mpr t)⟩,
    D,5,4,five,by decide,rfl,rfl,ord3m125,ord5m3⟩

theorem secondBound (R : Revised n) (nx : n≠162) (D : Defect n d) :
    8*(n*n) ≤ 9*((d+4)*(d+4)*(d+4)) ∧ (8*(n*n) = 9*((d+4)*(d+4)*(d+4)) ↔ Third n) := by
  rcases secondSplit R nx D with h | t
  · exact ⟨Nat.le_of_lt h,fun e => False.elim (Nat.ne_of_lt h e),fun g => thirdValue g D⟩
  · exact ⟨Nat.le_of_eq (thirdValue t D),fun _ => t,fun g => thirdValue g D⟩

theorem a381803_next (R : Revised n) (nx : n≠162) :
    8*(n*n) ≤ 9*((defect n+4)*(defect n+4)*(defect n+4)) ∧
    (8*(n*n) = 9*((defect n+4)*(defect n+4)*(defect n+4)) ↔ Third n) :=
  secondBound R nx (defectCorrect R.1.1.1)

theorem a381803_shift (c : Nat) :
    (∀ n, Revised n → 8*(n*n) ≤ 9*((defect n+c)*(defect n+c)*(defect n+c))) ↔ 6 ≤ c := by
  constructor
  · intro h; have H := h 162 point162.1
    rw [defectUnique (defectCorrect (by decide)) point162.2] at H
    apply Nat.le_of_not_lt; intro l
    have L : 23+c ≤ 28 := Nat.add_le_add_left (Nat.le_of_lt_succ l) 23
    exact (show ¬(8*(162*162) ≤ 9*(28*28*28)) by decide) (Nat.le_trans H (mulL 9 (cbMono L)))
  · intro l n R
    have x : 8*(n*n) ≤ 9*((defect n+6)*(defect n+6)*(defect n+6)) := by
      rcases discr n 162 with e | e
      · rw [e,defectUnique (defectCorrect (by decide)) point162.2]; decide
      · exact Nat.le_trans (a381803_next R e).1 (mulL 9 (cbMono (Nat.add_le_add_left (by decide) _)))
    exact Nat.le_trans x (mulL 9 (cbMono (Nat.add_le_add_left l _)))

theorem a381803_secondary (R : Revised n) :
    3*(n*n) ≤ 4*((defect n+4)*(defect n+4)*(defect n+4)) ∧
    (3*(n*n) = 4*((defect n+4)*(defect n+4)*(defect n+4)) ↔ n=162) := by
  rcases discr n 162 with e | e
  · rw [e,defectUnique (defectCorrect (by decide)) point162.2]; decide
  · have G := (a381803_next R e).1
    have K : 3*(n*n) < 4*((defect n+4)*(defect n+4)*(defect n+4)) := by
      apply Nat.lt_of_not_ge; intro bad
      have L := mulL 7 bad
      have H : 1 ≤ 0 := by nb [L,mulL 3 G,Nat.mul_pos R.1.1.1 R.1.1.1]
      exact Nat.not_succ_le_zero _ H
    exact ⟨Nat.le_of_lt K,fun f => False.elim (Nat.ne_of_lt K f),fun h => False.elim (e h)⟩

end Arithmetic
