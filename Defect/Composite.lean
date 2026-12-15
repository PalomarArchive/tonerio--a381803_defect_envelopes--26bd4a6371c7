module

public import Defect.Even

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 2000
namespace Arithmetic
open Grid
variable {a b d e k m n p q r t u v w : Nat}

theorem above5 (h : 5 ≤ p) (e : p=a+1) : p*p*p ≤ 2*(a*a*a) := by
  obtain ⟨x,H⟩ := diff (show 4 ≤ a by nb [h,e])
  rw [e,H]; nb []

theorem oddSeed (hr : Prime r) (l : 2 < r) (hq : Prime q) (h : r ≤ q) : Slope (r*q) (r*r) 4 := by
  rcases Nat.eq_or_lt_of_le (show 3 ≤ q by nb [l,h]) with Q | Q
  · have R : 3 = r := Nat.le_antisymm l (by nb [h,Q.symm])
    rw [←R,←Q]; exact ⟨6,phiSquare three rfl,by decide⟩
  rcases Nat.eq_or_lt_of_le l with R | R
  · rw [←R,Nat.mul_comm 3 q]
    rcases Nat.eq_or_lt_of_le (hq.ge5 Q) with E | E
    · rw [←E]; exact ⟨8,phiStep (phiPrime three rfl) three.pos five rfl,by decide⟩
    obtain ⟨x,Qx⟩ := pred hq.pos
    exact ⟨x*2,phiStep (phiPrime three rfl) three.pos hq Qx,by nb [mulL 21 (fourfold (hq.ge7 E) Qx)]⟩
  obtain ⟨x,Rx⟩ := pred hr.pos; obtain ⟨y,Qy⟩ := pred hq.pos
  have H := Nat.mul_le_mul (above5 (hr.ge5 R) Rx) (above5 (hq.ge5 Q) Qy)
  rw [Nat.mul_comm r q]
  exact ⟨y*x,phiStep (phiPrime hr Rx) hr.pos hq Qy,by nb [mulL (r*r*r*q*q) h,H]⟩

theorem firstRepeated (hr : Prime r) (h : 1 < u) (least : Least r u)
    (ne : ¬Exceptional (r*(r*u))) (D : Budget (r*(r*u)) d) : Strict (r*(r*u)) d := by
  rcases discr r 2 with e | e
  · subst r; exact evenRepeated h ne D
  have l := hr.other e
  obtain ⟨q,hq,hd,_⟩ := leastPrime h
  have s := oddSeed hr l hq (least q hq hd)
  obtain ⟨t,rfl⟩ := hd
  have ct : Clear (r*q) t := by
    intro z hz hzt
    have L := least z hz (dvdTrans hzt (dvdR _ _))
    rcases Nat.eq_or_lt_of_le L with E | E
    · rw [←E]; exact .inl (dvdL _ _)
    · exact .inr (hz.ge5 (by nb [l,E]))
  have pos := Nat.mul_pos hq.pos (facpos (Nat.lt_trans (by decide) h))
  apply repeated hr (Nat.lt_of_lt_of_le hr.big (lefac _ pos)) (dvdL _ _) _ D
  rw [←assoc]
  exact s.extend (by decide) (Nat.mul_pos hr.pos hq.pos) (facpos pos) ct

/- The three-prime cut: p is repeated, q is the least prime outside p in
   the remaining factor, and r is the least prime in n. -/
theorem compositeSeed (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (lp : r < p) (lq : r < q) (ne : p ≠ q) (avoid : ¬(r=2 ∧ p=3 ∧ q=5)) :
    Slope (q*(p*p)) (2*(r*r)) 1 := by
  have pp : 2 < p := by nb [hr.big,lp]
  have qp : 2 < q := by nb [hr.big,lq]
  rcases discr r 2 with R | R
  · subst r
    rcases Nat.eq_or_lt_of_le pp with P | P
    · have L : 3 < q := (Nat.eq_or_lt_of_le qp).resolve_left (fun e => ne (P.symm.trans e))
      have G := hq.ge7 ((Nat.eq_or_lt_of_le (hq.ge5 L)).resolve_left fun e => avoid ⟨rfl,P.symm,e.symm⟩)
      obtain ⟨y,E⟩ := pred hq.pos; rw [←P]
      exact ⟨y*6,phiStep (phiSquare three rfl) (by decide) hq E,by nb [mulL 162 (fourfold G E)]⟩
    obtain ⟨x,X⟩ := pred hp.pos; obtain ⟨y,Y⟩ := pred hq.pos
    have Q : 8*(q*q) ≤ 9*(y*y*y) := by
      obtain ⟨t,T⟩ := diff (show 2 ≤ y by nb [qp,Y]); rw [Y,T]; nb []
    have H := Nat.mul_le_mul (above5 (hp.ge5 P) X) Q
    refine ⟨y*(p*x),phiStep (phiSquare hp X) (Nat.mul_pos hp.pos hp.pos) hq Y,
      Nat.le_of_mul_le_mul_left (c:=18) ?_ (by decide)⟩
    nb [mulL (8*q*q*p*p*p*p) (sqMono (hp.ge5 P)),mulL (p*p*p) H]
  have L := hr.other R
  have P := hp.ge5 (by nb [L,lp]); have Q := hq.ge5 (by nb [L,lq])
  have G : 8*(r*r) ≤ p*p*q := by
    rcases Nat.eq_or_lt_of_le L with E | E
    · rw [←E]; exact Nat.le_trans (show 8*(3*3) ≤ 5*5*5 by decide) (Nat.mul_le_mul (sqMono P) Q)
    apply Nat.le_trans _ (Nat.mul_le_mul (sqMono (show r+1 ≤ p from lp)) lq)
    obtain ⟨z,Z⟩ := diff (hr.ge5 E); rw [Z]; nb []
  obtain ⟨x,X⟩ := pred hp.pos; obtain ⟨y,Y⟩ := pred hq.pos
  have H := Nat.mul_le_mul (above5 P X) (above5 Q Y)
  refine ⟨y*(p*x),phiStep (phiSquare hp X) (Nat.mul_pos hp.pos hp.pos) hq Y,
    Nat.le_of_mul_le_mul_left (c:=4) ?_ (by decide)⟩
  nb [mulL (p*p*p*p*q*q) G,mulL (p*p*p) H]

theorem separatedCore (hr : Prime r) (hp : Prime p) (hq : Prime q)
    (lp : r < p) (lq : r < q) (ne : p ≠ q) (ht : 0 < t) (C : Clear (q*(p*p)) t)
    (rp : RelPrime (q*(p*p)*t) r) (ng : ¬Generates r (q*(p*p)*t))
    (D : Budget (r*(q*(p*p)*t)) d) : Strict (r*(q*(p*p)*t)) d := by
  have hm := Nat.mul_pos hq.pos (Nat.mul_pos hp.pos hp.pos)
  have pos := Nat.mul_pos hm ht
  have useSeed (f : ¬(r=2 ∧ p=3 ∧ q=5)) := separated hr pos rp ng
    ((compositeSeed hp hq hr lp lq ne f).extend (by decide) hm ht C) D
  rcases discr r 2 with a | a
  · rcases discr p 3 with b | b
    · rcases discr q 5 with c | c
      · subst r; subst p; subst q
        have F : Phi 45 24 := phiStep (phiSquare three rfl) (by decide) five rfl
        rcases Nat.eq_or_lt_of_le ht with e | l
        · rw [←e,Nat.mul_one] at D rp ng ⊢
          have h := splitBound two (by decide) rp F ng D
          have L : 12 ≤ d := Nat.le_of_mul_le_mul_left (c:=2) h (by decide)
          exact strictStep (k:=14) (by decide) (by nb [L])
        · have s : Slope 45 4 1 := ⟨24,F,by decide⟩
          exact separated two pos rp ng (s.more (by decide) hm l C (by decide) (by decide)) D
      · exact useSeed fun e => c e.2.2
    · exact useSeed fun e => b e.2.1
  · exact useSeed fun e => a e.1

theorem stripPower (hp : Prime p) (h : 0 < t) :
    ∃ w v, t=w*v ∧ Supported p w ∧ 0 < v ∧ ¬p ∣ v := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases dvdEM p t with hd | hd
    · obtain ⟨b,rfl⟩ := hd; have hb := facpos h
      obtain ⟨w,v,e,H,V,k⟩ := ih b (mulbig hp.big hb) hb
      exact ⟨p*w,v,by rw [e,assoc],(supportedDvd hp.pos (dvdRefl _)).mul H,V,k⟩
    · exact ⟨1,t,(Nat.one_mul _).symm,supportedOne _,h,hd⟩

theorem splitCase (hr : Prime r) (hp : Prime p) (lp : r < p) (sw : Supported p w)
    (hv : 1 < v) (nov : ¬p ∣ v) (least : Least r v)
    (rp : RelPrime (p*p*(w*v)) r) (D : Budget (r*(p*p*(w*v))) d) : Strict (r*(p*p*(w*v))) d := by
  obtain ⟨q,hq,hd,lo⟩ := leastPrime hv
  have ne : p ≠ q := fun e => nov (by rw [e]; exact hd)
  have nd : r ≠ q := by
    intro e; rw [←e] at hd
    exact rp r hr (dvdTrans hd (dvdTrans (dvdR w v) (dvdR _ _))) (dvdRefl _)
  have lq := (Nat.eq_or_lt_of_le (least q hq hd)).resolve_left nd
  have c : RelPrime (p*p*w) v := by
    have a := rpOfPrime hp nov
    have b : RelPrime w v := fun x hx hxw hxv => a x hx (sw.2 x hx hxw) hxv
    exact (rpMul (rpMul a.sym a.sym) b.sym).sym
  have l1 : 2 < p*p*w := Nat.lt_of_lt_of_le (show 2 < p by nb [hr.big,lp])
    (Nat.le_trans (lefac _ hp.pos) (lefac _ sw.1))
  have l2 : 2 < v := Nat.lt_of_lt_of_le (show 2 < q by nb [hr.big,lq]) (dvdLe hd (by nb [hv]))
  have ng : ¬Generates r (p*p*(w*v)) := by
    rw [show p*p*(w*v)=v*(p*p*w) by nb []] at rp ⊢
    exact noncyclic l1 l2 c rp
  obtain ⟨y,rfl⟩ := hd
  have safe : Clear (q*(p*p)) (w*y) := by
    intro x hx h
    rcases hx.split h with hw | hy
    · exact .inl (dvdTrans (sw.2 x hx hw) (dvdTrans (dvdL _ _) (dvdR _ _)))
    have L := lo x hx (dvdTrans hy (dvdR _ _))
    rcases Nat.eq_or_lt_of_le L with e | e
    · rw [←e]; exact .inl (dvdL _ _)
    · exact .inr (hx.ge5 (by nb [hr.big,lq,e]))
  rw [show p*p*(w*(q*y))=q*(p*p)*(w*y) by nb []] at rp ng D ⊢
  exact separatedCore hr hp hq lp lq ne (Nat.mul_pos sw.1 (facpos (Nat.lt_trans (by decide) hv))) safe rp ng D

end Arithmetic
