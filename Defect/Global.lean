module

public import Defect.Towers

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Arithmetic
open Grid
variable {a b d m n p q r t u v w x : Nat}

theorem dropRel (ha : 0 < a) (h : RelPrime a b) (hd : b ∣ a*t) : b ∣ t := by
  rw [Nat.mul_comm] at hd; exact common ha h hd (dvdR _ _)

theorem residualSplit (h : Residual n) (D : Budget n d) : Strict n d ∨ Tower n := by
  obtain ⟨⟨hn,p,hp,hd⟩,ns,ne⟩ := h
  have pn := dvdTrans (dvdL _ _) hd
  obtain ⟨r,hr,rn,least⟩ := leastPrime (Nat.lt_of_lt_of_le hp.big (dvdLe pn hn))
  obtain ⟨m,rfl⟩ := rn
  rcases dvdEM r m with rm | rm
  · obtain ⟨u,rfl⟩ := rm
    rcases Nat.eq_or_lt_of_le (facpos (facpos hn)) with e | l
    · rw [←e,Nat.mul_one] at ns; exact False.elim (ns ⟨r,hr,rfl⟩)
    · exact .inl (firstRepeated hr l (fun q hq hu => least q hq
        (dvdTrans hu (dvdTrans (dvdR _ _) (dvdR _ _)))) ne D)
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
  · rw [←e,Nat.mul_one] at D ne ⊢; exact powerCut hr hp lp S ne D
  · exact .inl (splitCase hr hp lp S l H (fun q hq hdv => least q hq
      (dvdTrans hdv (dvdTrans (dvdR _ _) (dvdTrans (dvdR _ _) (dvdR _ _))))) rp.sym D)

theorem residualCubic (h : Residual n) (D : Defect n d) : n*n ≤ 4*((d+3)*(d+3)*(d+3)) := by
  rcases residualSplit h D.2 with S | ⟨p,hp,l,rfl,_⟩
  · exact Nat.le_trans (Nat.le_of_lt S) (mulL 4 (cbMono (Nat.le_succ _)))
  · nb [mulL 4 (cbMono (towerLower hp l D.2))]

theorem smallNotSq (hp : Prime p) (hq : Prime q) (ne : p ≠ q) : ¬p*p ∣ q := by
  intro h
  have e := hq.indiv hp.big (dvdTrans (dvdL _ _) h)
  exact ne e

theorem notPair (hp : Prime p) (hq : Prime q) (ne : p ≠ q) : ¬Ns (p*q) := by
  rintro ⟨_,r,hr,h⟩
  rcases hr.split (dvdTrans (dvdL _ _) h) with a | a
  · have e := hp.indiv hr.big a; subst r
    obtain ⟨t,ht⟩ := h; rw [assoc] at ht; exact ne (hq.indiv hp.big ⟨t,mcancel hp.pos ht⟩)
  · have e := hq.indiv hr.big a; subst r
    obtain ⟨t,ht⟩ := h; rw [Nat.mul_comm p q,assoc] at ht
    exact ne (hp.indiv hq.big ⟨t,mcancel hq.pos ht⟩).symm

theorem uniqueRepeated (hp : Prime p) (hq : Prime q) (hr : Prime r) (hd : p*p ∣ r*(q*q)) : p=q := by
  rcases discr p q with e | e
  · exact e
  have rp := rpDistinct hp hq e
  have co := rpMul rp rp
  rw [Nat.mul_comm r (q*q)] at hd
  have h := dropRel (Nat.mul_pos hq.pos hq.pos) (rpMul co.sym co.sym) hd
  have f := hr.indiv hp.big (dvdTrans (dvdL _ _) h); subst r
  exact False.elim (Nat.not_le_of_gt (mulbig hp.big hp.pos) (dvdLe h hp.pos))

theorem recoverSq (hp : Prime p) (h : Square (p*p*t)) : 1=t := by
  obtain ⟨q,hq,e⟩ := h
  have hd : p ∣ q*q := dvdTrans (dvdL p p) ⟨t,e.symm⟩
  have eq := hq.indiv hp.big ((hp.split hd).elim id id); subst q
  exact mcancel (Nat.mul_pos hp.pos hp.pos) ((Nat.mul_one _).trans e.symm)

theorem recoverExc (hp : Prime p) (h : Exceptional (p*p*t)) : Prime t ∧ p ≠ t ∧ Full2 p t := by
  obtain ⟨q,r,hq,hr,ne,e,F⟩ := h
  have eq := uniqueRepeated hp hq hr ⟨t,e.symm⟩; subst q
  have tr := mcancel (Nat.mul_pos hp.pos hp.pos) (e.trans (Nat.mul_comm _ _)); subst t
  exact ⟨hr,ne,F⟩

theorem select (h : Ns n) : Square n ∨ Exceptional n ∨ Residual n := by
  obtain ⟨p,hp,hd⟩ := h.2; obtain ⟨t,rfl⟩ := hd
  rcases discr 1 t with e | e
  · left; exact ⟨p,hp,by rw [←e,Nat.mul_one]⟩
  have other (f : ¬(Prime t ∧ p ≠ t ∧ Full2 p t)) : Residual (p*p*t) :=
    ⟨h,fun s => e (recoverSq hp s),fun z => f (recoverExc hp z)⟩
  right; rcases primeEM t with ht | ht
  · rcases discr p t with pt | pt
    · exact .inr (other fun g => g.2.1 pt)
    have m := Nat.mul_pos hp.pos hp.pos
    have rp := (rpMul (rpDistinct ht hp (Ne.symm pt)) (rpDistinct ht hp (Ne.symm pt))).sym
    obtain ⟨k,o⟩ := orderExists m rp
    rcases outsideOrFull m o with ⟨x,hx,f⟩ | G
    · right; apply other; rintro ⟨_,_,a,A,H⟩
      exact f (genFull m rp (squareSize hp A) H x hx)
    · obtain ⟨a,A⟩ := pred hp.pos
      exact .inl ⟨p,t,hp,ht,pt,Nat.mul_comm _ _,a,A,ordFull m rp (squareSize hp A) G⟩
  · exact .inr (other fun g => ht g.1)

theorem squareReflect (h : a*a ≤ b*b) : a ≤ b := by
  apply Nat.le_of_not_lt; intro l
  have hb := Nat.lt_of_le_of_lt (Nat.zero_le _) l
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt l))
    (Nat.mul_lt_mul_of_pos_right l hb)) h

theorem strictBand (h : Ns n) (lo : 12 < n) (s : n*n < 4*(x*x*x)) : 32*n < 27*(x*x) := by
  apply Nat.lt_of_not_ge; intro L
  change 27*(x*x) ≤ 32*n at L
  rcases Nat.lt_or_ge x 6 with small | big
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with e | e
    · rw [e] at L s
      have u : n < 23 := Nat.lt_of_not_ge fun l => Nat.not_le_of_gt s (Nat.le_trans (by decide) (sqMono l))
      have l : 22 ≤ n := Nat.le_of_not_lt (fun k =>
        (by decide : ¬(27*(5*5) ≤ 32*21)) (Nat.le_trans L (mulL 32 (Nat.le_of_lt_succ k))))
      rw [Nat.le_antisymm (Nat.le_of_lt_succ u) l] at h; exact notPair two eleven (by decide) h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with E | E
    · rw [E] at L s
      have u : n < 16 := Nat.lt_of_not_ge fun l => Nat.not_le_of_gt s (sqMono l)
      have l : 14 ≤ n := Nat.le_of_not_lt (fun k =>
        (by decide : ¬(27*(4*4) ≤ 32*13)) (Nat.le_trans L (mulL 32 (Nat.le_of_lt_succ k))))
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with A | A
      · rw [A] at h; exact notPair three five (by decide) h
      · rw [Nat.le_antisymm (Nat.le_of_lt_succ A) l] at h; exact notPair two seven (by decide) h
    have bad : 13*13 < 4*(3*3*3) := Nat.lt_of_le_of_lt (sqMono lo)
      (Nat.lt_of_lt_of_le s (mulL 4 (cbMono (Nat.le_of_lt_succ E))))
    exact (by decide : ¬(13*13 < 4*(3*3*3))) bad
  have R : 5*(x*x) ≤ 6*n := Nat.le_of_mul_le_mul_left (c:=32) (by nb [mulL 6 L]) (by decide)
  have B := sqMono R
  have T := mulL (25*x*x*x) big
  have H := Nat.mul_lt_mul_of_pos_left s (show 0<36 by decide)
  have q : 1 ≤ 0 := by nb [B,T,H]
  exact Nat.not_succ_le_zero _ q

theorem towerBand (l : 2 < p) (h : p*p ≤ d+3) : 32*(2*(p*(p*p))) ≤ 27*((d+2)*(d+2)) := by
  have A : 8*p+3 ≤ 3*(p*p) := by
    obtain ⟨x,e⟩ := diff (show 3 ≤ p from l); rw [e]; nb []
  have P : 8*p ≤ 3*(d+2) := by nb [A,mulL 3 h]
  have Q : 8*(p*p) ≤ 9*(d+2) := by nb [sqMono (show 3 ≤ p from l),mulL 9 h]
  nb [Nat.mul_le_mul P Q]

theorem residualBand (h : Residual n) (lo : 12 < n) (D : Budget n d) : 32*n ≤ 27*((d+2)*(d+2)) := by
  rcases residualSplit h D with s | ⟨p,hp,l,rfl,_⟩
  · exact Nat.le_of_lt (strictBand h.1 lo s)
  · exact towerBand l (towerLower hp l D)

theorem pairLower (hp : Prime p) (hq : Prime q) (D : Budget (q*(p*p)) d)
    (A : p=a+1) (B : q=b+1) : a*b+1 ≤ d+2 := by
  rw [show q*(p*p)=p*(p*q) by nb []] at D
  have T := repeatBound hp (Nat.lt_of_lt_of_le hp.big (lefac _ hq.pos)) (dvdL _ _)
    (phiStep (phiPrime hq B) hq.pos hp A) D
  nb [T]

theorem widePair (hp : Prime p) (hq : Prime q) (D : Budget (q*(p*p)) d) :
    q*(q*(p*p)) ≤ 4*((d+2)*(d+2)) := by
  obtain ⟨a,A⟩ := pred hp.pos; obtain ⟨b,B⟩ := pred hq.pos
  have L := pairLower hp hq D A B
  have F : p*q ≤ 2*(d+2) := by
    have W : a+b ≤ a*b+1 := by
      obtain ⟨x,X⟩ := diff (show 1 ≤ a by nb [hp.big,A]); obtain ⟨y,Y⟩ := diff (show 1 ≤ b by nb [hq.big,B])
      rw [X,Y]; nb []
    rw [A,B]; nb [W,mulL 2 L]
  nb [sqMono F]

theorem pairBand (hp : Prime p) (hq : Prime q) (ne : p ≠ q) (lo : 12 < q*(p*p))
    (l : 2 < q) (D : Budget (q*(p*p)) d) : 27*(q*(p*p)) ≤ 25*((d+2)*(d+2)) := by
  obtain ⟨a,A⟩ := pred hp.pos; obtain ⟨b,B⟩ := pred hq.pos
  have L := pairLower hp hq D A B
  rcases Nat.eq_or_lt_of_le l with e | e
  · rw [←e] at lo ne B ⊢
    have gt : 2 < p := hp.other (by intro h; rw [h] at lo; exact Nat.lt_irrefl _ lo)
    have G := hp.ge5 ((Nat.eq_or_lt_of_le gt).resolve_left (Ne.symm ne))
    have E : b=2 := cancel (c:=1) B.symm
    rw [E] at L
    have P : 9*p ≤ 5*(d+2) := by nb [G,mulE 10 A,mulL 5 L]
    nb [sqMono P]
  have T := Nat.le_trans (Nat.mul_le_mul_right (q*(p*p)) (hq.ge5 e)) (widePair hp hq D)
  nb [mulL 6 T]

def Double (n : Nat) := ∃ p, Prime p ∧ 2 < p ∧ n=2*(p*p) ∧ Full2 p 2

theorem gap (h : Ns n) (lo : 12 < n) (D : Budget n d) :
    Square n ∨ Double n ∨ 27*n ≤ 25*((d+2)*(d+2)) := by
  rcases select h with sq | ⟨p,q,hp,hq,ne,rfl,F⟩ | R
  · exact .inl sq
  · rcases discr q 2 with e | e
    · subst q; exact .inr (.inl ⟨p,hp,hp.other ne,rfl,F⟩)
    · exact .inr (.inr (pairBand hp hq ne lo (hq.other e) D))
  · right; right
    exact Nat.le_of_mul_le_mul_left (c:=7) (by nb [mulL 6 (residualBand R lo D)]) (by decide)

theorem squareConclusion (h : Ns n) (lo : 12 < n) (D : Defect n d) (H : (d+2)*(d+2) ≤ n) :
    Square n ∨ Double n := by
  rcases gap h lo D.2 with sq | dbl | L
  · exact .inl sq
  · exact .inr dbl
  · have f : 1 ≤ 0 := by nb [L,mulL 25 H,h.1]
    exact False.elim (Nat.not_succ_le_zero _ f)

end Arithmetic
