module

public import Defect.SecondSmall

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Arithmetic
open Grid
variable {d m n p q r t u v : Nat}

theorem largeSeed (hr : Prime r) (hp : Prime p) (hq : Prime q) (L : 2<r)
    (P : r<p) (Q : p≤q) : Slope (r*p*q) (8*(r*r)) 9 := by
  have s := hp.ge5 (by nb [L,P])
  have pos := Nat.mul_pos hr.pos hp.pos
  rcases Nat.eq_or_lt_of_le L with R | R
  · rw [←R]
    have S : Slope 3 8 9 := ⟨2,phiPrime three rfl,by decide⟩
    have F : Slope (3*p) 20 9 := S.rate (by decide) three.pos hp s (by nb [mulL 72 s])
    rcases Nat.eq_or_lt_of_le (Nat.le_trans s Q) with e | e
    · have pe : p=5 := Nat.le_antisymm (by nb [Q,e.symm]) s
      exact F.times (by decide) (Nat.mul_pos three.pos hp.pos) hq (by rw [pe,←e]; exact dvdR _ _)
        (Nat.le_trans (show 8*(3*3)*9 ≤ 9*20*5 by decide) (Nat.mul_le_mul_left _ (Nat.le_trans s Q)))
    · exact F.four (by decide) (Nat.mul_pos three.pos hp.pos) hq (hq.ge7 e) (by decide)
  have S := atLeast5 hr (hr.ge5 R)
  have F : Slope (r*p) (r*(r+1)) 4 := S.rate (by decide) hr.pos hp s (by nb [mulL (4*r) P])
  have G : Slope (r*p*q) (r*(r+1)*(r+1)) 8 := F.rate (by decide) pos hq (Nat.le_trans s Q)
    (by nb [mulL (8*r*(r+1)) (Nat.lt_of_lt_of_le P Q)])
  apply G.tune (by decide)
  obtain ⟨x,X⟩ := diff (hr.ge5 R)
  have X1 : 64*r ≤ 9*((r+1)*(r+1)) := by rw [X]; nb []
  nb [mulL r X1]

theorem tightRepeated (hr : Prime r) (hu : 1<u) (least : Least r u)
    (ne : ¬Exceptional (r*(r*u))) (D : Budget (r*(r*u)) d) : Tight (r*(r*u)) d := by
  rcases dvdEM r u with h | h
  · obtain ⟨t,rfl⟩ := h
    exact tightTriple hr (facpos (Nat.lt_trans (by decide) hu)) (least.onDvd (dvdR _ _)) D
  rcases primeOrProduct hu least with prime | ⟨p,q,t,hp,hq,ht,E,P,Q,T⟩
  · rw [show r*(r*u)=u*(r*r) by nb []] at D ne ⊢
    exact tightRibbon hr prime (by intro e; rw [e] at h; exact h (dvdRefl _)) ne D
  subst u
  have G := (Nat.eq_or_lt_of_le P).resolve_left (by intro e; rw [e] at h; exact h (dvdL _ _))
  rcases discr r 2 with R | R
  · subst r
    rcases Nat.eq_or_lt_of_le G with e | e
    · subst p
      exact tight12 (Nat.lt_of_lt_of_le hq.big (lefac _ ht)) (Least.from3 (fun l => h (dvdTrans l (dvdR _ _)))) D
    · exact smallestFive hp hq (hp.ge5 e) Q ht T D
  have L := hr.other R
  have F := largeSeed hr hp hq L G Q
  have mp := Nat.mul_pos (Nat.mul_pos hr.pos hp.pos) hq.pos
  have F' := F.extend (by decide) mp ht (T.clear (Nat.le_trans (hp.ge5 (by nb [L,G])) Q) _)
  have H := Nat.lt_of_lt_of_le hr.big (Nat.le_trans (lefac _ hp.pos)
    (Nat.le_trans (lefac _ hq.pos) (lefac _ ht)))
  rw [←assoc p q t,←assoc r (p*q) t,←assoc r p q] at D ⊢
  exact tightRepeat hr H (dvdMul (dvdMul (dvdL _ _) _) _) F' D

end Arithmetic
