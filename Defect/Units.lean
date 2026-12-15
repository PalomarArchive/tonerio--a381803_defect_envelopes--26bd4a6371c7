module

public import Defect.Count

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Arithmetic
open Grid
variable {a b c d k m n p q r x y : Nat}

/-- Unit representatives, including the convention U(1) = {0}. -/
def U (m x : Nat) := x < m ∧ RelPrime m x
abbrev Phi (m k : Nat) := Many (U m) k

theorem uEM (hm : 0 < m) (x : Nat) : U m x ∨ ¬U m x := by
  rcases Nat.lt_or_ge x m with h | h
  · rcases rpEM hm x with k | k
    · exact .inl ⟨h,k⟩
    · exact .inr fun hx => k hx.2
  · exact .inr fun hx => Nat.not_lt_of_ge h hx.1

theorem phiOne : Phi 1 1 := .single (x:=0) ⟨by decide,(rpOne _).sym⟩

theorem phiPrime (hp : Prime p) (h : p = a+1) : Phi p a := by
  apply (Many.less a).map (fun i j => j = i+1)
  · intro i hi; have lt : i+1 < p := by nb [hi,h.symm]
    exact ⟨i+1,⟨lt,rpOfPrime hp (dvdNotSmall (Nat.succ_pos _) lt)⟩,rfl⟩
  · intro i j z _ _ ix jx; exact Nat.succ.inj (ix.symm.trans jx)

theorem phiLift (H : Phi m k) (hm : 0 < m) (hp : Prime p)
    (count : ∀ x, U m x → Many (fun i => i < p ∧ ¬p ∣ x+m*i) a) : Phi (p*m) (a*k) := by
  let F := fun x y => U (p*m) y ∧ Cong m y x
  have give (x : Nat) (hx : U m x) : Many (F x) a := by
    apply (count x hx).map (fun i y => y = x+m*i)
    · intro i hi
      have l : x+m*i < p*m := by nb [hx.1,mulL m hi.1]
      have k := (Cong.shift m x i).sym.rp hx.2
      exact ⟨x+m*i,⟨⟨l,(rpMul (rpOfPrime hp hi.2).sym k.sym).sym⟩,.shift _ _ _⟩,rfl⟩
    · intro i j z _ _ e f; exact mcancel hm (show m*i = m*j by nb [e.symm,f])
  have L := H.bind F give (fun _ _ _ hx hy f g => (f.2.sym.tr g.2).unique hx.1 hy.1)
  exact L.mono (by rintro _ ⟨_,_,hy,_⟩; exact hy)

theorem phiRepeat (H : Phi m k) (hm : 0 < m) (hp : Prime p) (hd : p ∣ m) : Phi (p*m) (p*k) := by
  apply phiLift H hm hp; intro x hx
  apply (Many.less p).mono; intro i hi
  exact ⟨hi,fun h => hx.2 p hp hd ((Cong.shift _ _ _).dvd hd h)⟩

theorem phiStep (H : Phi m k) (hm : 0 < m) (hp : Prime p) (he : p = a+1) : Phi (p*m) (a*k) := by
  rcases dvdEM p m with hd | hd
  · have l : a ≤ p := by nb [he.symm]
    exact (phiRepeat H hm hp hd).shrink (Nat.mul_le_mul_right _ l)
  apply phiLift H hm hp; intro x _
  apply Many.reject (Q:=fun i => p ∣ x+m*i) (by rw [←he]; exact .less _)
    (fun i _ => dvdEM _ _)
  intro i j hi hj h k
  have L := (Cong.zero h).tr (Cong.zero k).sym
  rw [Nat.add_comm x _, Nat.add_comm x _] at L
  exact (L.addCancel.unitCancel hp.pos (rpOfPrime hp hd)).unique hi hj

theorem phiSquare (hp : Prime p) (h : p = a+1) : Phi (p*p) (p*a) :=
  phiRepeat (phiPrime hp h) hp.pos hp (dvdRefl p)

theorem phiCube (hp : Prime p) (h : p = a+1) : Phi (p*(p*p)) (p*(p*a)) :=
  phiRepeat (phiSquare hp h) (Nat.mul_pos hp.pos hp.pos) hp (dvdL _ _)

theorem phiPowerSize (H : Phi (p*m) (m*a)) (hp : Prime p) (h : p = a+1) : Size (U (p*m)) (m*a) := by
  refine ⟨H,?_⟩; intro k K
  have N : Many (fun x => x < p*m ∧ p ∣ x) m := by
    apply (Many.less m).map (fun i y => y = p*i)
    · intro i hi; exact ⟨p*i,⟨Nat.mul_lt_mul_of_pos_left hi hp.pos,dvdL _ _⟩,rfl⟩
    · intro i j z _ _ e f; exact mcancel hp.pos (e.symm.trans f)
  have T := K.union N (R:=fun x => x < p*m) (fun _ hx => hx.1) (fun _ hx => hx.1)
    (fun _ hx hy => hx.2 p hp (dvdL _ _) hy.2)
  have L := T.bound (fun _ hx => hx)
  nb [L,mulE m h]

theorem squareSize (hp : Prime p) (h : p = a+1) : Size (U (p*p)) (p*a) :=
  phiPowerSize (phiSquare hp h) hp h

theorem cubeSize (hp : Prime p) (h : p = a+1) : Size (U (p*(p*p))) (p*p*a) := by
  apply phiPowerSize _ hp h
  rw [assoc p p a]; exact phiCube hp h

end Arithmetic
