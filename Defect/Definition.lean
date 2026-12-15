module

public import Defect.Endpoints

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 1500000
/- A direct interface using only products, natural equalities and divisibility.
   No reference to the relative-primality or support predicates in its statement. -/
namespace Arithmetic
variable {a b d g n x : Nat}

inductive Word (n : Nat) : Nat → Prop where
  | empty : Word n 1
  | prepend {p b : Nat} : Prime p → p ∣ n → Word n b → Word n (p*b)

/-- A generator word has ordinary nonnegative remainder x (with x<n below). -/
def WordRow (n x : Nat) := ∃ a t : Nat, Word n a ∧ a=x+n*t

/-- `g` is a common divisor divisible by every common divisor; g>1.
    The last condition excludes all generator words, including the empty one. -/
def DirectHole (n x : Nat) := x<n ∧
  (∃ g : Nat, 1<g ∧ g ∣ n ∧ g ∣ x ∧ ∀ d, d ∣ n → d ∣ x → d ∣ g) ∧ ¬WordRow n x

theorem wordIff : Word n a ↔ Supported n a := by
  constructor
  · intro h; induction h with
    | empty => exact supportedOne _
    | prepend hp hd _ ih => exact (supportedDvd hp.pos hd).mul ih
  · exact supportedInd (Word n) .empty (fun _ hp hd _ ih => .prepend hp hd ih)

theorem rowIff (hx : x<n) : WordRow n x ↔ Reach n x := by
  constructor
  · rintro ⟨a,t,h,e⟩; exact ⟨a,wordIff.mp h,0,t,e⟩
  · rintro ⟨a,h,C⟩
    have l := Nat.le_of_not_lt (fun u => C.noGap u hx)
    obtain ⟨b,rfl⟩ := diff l
    obtain ⟨t,T⟩ := C.gap
    exact ⟨x+b,t,wordIff.mpr h,by rw [T]⟩

theorem commonDivides (H : Combination n x g) (u : d ∣ n) (v : d ∣ x) : d ∣ g := by
  obtain ⟨s,t,i,j,E⟩ := H
  have h : d ∣ g+n*s+x*t := by rw [E]; exact dvdAdd (dvdMul u i) (dvdMul v j)
  exact dvdSub (dvdSub h (dvdMul v t)) (dvdMul u s)

theorem nonunitIff (hn : 0<n) : (∃ g, 1<g ∧ GcdAt n x g) ↔ ¬RelPrime n x := by
  constructor
  · rintro ⟨g,h,G⟩ co
    obtain ⟨p,hp,hd,_⟩ := leastPrime h
    exact co p hp (dvdTrans hd G.1) (dvdTrans hd G.2.1)
  · intro h
    obtain ⟨g,hg,u,v,H⟩ := gcdCert n x (Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _))
    rcases Nat.eq_or_lt_of_le hg with E | L
    · rw [←E] at H
      exact False.elim (h (fun _ hp l k => dvdNotSmall (by decide) hp.big (commonDivides H l k)))
    · exact ⟨g,L,u,v,fun _ => commonDivides H⟩

theorem directIff (hn : 0<n) : DirectHole n x ↔ Missing n x := by
  constructor
  · rintro ⟨l,g,h⟩; exact ⟨l,(nonunitIff hn).mp g,fun t => h ((rowIff l).mpr t)⟩
  · rintro ⟨l,g,h⟩; exact ⟨l,(nonunitIff hn).mpr g,fun t => h ((rowIff l).mp t)⟩

theorem a381803_definition (hn : 0<n) : Size (DirectHole n) (defect n) :=
  sizeEquiv (defectCorrect hn) (fun _ => (directIff hn).mpr) (fun _ => (directIff hn).mp)

theorem a381803_literal (S : Ns n) (D : Size (DirectHole n) d) :
    (12<n → ((d+2)*(d+2) ≤ n ↔ Square n ∨ Double n)) ∧
    (Residual n → n*n ≤ 4*((d+3)*(d+3)*(d+3)) ∧ (n*n=4*((d+3)*(d+3)*(d+3)) ↔ Tower n)) := by
  rw [sizeId D (a381803_definition S.1)]
  exact ⟨a381803_square S,fun R => ⟨(a381803_cubic R).1,(a381803_cubic R).2.1⟩⟩

end Arithmetic
