module

public import Defect.SpectrumGap

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
namespace Spectrum
variable {n p q : Nat}

/-- Disjoint, proof-carrying cases. `below` is a strict inequality, not a failed search. -/
inductive Verdict (n : Nat) : Type where
  | outside (no : ¬Repeated n)
  | below (domain : Repeated n) (lt : Slim n)
  | square (p : Nat) (hp : Prime p) (shape : n=sq p) (d : defect n+2=p)
  | twelve (shape : n=12) (d : defect n=1)
  | maximum (p : Nat) (hp : Prime p) (odd : 2<p) (shape : n=2*sq p)
      (primitive : Generates 2 (sq p)) (d : defect n+2=p)

theorem no_double_other (hp : Prime p) (hq : Prime q) (odd : 2<q) (d : sq p∣2*sq q) : p=q := by
  have v := dtrans (Nat.dvd_mul_right p p) d
  cases hp.split v with
  | inr z => exact only_prime hq z hp
  | inl z =>
    have e := hp.eq primeTwo z
    subst p
    obtain ⟨u,h⟩ := d
    change 2*sq q=2*2*u at h
    rw [ma] at h
    have b := only_prime hq (show 2∣sq q from ⟨u,mCancel Nat.two_pos h⟩) primeTwo
    exact False.elim (Nat.ne_of_lt odd b)

theorem below_else (hn : Repeated n) (hp : Prime p) (d : sq p∣n)
    (ns : n≠sq p) (nt : n≠12) (reject : 2<p → n=2*sq p → ¬Generates 2 (sq p)) : Slim n := by
  cases gap hn with
  | inl g => exact g
  | inr g =>
    cases g with
    | inl s =>
      obtain ⟨q,hq,rfl⟩ := s
      have e := only_prime hq (dtrans (Nat.dvd_mul_right p p) d) hp
      exact False.elim (ns (congrArg sq e.symm))
    | inr g =>
      cases g with
      | inl s => exact False.elim (nt s)
      | inr r =>
        obtain ⟨q,hq,h,rfl,t⟩ := r
        have e := no_double_other hp hq h d
        subst p
        exact False.elim (reject h rfl t)

/-- Given any repeated prime, only a double square needs a unit-orbit computation. -/
def inspect (hn : 0<n) (hp : Prime p) (d : sq p∣n) : Verdict n :=
  let domain : Repeated n := ⟨hn,p,hp,d⟩
  if nt : n=12 then .twelve nt (nt.symm ▸ twelve)
  else if ns : n=sq p then .square p hp ns (ns.symm ▸ prime_square hp)
  else if shape : n=2*sq p then
    if odd : 2<p then
      match orbitGate primeTwo (m:=sq p) (Nat.mul_pos hp.pos hp.pos) with
      | .full g => .maximum p hp odd shape g (shape.symm ▸ (double_iff hp odd).mpr g)
      | .gap u hu _ bad => .below domain (below_else domain hp d ns nt (fun _ _ gen => bad (gen u hu)))
    else .below domain (below_else domain hp d ns nt (fun h => False.elim (odd h)))
  else .below domain (below_else domain hp d ns nt (fun _ h => False.elim (shape h)))

def repeatedTest (n p : Nat) : Decidable (Prime p ∧ sq p∣n) :=
  if lo : sq p≤n then
    match divTest (sq p) n with
    | .isFalse no => .isFalse (fun x => no x.2)
    | .isTrue d => match primeTest p with
      | .isTrue yes => .isTrue ⟨yes,d⟩
      | .isFalse no => .isFalse (fun x => no x.1)
  else if hn : 0<n then .isFalse (fun x => lo (dLe hn x.2))
  else match primeTest p with
    | .isTrue yes => .isTrue ⟨yes, by rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hn)];exact dzero _⟩
    | .isFalse no => .isFalse (fun x => no x.1)

def decideBand (n : Nat) : Verdict n :=
  if hn : 0<n then
    match scan (repeatedTest n) (n+1) with
    | .found p _ h => inspect hn h.1 h.2
    | .clear no => .outside (by
        intro h
        obtain ⟨_,p,hp,d⟩ := h
        have l := dLe hn (dtrans (Nat.dvd_mul_right p p) d)
        exact no p (Nat.lt_succ_of_le l) ⟨hp,d⟩)
  else .outside (fun h => hn h.1)

/-- Numeric tags only for comparing the proof-producing classifier with other programs. -/
def tag {n : Nat} (v : Verdict n) : Nat :=
  match v with
  | .outside _ => 0
  | .below _ _ => 1
  | .square .. => 2
  | .twelve .. => 3
  | .maximum .. => 4

end Spectrum
