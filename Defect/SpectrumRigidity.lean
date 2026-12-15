module

public import Defect.SpectrumEnvelope

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

variable {m n x y p q k : Nat}

theorem Pack.pull {P Q : Nat → Prop} (s : Pack P k) (f : Nat → Nat)
    (covers : ∀ i, P i → ∃ j, Q j ∧ f j=i) : Pack Q k := by
  induction s generalizing Q with
  | nil => exact .nil
  | @add P k i hi _ ih =>
    obtain ⟨j,hj,e⟩ := covers i hi
    refine .add hj (ih ?_)
    intro i' a
    obtain ⟨j',h,g⟩ := covers i' a.1
    exact ⟨j',⟨h,fun u => a.2 (g.symm.trans ((congrArg f u).trans e))⟩,g⟩

theorem mLt {a b c : Nat} (h : a*b<a*c) : b<c :=
  Nat.lt_of_not_ge (fun z => Nat.not_le_of_lt h (Nat.mul_le_mul_left a z))

theorem odd_of_prime (hp : Prime p) (h : 2<p) : ¬2∣p := fun d => Nat.ne_of_lt h (primeTwo.eq hp d)

theorem nonunit_factor (hn : 0<n) (h : ¬UnitAt n x) : ∃ q, Prime q ∧ q∣n ∧ q∣x := by
  let t : ∀ q, Decidable (Prime q ∧ q∣n ∧ q∣x) := fun q =>
    letI := primeTest q
    letI := divTest q n
    letI := divTest q x
    inferInstance
  cases scan t (n+1) with
  | found i _ hi => exact ⟨i,hi⟩
  | clear no => exact False.elim (h (fun q hq d v => no q (Nat.lt_succ_of_le (dLe hn d)) ⟨hq,d,v⟩))

theorem supported_prime (hp : Prime p) (d : p∣n) : Supported n p :=
  ⟨hp.pos,fun _ _ e => dtrans e d⟩

theorem hit_zero (hn : 0<n) : Hit n 0 := by
  refine ⟨n,⟨hn,fun _ _ d => d⟩,0,1,?_⟩
  rw [Nat.zero_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero]

theorem miss_ne {r : Nat} (h : Missing n r) (s : Supported n x) : r≠x := by
  intro e
  subst r
  exact h.2.2 ⟨x,s,Cong.refl _ _⟩

theorem only_prime (hp : Prime p) (d : q∣sq p) (hq : Prime q) : q=p := by
  have g := hq.split (a:=p) (b:=p) d
  exact hq.eq hp (g.elim id id)

theorem U_square (hp : Prime p) (h : ¬p∣x) : UnitAt (sq p) x :=
  unit_product (unit_prime hp h) (unit_prime hp h)

theorem prime_square (hp : Prime p) : defect (sq p)+2=p := by
  have pos := Nat.mul_pos hp.pos hp.pos
  apply Nat.le_antisymm
  · have a : Pack (fun u => u<p ∧ u≠1 ∧ u≠0) (defect (sq p)) := by
      refine (enough _).pull (fun u => p*u) ?_
      intro r h
      obtain ⟨q,hq,d,g⟩ := nonunit_factor pos h.2.1
      have e := only_prime hp d hq
      subst q
      obtain ⟨u,rfl⟩ := g
      refine ⟨u,⟨mLt h.1,?_,?_⟩,rfl⟩
      · intro v
        exact miss_ne h (supported_prime hp (Nat.dvd_mul_right p p)) (v.symm ▸ Nat.mul_one p)
      · intro v
        subst u
        exact h.2.2 (hit_zero pos)
    have b : Pack (fun u => u<p ∧ u≠0) (defect (sq p)+1) :=
      .add (x:=1) ⟨hp.1,Nat.ne_of_lt Nat.zero_lt_one |>.symm⟩ (a.mono fun _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩)
    have c : Pack (fun u => u<p) (defect (sq p)+2) := .add hp.pos b
    exact c.bounded (fun _ h => h)
  · cases p with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
    | succ k => exact width_bound hp (drefl _) (prime_width hp).1

/-- Primitive root in its surjectivity form, no appeal to a group order oracle. -/
def Generates (b m : Nat) : Prop := ∀ u, U m u → ∃ k, Cong m (b^k) u

theorem power_only (hp : Prime p) (x : Nat) (pos : 0<x)
    (h : ∀ r, Prime r → r∣x → r=p) : ∃ k, x=p^k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.lt_or_eq_of_le pos with
    | inr e => exact ⟨0,e.symm⟩
    | inl gt =>
      obtain ⟨r,hr,v⟩ := primeFactor _ gt
      have eq := h r hr v
      subst r
      obtain ⟨z,rfl⟩ := v
      have zp : 0<z := by
        cases Nat.eq_zero_or_pos z with
        | inr g => exact g
        | inl g => rw [g] at pos; exact False.elim (Nat.lt_irrefl _ pos)
      have lt := Nat.mul_lt_mul_of_pos_right hp.1 zp
      rw [Nat.one_mul] at lt
      obtain ⟨k,e⟩ := ih z lt zp (fun a ha d => h a ha (dLeft d p))
      exact ⟨k+1,by rw [e,Nat.pow_succ,Nat.mul_comm]⟩

theorem power_of_hit (hq : Prime q) (u : Nat) (hu : UnitAt m u) (h : Hit (q*m) (q*u)) :
    ∃ k, Cong m (q^k) u := by
  obtain ⟨x,hx,g⟩ := h
  obtain ⟨v,rfl⟩ := g.sym.dv hq.pos (Nat.dvd_mul_right q m) (Nat.dvd_mul_right q u)
  have c := Cong.cancel hq.pos g
  have sv := hx.factor
  have only : ∀ r, Prime r → r∣v → r=q := by
    intro r hr d
    cases hr.split (sv.2 r hr d) with
    | inl dq => exact hr.eq hq dq
    | inr dm => exact False.elim (hu r hr dm (c.dv hr.pos dm d))
  obtain ⟨k,rfl⟩ := power_only hq v sv.1 only
  exact ⟨k,c⟩

theorem supported_power (hq : Prime q) (d : q∣n) (k : Nat) : Supported n (q^k) := by
  induction k with
  | zero => exact Supported.one _
  | succ k ih => rw [Nat.pow_succ]; exact ih.step hq d

theorem even_power {u : Nat} (g : ∃ k, Cong (sq p) (2^k) u) : Hit (2*sq p) (2*u) := by
  obtain ⟨k,e⟩ := g
  have s := (supported_power primeTwo (Nat.dvd_mul_right 2 (sq p)) k).step primeTwo (Nat.dvd_mul_right 2 _)
  rw [Nat.mul_comm _ 2] at s
  exact ⟨_,s,e.scale 2⟩

theorem p_in_double (p : Nat) : p∣2*sq p := dLeft (Nat.dvd_mul_right p p) 2

theorem all_even (hp : Prime p) (gen : Generates 2 (sq p)) (u : Nat) (hu : u<sq p) :
    Hit (2*sq p) (2*u) := by
  cases divTest p u with
  | isFalse no => exact even_power (gen u ⟨hu,U_square hp no⟩)
  | isTrue d =>
    obtain ⟨v,rfl⟩ := d
    have small := mLt (a:=p) (c:=p) hu
    cases Nat.eq_zero_or_pos v with
    | inl e =>
      subst v
      exact hit_zero (Nat.mul_pos Nat.two_pos (Nat.mul_pos hp.pos hp.pos))
    | inr pos =>
      have nd : ¬p∣v := fun z => Nat.not_le_of_lt small (dLe pos z)
      have lo := Nat.lt_of_lt_of_le small (le_square hp.pos)
      obtain ⟨i,hi⟩ := gen v ⟨lo,U_square hp nd⟩
      obtain ⟨x,s,e⟩ := even_power ⟨i,hi⟩
      have z := e.mul p
      rw [ma 2,Nat.mul_comm v p] at z
      exact ⟨x*p,s.step hp (p_in_double p),z⟩

theorem double_lower (hp : Prime p) (odd : 2<p) : p≤defect (2*sq p)+2 := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
  | succ k =>
    have l := width_bound hp (Nat.dvd_mul_right _ 2) (double_width hp odd)
    rw [←ma,Nat.mul_comm _ 2] at l
    exact l

theorem double_upper (hp : Prime p) (odd : 2<p) (gen : Generates 2 (sq p)) :
    defect (2*sq p)+2≤p := by
  let n := 2*sq p
  have np : 0<n := Nat.mul_pos Nat.two_pos (Nat.mul_pos hp.pos hp.pos)
  have pn := p_in_double p
  have sp := supported_prime hp pn
  have miss : Pack (fun u => u<2*p ∧ ¬2∣u ∧ u≠1 ∧ u≠p) (defect n) := by
    refine (enough n).pull (fun u => p*u) ?_
    intro r h
    have no : ¬2∣r := by
      intro d
      obtain ⟨u,rfl⟩ := d
      exact h.2.2 (all_even hp gen u (mLt h.1))
    obtain ⟨q,hq,d,z⟩ := nonunit_factor np h.2.1
    have d' := hq.split (a:=2) (b:=sq p) d
    have eq := only_prime hp (d'.resolve_left fun e => no (hq.eq primeTwo e ▸ z)) hq
    subst q
    obtain ⟨u,rfl⟩ := z
    refine ⟨u,⟨?_,fun e => no (dLeft e p),?_,?_⟩,rfl⟩
    · have g := h.1
      unfold n sq at g
      rw [mlc 2 p p] at g
      exact mLt g
    · intro e
      exact miss_ne h sp (by rw [e,Nat.mul_one])
    · intro e
      exact miss_ne h (sp.step hp pn) (by rw [e])
  have gt : p<2*p := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hp.pos
  have oddPack : Pack (fun u => u<2*p ∧ ¬2∣u) (defect n+2) := by
    refine .add (x:=p) ⟨gt,odd_of_prime hp odd⟩ ?_
    refine .add (x:=1) ⟨⟨Nat.lt_trans hp.1 gt,primeTwo.not_one⟩,Nat.ne_of_lt hp.1⟩ ?_
    exact miss.mono (fun _ h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.2⟩,h.2.2.1⟩)
  have evenPack : Pack (fun u => u<2*p ∧ 2∣u) p :=
    (Pack.range p).inject (fun i => 2*i) (fun i h => ⟨Nat.mul_lt_mul_of_pos_left h Nat.two_pos,
      Nat.dvd_mul_right 2 i⟩) (fun _ _ _ _ => mCancel Nat.two_pos)
  have all : Pack (fun u => u<2*p) (p+(defect n+2)) :=
    evenPack.plus oddPack (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => b.2 a.2)
  have a := all.bounded (n:=2*p) (fun _ h => h)
  rw [Nat.two_mul] at a
  exact aLe a

/-- Failure of surjectivity adds a new hole disjoint from the entire p-fibre. -/
theorem double_force (hp : Prime p) (odd : 2<p) (tight : defect (2*sq p)+2=p) : Generates 2 (sq p) := by
  intro u hu
  have np : 1<2*sq p := Nat.lt_of_lt_of_le hp.1
    (dLe (Nat.mul_pos Nat.two_pos (Nat.mul_pos hp.pos hp.pos)) (p_in_double p))
  cases hitTable np (2*u) with
  | isTrue h => exact power_of_hit primeTwo _ hu.2 h
  | isFalse no =>
    have nd : ¬p∣2*u := by
      intro d
      have z := (hp.split d).resolve_left (fun e => Nat.not_le_of_lt odd (dLe Nat.two_pos e))
      exact hu.2 p hp (Nat.dvd_mul_right p p) z
    have hole : Missing (2*sq p) (2*u) :=
      ⟨Nat.mul_lt_mul_of_pos_left hu.1 Nat.two_pos,
       fun v => v 2 primeTwo (Nat.dvd_mul_right 2 _) (Nat.dvd_mul_right 2 u),no⟩
    cases p with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
    | succ k =>
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl _ hp.1)
      | succ k =>
        have w := double_width hp odd
        have s := fibre_pack hp (Nat.dvd_mul_right _ 2) w.pack
        rw [←ma,Nat.mul_comm _ 2] at s
        have a := lower (n:=2*sq (k+1+1)) (k:=k+1)
          (.add hole (s.mono (fun x h => ⟨h.1,fun e => nd (e ▸ h.2)⟩)))
        have g := Nat.add_le_add_right a 2
        rw [tight] at g
        exact False.elim (Nat.not_succ_le_self _ g)

theorem double_iff (hp : Prime p) (odd : 2<p) : defect (2*sq p)+2=p ↔ Generates 2 (sq p) :=
  ⟨double_force hp odd,fun h => Nat.le_antisymm (double_upper hp odd h) (double_lower hp odd)⟩

theorem equality_iff (h : Repeated n) :
    n=2*sq (defect n+2) ↔ ∃ p, Prime p ∧ 2<p ∧ n=2*sq p ∧ Generates 2 (sq p) := by
  constructor
  · intro e
    cases classify h with
    | inl lt => exact False.elim (Nat.ne_of_lt lt e)
    | inr ex =>
      obtain ⟨p,hp,odd,rfl,g⟩ := ex
      exact ⟨_,hp,odd,rfl,double_force hp odd g⟩
  · intro ex
    obtain ⟨p,hp,odd,rfl,g⟩ := ex
    rw [(double_iff hp odd).mpr g]

end Spectrum
