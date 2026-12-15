module

public import Defect.SpectrumPack

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

/-- No common prime divisor. -/
def UnitAt (m x : Nat) : Prop := ∀ q, Prime q → q∣m → ¬q∣x
def U (m x : Nat) : Prop := x<m ∧ UnitAt m x
variable {p q k m a b c u v : Nat}

theorem prime_units (hp : Prime (p+1)) : Pack (U (p+1)) p := by
  apply (Pack.range (p+1) |>.exclude 0).mono
  intro x h
  refine ⟨h.1,?_⟩
  intro r hr d e
  have eq := hr.eq hp d
  exact Nat.not_le_of_lt h.1 (eq ▸ dLe (Nat.pos_of_ne_zero h.2) e)

theorem unit_product (x : UnitAt a u) (y : UnitAt b u) : UnitAt (a*b) u := by
  intro r hr h
  exact (hr.split h).elim (x r hr) (y r hr)

theorem unit_prime (hp : Prime p) (nd : ¬p∣x) : UnitAt p x := by
  intro r hr d
  exact (hr.eq hp d).symm ▸ nd

theorem unit_shift (h : UnitAt m u) (i : Nat) : UnitAt m (u+m*i) := by
  intro r hr d g
  rw [Nat.add_comm] at g
  exact h r hr d (dDrop hr.pos (dMul d i) g)

theorem excluded_index (hu : U m u) (hq : Prime q) {i j : Nat}
    (hi : i<q) (hj : j<q) (bad : q∣u+m*i) (bad' : q∣u+m*j) : i=j := by
  have nd : ¬q∣m := fun d => unit_shift hu.2 i q hq d bad
  have ordered : ∀ {x y : Nat}, x<y → y<q → q∣u+m*x → q∣u+m*y → False := by
    intro x y hxy hy dx dy
    obtain ⟨t,ht⟩ := ltSplit hxy
    rw [ht,Nat.mul_add,←Nat.add_assoc] at dy
    have d := hq.cancel _ _ nd (dDrop hq.pos dx dy)
    have le := dLe (Nat.zero_lt_succ _) d
    rw [ht] at hy
    exact Nat.not_le_of_lt hy (Nat.le_trans le (Nat.le_add_left _ _))
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun z => ordered z hi bad' bad))
    (Nat.le_of_not_lt (fun z => ordered z hj bad bad'))

/-- Disjoint q-lifts of each reduced residue; at most one prohibited lift per row. -/
theorem grow (s : Pack (U m) k) (hq : Prime (q+1)) : Pack (U (m*(q+1))) (q*k) := by
  let row := fun x y => U (m*(q+1)) y ∧ ∃ i, y=x+m*i
  refine s.substitute row ?_ (fun _ _ _ h => h.1) ?_
  · intro x hx
    let good := fun i => ¬(q+1)∣x+m*i
    have g : Pack (fun i => i<q+1 ∧ good i) q := by
      refine (Pack.range (q+1)).drop (Q:=good) (fun i => ?_) ?_
      · letI := divTest (q+1) (x+m*i)
        exact inferInstanceAs (Decidable (¬ (q+1)∣x+m*i))
      · intro i j hi hj h g
        cases divTest (q+1) (x+m*i) with
        | isFalse t => exact False.elim (h t)
        | isTrue t =>
          cases divTest (q+1) (x+m*j) with
          | isFalse v => exact False.elim (g v)
          | isTrue v => exact excluded_index hx hq hi hj t v
    refine g.inject (fun i => x+m*i) ?_ ?_
    · intro i h
      have lt := Nat.add_lt_add_right hx.1 (m*i)
      rw [Nat.add_comm m, ←Nat.mul_succ] at lt
      exact ⟨⟨Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left m h.1),
        unit_product (unit_shift hx.2 i) (unit_prime hq h.2)⟩,i,rfl⟩
    · exact fun _ _ _ _ e => (radix_unique hx.1 hx.1 e).2
  · intro x z y hx hz h g
    obtain ⟨i,hi⟩ := h.2
    obtain ⟨j,hj⟩ := g.2
    exact (radix_unique hx.1 hz.1 (hi.symm.trans hj)).1

theorem grow_same (s : Pack (U m) k) (hp : Prime p) (d : p∣m) : Pack (U (m*p)) (p*k) := by
  let row := fun x y => U (m*p) y ∧ ∃ i, y=x+m*i
  refine s.substitute row ?_ (fun _ _ _ h => h.1) ?_
  · intro x hx
    refine (Pack.range p).inject (fun i => x+m*i) ?_ ?_
    · intro i h
      have lt := Nat.add_lt_add_right hx.1 (m*i)
      rw [Nat.add_comm m, ←Nat.mul_succ] at lt
      have a := unit_shift hx.2 i
      exact ⟨⟨Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left m h),
        unit_product a (unit_prime hp (a p hp d))⟩,i,rfl⟩
    · exact fun _ _ _ _ e => (radix_unique hx.1 hx.1 e).2
  · intro x z y hx hz h g
    obtain ⟨i,hi⟩ := h.2
    obtain ⟨j,hj⟩ := g.2
    exact (radix_unique hx.1 hz.1 (hi.symm.trans hj)).1

/-- Congruence expressed without quotient types or a normalization assumption. -/
def Cong (m a b : Nat) : Prop := ∃ i j, a+m*i=b+m*j

theorem Cong.refl (m a : Nat) : Cong m a a := ⟨0,0,rfl⟩
theorem Cong.sym (h : Cong m a b) : Cong m b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩
theorem Cong.trans (h : Cong m a b) (g : Cong m b c) : Cong m a c := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨l,t,v⟩ := g
  exact ⟨i+l,t+j,by rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,e,←v]; poly⟩
theorem Cong.mul (h : Cong m a b) (x : Nat) : Cong m (a*x) (b*x) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i*x,j*x,by rw [←ma,←ma,←am,←am,e]⟩
theorem Cong.project (h : Cong m a b) (d : q∣m) : Cong q a b := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨y,rfl⟩ := d
  exact ⟨y*i,y*j,by rw [←ma,←ma,e]⟩
theorem Cong.dv (h : Cong m a b) (pos : 0<q) (d : q∣m) (v : q∣a) : q∣b := by
  obtain ⟨i,j,e⟩ := h
  have z := dAdd v (dMul d i)
  rw [e,Nat.add_comm] at z
  exact dDrop pos (dMul d j) z
theorem Cong.cancel (hp : 0<p) (h : Cong (p*m) (p*a) (p*b)) : Cong m a b := by
  obtain ⟨i,j,e⟩ := h
  rw [ma,ma,←Nat.mul_add,←Nat.mul_add] at e
  exact ⟨i,j,mCancel hp e⟩
theorem Cong.scale (h : Cong m a b) (p : Nat) : Cong (p*m) (p*a) (p*b) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [ma,ma,←Nat.mul_add,←Nat.mul_add,e]⟩
theorem Cong.eq (h : Cong m a b) (ha : a<m) (hb : b<m) : a=b := by
  obtain ⟨i,j,e⟩ := h
  exact (radix_unique ha hb e).1

theorem red (hm : 0<m) (x : Nat) : Cong m x (reduce hm x).val := by
  obtain ⟨i,e⟩ := (reduce hm x).multiple
  exact ⟨0,i,e⟩

/-- Positive integers with no prime factors outside the modulus. -/
def Supported (n x : Nat) : Prop := 0<x ∧ ∀ q, Prime q → q∣x → q∣n
def Hit (n r : Nat) : Prop := ∃ x, Supported n x ∧ Cong n x r
def Lost (n r : Nat) : Prop := ¬UnitAt n r ∧ ¬Hit n r
def Missing (n r : Nat) : Prop := r<n ∧ Lost n r

theorem Supported.one (n : Nat) : Supported n 1 := ⟨Nat.zero_lt_one,fun _ hp d => False.elim (hp.not_one d)⟩
theorem Supported.factor {x y n : Nat} (h : Supported n (x*y)) : Supported n y := by
  refine ⟨?_,fun q hq d => h.2 q hq (dLeft d x)⟩
  cases Nat.eq_zero_or_pos y with
  | inr pos => exact pos
  | inl e =>
    have v := h.1
    rw [e] at v
    exact False.elim (Nat.lt_irrefl _ v)

theorem Supported.step {n x : Nat} (s : Supported n x) (hp : Prime p) (d : p∣n) : Supported n (x*p) := by
  refine ⟨Nat.mul_pos s.1 hp.pos,?_⟩
  intro r hr h
  exact (hr.split h).elim (s.2 r hr) (fun v => dtrans v d)

/-- The repeated-prime fibre has just one supported residue. -/
theorem fixed_fibre (hp : Prime p) (d : p∣m) (hu : U m u) (h : Hit (p*m) (p*u)) : u=1 := by
  obtain ⟨x,s,hx⟩ := h
  obtain ⟨y,rfl⟩ := hx.sym.dv hp.pos (Nat.dvd_mul_right p m) (Nat.dvd_mul_right p u)
  have hy := Cong.cancel hp.pos hx
  have sy := s.factor
  have mt := Nat.lt_of_lt_of_le hp.1 (dLe (Nat.lt_of_le_of_lt (Nat.zero_le _) hu.1) d)
  cases Nat.lt_or_eq_of_le sy.1 with
  | inr e => exact (hy.sym.eq hu.1 (e ▸ mt)).trans e.symm
  | inl v =>
    obtain ⟨r,hr,rd⟩ := primeFactor y v
    have rm := (hr.split (sy.2 r hr rd)).elim (fun e => dtrans e d) (fun e => e)
    exact False.elim (hu.2 r hr rm (hy.dv hr.pos rm rd))

theorem fibre_pack (hp : Prime p) (d : p∣m) (s : Pack (U m) (k+1)) :
    Pack (fun r => Missing (p*m) r ∧ p∣r) k := by
  refine (s.exclude 1).inject (fun u => p*u) ?_ (fun _ _ _ _ => mCancel hp.pos)
  intro x h
  have v := Nat.dvd_mul_right p x
  exact ⟨⟨Nat.mul_lt_mul_of_pos_left h.1.1 hp.pos,
    (fun a => a p hp (Nat.dvd_mul_right p m) v),fun g => h.2 (fixed_fibre hp d h.1 g)⟩,v⟩

end Spectrum
