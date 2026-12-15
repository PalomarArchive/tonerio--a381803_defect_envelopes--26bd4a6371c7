module

public import Defect.SpectrumOrbit

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
set_option linter.unusedSimpArgs false
namespace Spectrum

variable {m n a b x y q p i j t : Nat}

theorem pow_hit (hq : Prime q) (g : ∃ k, Cong m (q^k) x) : Hit (q*m) (q*x) := by
  obtain ⟨k,e⟩ := g
  have s := (supported_power hq (Nat.dvd_mul_right q m) k).step hq (Nat.dvd_mul_right q _)
  rw [Nat.mul_comm _ q] at s
  exact ⟨_,s,e.scale q⟩

/-- On one fibre, return either surjectivity or a unit with a certified missing multiple. -/
inductive OrbitGate (q m : Nat) : Type where
  | full (g : Generates q m)
  | gap (u : Nat) (inside : U m u) (missing : Missing (q*m) (q*u))
      (outside : ¬∃ i, Cong m (q^i) u)

def orbitGate (hq : Prime q) (hm : 0<m) : OrbitGate q m :=
  let ng := Nat.lt_of_lt_of_le hq.1 (dLe (Nat.mul_pos hq.pos hm) (Nat.dvd_mul_right q m))
  let table := hitTable ng
  let test : ∀ v, Decidable (UnitAt m v ∧ ¬Hit (q*m) (q*v)) := fun v =>
    letI := unitsTest hm v
    letI := table (q*v)
    inferInstance
  match scan test m with
  | .found v lt h => .gap v ⟨lt,h.1⟩
    ⟨Nat.mul_lt_mul_of_pos_left lt hq.pos,
     fun z => z q hq (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _),h.2⟩ (fun g => h.2 (pow_hit hq g))
  | .clear no => .full (by
      intro u hu
      cases table (q*u) with
      | isTrue yes => exact power_of_hit hq _ hu.2 yes
      | isFalse bad => exact False.elim (no u hu.1 ⟨hu.2,bad⟩))

theorem Cong.shift (h : Cong m x y) (c : Nat) : Cong m (x+c) (y+c) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [Nat.add_right_comm x, Nat.add_right_comm y,e]⟩

theorem Cong.unshift (h : Cong m (x+a) (y+a)) : Cong m x y := by
  obtain ⟨i,j,e⟩ := h
  rw [Nat.add_comm x a,Nat.add_comm y a,Nat.add_assoc,Nat.add_assoc] at e
  exact ⟨i,j,aCancel e⟩

theorem div_cong (d : m∣x) : Cong m x 0 := by
  obtain ⟨i,rfl⟩ := d
  exact ⟨0,i,(Nat.zero_add _).symm⟩

theorem offset (d : m∣y) : Cong m (x+y) x := by
  rw [Nat.add_comm x]
  have h := (div_cong d).shift x
  rw [Nat.zero_add] at h
  exact h

def Inv (m x : Nat) := Cong m (x*x) 1 ∧ ¬Cong m x 1

theorem Inv.unit (s : Inv m x) : UnitAt m x := by
  intro r hr d g
  exact hr.not_one (s.1.dv hr.pos d (dMul g x))

theorem Inv.move (h : Inv m x) (c : Cong m y x) : Inv m y :=
  ⟨(c.product c).trans h.1,fun g => h.2 (c.sym.trans g)⟩

theorem sub_inv (hx : Inv m x) (hxy : Inv m (x*y)) (ne : ¬Cong m x (x*y)) : Inv m y := by
  have v := hx.1.mul (y*y)
  rw [Nat.one_mul] at v
  have e : x*y*(x*y) = x*x*(y*y) := by rw [ma,mlc y x,ma x x]
  refine ⟨v.sym.trans (e ▸ hxy.1),?_⟩
  intro g
  have a := (Cong.refl m x).product g
  rw [Nat.mul_one] at a
  exact ne a.sym

/-- Euclidean descent on the two exponents. No finite group classification. -/
theorem no_two_involutions (i j : Nat) (hi : Inv m (q^i)) (hj : Inv m (q^j)) : Cong m (q^i) (q^j) := by
  suffices aux : ∀ l i j, i+j=l → Inv m (q^i) → Inv m (q^j) → Cong m (q^i) (q^j) from
    aux _ i j rfl hi hj
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    have ordered : ∀ a b, a+b=l → a<b → Inv m (q^a) → Inv m (q^b) → Cong m (q^a) (q^b) := by
      intro a b ab lt h g
      have ap : 0<a := by
        apply Nat.pos_of_ne_zero
        intro e
        subst a
        exact h.2 (Cong.refl _ _)
      obtain ⟨c,rfl⟩ := ltSplit lt
      rw [pow_add] at g ⊢
      have alt : Cong m (q^a) (q^a*q^(c+1)) ∨ Inv m (q^(c+1)) := by
        -- Deciding congruence here needs a positive modulus; for m=0 the statement is equality.
        have dec : Cong m (q^a) (q^a*q^(c+1)) ∨ ¬Cong m (q^a) (q^a*q^(c+1)) := by
          cases Nat.eq_zero_or_pos m with
          | inl e =>
            subst m
            cases Nat.decEq (q^a) (q^a*q^(c+1)) with
            | isTrue z => exact .inl (by rw [←z]; exact .refl _ _)
            | isFalse z =>
              right
              intro w
              obtain ⟨u,v,e⟩ := w
              rw [Nat.zero_mul,Nat.zero_mul] at e
              exact z e
          | inr mp =>
            let u := red mp (q^a)
            let v := red mp (q^a*q^(c+1))
            cases Nat.decEq (reduce mp (q^a)).val (reduce mp (q^a*q^(c+1))).val with
            | isTrue z => exact .inl (u.trans (z.symm ▸ v.sym))
            | isFalse z => exact .inr (fun w => z ((u.sym.trans (w.trans v)).eq (reduce mp _).below (reduce mp _).below))
        exact dec.elim Or.inl (fun no => .inr (sub_inv h g no))
      cases alt with
      | inl e => exact e
      | inr v =>
        have lt' : a+(c+1)<l := by rw [←ab]; exact Nat.lt_add_of_pos_left ap
        have z := ih _ lt' a (c+1) rfl h v
        exact False.elim (g.2 (((Cong.refl m (q^a)).product z.sym).trans h.1))
    intro a b e h g
    cases Nat.lt_trichotomy a b with
    | inl v => exact ordered _ _ e v h g
    | inr r =>
      cases r with
      | inl eq => rw [eq]; exact .refl _ _
      | inr v => exact (ordered _ _ ((Nat.add_comm _ _).trans e) v g h).sym

theorem sig_inv (h : m∣x+1) (mt : 2<m) : Inv m x := by
  constructor
  · have a := div_cong (dMul h x)
    rw [Nat.succ_mul] at a
    have b := div_cong h
    rw [Nat.add_comm x] at b
    exact (a.trans b.sym).unshift
  · intro e
    exact Nat.not_le_of_lt mt (dLe Nat.two_pos ((e.shift 1).dv (Nat.lt_trans Nat.two_pos mt) (drefl m) h))

theorem generate_all (gen : Generates q m) (mp : 0<m) (u : UnitAt m x) : ∃ k, Cong m (q^k) x := by
  have e := red mp x
  obtain ⟨k,z⟩ := gen _ ⟨(reduce mp _).below,u.move e⟩
  exact ⟨k,z.trans e.sym⟩

/-- CRT obstruction, constructing (1,-1) as 1+(b-2)a^L for a return exponent L modulo b. -/
theorem split_obstruction (ha : 2<a) (hb : 2<b) (cop : UnitAt b a) : ¬Generates q (a*b) := by
  intro gen
  have bp := Nat.lt_trans Nat.two_pos hb
  have mt := Nat.lt_of_lt_of_le ha (dLe (Nat.mul_pos (Nat.lt_trans Nat.two_pos ha) bp) (Nat.dvd_mul_right a b))
  have mp := Nat.lt_trans Nat.two_pos mt
  obtain ⟨t,ht⟩ := geSplit (Nat.le_of_lt hb)
  obtain ⟨l,pos,ret⟩ := period bp cop
  have d : a∣a^l := by
    cases l with
    | zero => exact False.elim (Nat.lt_irrefl _ pos)
    | succ l => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  let z := a^l*t
  let u := 1+z
  have da : a∣z := dMul d t
  have db : b∣u+1 := by
    have e := (ret.mul t).shift 2
    rw [Nat.one_mul,Nat.add_comm _ 2,Nat.add_comm t 2,←ht] at e
    have eq : u+1 = 2+a^l*t := by unfold u z; rw [Nat.add_right_comm]
    rw [eq]
    exact e.sym.dv bp (drefl b) (drefl b)
  have inv : Inv (a*b) u := by
    constructor
    · have prod : a*b∣z*(u+1) := by
        obtain ⟨i,di⟩ := da
        obtain ⟨j,dj⟩ := db
        exact ⟨i*j,by rw [di,dj]; poly⟩
      have eq : u*u=1+z*(u+1) := by
        change (1+z)*u=1+z*(u+1)
        rw [am,Nat.one_mul,Nat.mul_succ,Nat.add_comm (z*u),←Nat.add_assoc]
      rw [eq]
      exact offset prod
    · intro g
      exact (sig_inv db hb).2 (g.project (Nat.dvd_mul_left _ _))
  obtain ⟨v,vh⟩ := ltSplit (a:=0) mp
  rw [Nat.zero_add] at vh
  have neg := sig_inv (m:=a*b) (x:=v) ⟨1,by rw [Nat.mul_one]; exact vh.symm⟩ mt
  obtain ⟨i,hi⟩ := generate_all gen mp inv.unit
  obtain ⟨j,hj⟩ := generate_all gen mp neg.unit
  have both := (hi.sym.trans (no_two_involutions _ _ (inv.move hi) (neg.move hj))).trans hj
  have va := (both.sym.project (Nat.dvd_mul_right a b)).trans (offset da)
  exact (sig_inv (x:=v) (m:=a) ⟨b,vh.symm⟩ ha).2 va

end Spectrum
