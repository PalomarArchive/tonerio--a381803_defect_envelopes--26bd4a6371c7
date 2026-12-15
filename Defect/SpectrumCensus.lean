module

public import Defect.SpectrumUnits

@[expose] public section

set_option Elab.async false
set_option genInjectivity false
namespace Spectrum

variable {n a b p k : Nat}

def anyUnder {P : Nat → Prop} (t : ∀ i, Decidable (P i)) (m : Nat) :
    Decidable (∃ i, i<m ∧ P i) :=
  match scan t m with
  | .found i h g => .isTrue ⟨i,h,g⟩
  | .clear h => .isFalse (by intro v; obtain ⟨i,l,x⟩ := v; exact h i l x)

def unitsTest (hn : 0<n) (x : Nat) : Decidable (UnitAt n x) :=
  let t : ∀ p, Decidable (Prime p ∧ p∣n ∧ p∣x) := fun p =>
    letI := primeTest p
    letI := divTest p n
    letI := divTest p x
    inferInstance
  match scan t (n+1) with
  | .found p _ h => .isFalse (fun u => u p h.1 h.2.1 h.2.2)
  | .clear h => .isTrue (fun p hp d v => h p (Nat.lt_succ_of_le (dLe hn d)) ⟨hp,d,v⟩)

/-- A finite monotone stage. Soundness and a strict growth budget travel with the table. -/
structure Stage (n k : Nat) where
  mark : Nat → Prop
  test : ∀ i, Decidable (mark i)
  seed : mark 1
  sound : ∀ i, mark i → i<n ∧ Hit n i
  progress : Pack mark k

def start (hn : 1<n) : Stage n 1 :=
  ⟨fun i => i=1, fun i => Nat.decEq i 1, rfl,
   by intro i h; change i=1 at h; subst i; exact ⟨hn,1,Supported.one n,Cong.refl n 1⟩,
   .add (x:=1) rfl .nil⟩

def edge (hn : 0<n) (s : Stage n k) (i p : Nat) : Prop :=
  s.mark i ∧ Prime p ∧ p∣n ∧ ¬s.mark (reduce hn (i*p)).val

def edgeTest (hn : 0<n) (s : Stage n k) (i p : Nat) : Decidable (edge hn s i p) :=
  match s.test i with
  | .isFalse no => .isFalse (fun e => no e.1)
  | .isTrue yes => match divTest p n with
    | .isFalse no => .isFalse (fun e => no e.2.2.1)
    | .isTrue d => match primeTest p with
      | .isFalse no => .isFalse (fun e => no e.2.1)
      | .isTrue hp => match s.test (reduce hn (i*p)).val with
        | .isTrue old => .isFalse (fun e => e.2.2.2 old)
        | .isFalse new => .isTrue ⟨yes,hp,d,new⟩

def extend (hn : 0<n) (s : Stage n k) (i p : Nat) (h : edge hn s i p) : Stage n (k+1) :=
  let y := (reduce hn (i*p)).val
  let mark := fun j => j=y ∨ s.mark j
  ⟨mark, fun j => by
    letI := s.test j
    exact inferInstanceAs (Decidable (j=y ∨ s.mark j)), .inr s.seed, by
    intro j hj
    cases hj with
    | inr g => exact s.sound _ g
    | inl e =>
      subst j
      obtain ⟨x,hx,g⟩ := (s.sound i h.1).2
      exact ⟨(reduce hn _).below,x*p,hx.step h.2.1 h.2.2.1,(g.mul p).trans (red hn _)⟩,
   .add (x:=y) (.inl rfl) (s.progress.mono fun j v => ⟨.inr v,fun e => h.2.2.2 (Eq.mp (congrArg s.mark e) v)⟩)⟩

def Closed (hn : 0<n) (s : Stage n k) : Prop :=
  ∀ i, i<n → ∀ p, p<n+1 → ¬edge hn s i p

theorem complete (hn : 0<n) (s : Stage n k) (h : Closed hn s) (x : Nat) (g : Supported n x) :
    s.mark (reduce hn x).val := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.lt_or_eq_of_le g.1 with
    | inr e =>
      subst x
      have v := (red hn 1).eq (s.sound 1 s.seed).1 (reduce hn 1).below
      exact v ▸ s.seed
    | inl gt =>
      obtain ⟨q,hq,d⟩ := primeFactor _ gt
      have dv := g.2 q hq d
      obtain ⟨y,e⟩ := d
      subst x
      have sy := g.factor
      have lt : y<q*y := by
        have z := Nat.mul_lt_mul_of_pos_right hq.1 sy.1
        rw [Nat.one_mul] at z
        exact z
      let i := (reduce hn y).val
      have a := ih y lt sy
      have done : s.mark (reduce hn (i*q)).val := by
        cases s.test (reduce hn (i*q)).val with
        | isTrue yes => exact yes
        | isFalse no => exact False.elim (h i (reduce hn y).below q (Nat.lt_succ_of_le (dLe hn dv)) ⟨a,hq,dv,no⟩)
      have both := ((red hn (y*q)).sym.trans ((red hn y).mul q)).trans (red hn (i*q))
      have eq := both.eq (reduce hn _).below (reduce hn _).below
      rw [Nat.mul_comm q y,eq]
      exact done

def Table (n : Nat) := ∀ r, Decidable (Hit n r)

def finish (hn : 0<n) (s : Stage n k) (h : Closed hn s) : Table n := fun r =>
  match s.test (reduce hn r).val with
  | .isTrue v => .isTrue (by
      obtain ⟨x,hx,eq⟩ := (s.sound _ v).2
      exact ⟨x,hx,eq.trans (red hn r).sym⟩)
  | .isFalse v => .isFalse (by
      intro g
      obtain ⟨x,hx,eq⟩ := g
      have e := (((red hn x).sym.trans eq).trans (red hn r)).eq (reduce hn _).below (reduce hn _).below
      exact v (e ▸ complete hn s h x hx))

def advance (hn : 0<n) (s : Stage n k) : Sum (Stage n (k+1)) (Table n) :=
  match scan (fun i => anyUnder (edgeTest hn s i) (n+1)) n with
  | .clear no => .inr (finish hn s (fun i hi p hp e => no i hi ⟨p,hp,e⟩))
  | .found i _ v =>
    match scan (edgeTest hn s i) (n+1) with
    | .found p _ e => .inl (extend hn s i p e)
    | .clear no => False.elim (by obtain ⟨j,l,w⟩ := v; exact no j l w)

/-- At most n strict insertions from the singleton seed would require n+1 distinct residues. -/
def hitTable (hn : 1<n) : Table n :=
  let step := fun (j : Nat) (st : Sum (Stage n (j+1)) (Table n)) =>
    match st with
    | .inl s => advance (Nat.lt_trans Nat.zero_lt_one hn) s
    | .inr t => .inr t
  match Nat.rec (motive:=fun j => Sum (Stage n (j+1)) (Table n)) (.inl (start hn)) step n with
  | .inr t => t
  | .inl s => False.elim (Nat.not_succ_le_self n (s.progress.bounded fun i h => (s.sound i h).1))

def census (n : Nat) : Size (Missing n) :=
  if hn : 1<n then
    let t := hitTable hn
    prefixSize (Lost n) (fun x =>
      letI := unitsTest (Nat.lt_trans Nat.zero_lt_one hn) x
      letI := t x
      inferInstanceAs (Decidable (¬UnitAt n x ∧ ¬Hit n x))) n
  else
    ⟨0,.nil,by
      intro j s
      apply s.bounded
      intro r hr
      have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) hr.1
      exact False.elim (hr.2.1 (fun _ hp d _ => hn (Nat.lt_of_lt_of_le hp.1 (dLe pos d))))⟩

/-- The exact number in A381803; n=0 is an unused totalization. -/
def defect (n : Nat) := (census n).val

theorem lower (s : Pack (Missing n) k) : k≤defect n := (census n).upper k s
theorem enough (n : Nat) : Pack (Missing n) (defect n) := (census n).enough

theorem slice_bound {m : Nat} (hp : Prime p) (d : p∣m) (s : Pack (U m) (k+1)) :
    k≤defect (p*m) := lower ((fibre_pack hp d s).mono (fun _ h => h.1))

end Spectrum
