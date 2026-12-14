prelude

-- Lean 4's LCNF IR stage looks up root lcErased/lcAny on every inductive under prelude.
inductive lcErased : Type
inductive lcAny : Type

namespace DeepERHBlueprint

noncomputable section

inductive False : Prop
def Not (P : Prop) : Prop := P → False
def False.elim {C : Sort u} (h : False) : C := False.rec (motive := fun _ => C) h
inductive True : Prop where | intro : True
inductive And (A B : Prop) : Prop where | intro : A → B → And A B
theorem And.left {A B : Prop} (h : And A B) : A := And.rec (fun a _ => a) h
theorem And.right {A B : Prop} (h : And A B) : B := And.rec (fun _ b => b) h
inductive Exists {α : Sort u} (P : α → Prop) : Prop where | intro (w : α) (h : P w) : Exists P
inductive Eq {α : Sort u} (a : α) : α → Prop where | refl : Eq a a
theorem Eq.symm {α : Sort u} {a b : α} (h : Eq a b) : Eq b a := Eq.rec (motive := fun x _ => Eq x a) Eq.refl h
theorem Eq.trans {α : Sort u} {a b c : α} (h1 : Eq a b) (h2 : Eq b c) : Eq a c := Eq.rec (motive := fun x _ => Eq a x) h1 h2
theorem congrArg {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : Eq a b) : Eq (f a) (f b) := Eq.rec (motive := fun x _ => Eq (f a) (f x)) Eq.refl h

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

def N0 : Nat := Nat.zero
def N1 : Nat := Nat.succ N0
def N2 : Nat := Nat.succ N1
def N3 : Nat := Nat.succ N2
def N5 : Nat := Nat.succ (Nat.succ N3)
def N6 : Nat := Nat.succ N5

def pred (n : Nat) : Nat := Nat.rec N0 (fun m _ => m) n
def isZeroProp (n : Nat) : Prop := Nat.rec True (fun _ _ => False) n
theorem succ_ne_zero (n : Nat) (h : Eq (Nat.succ n) N0) : False :=
  @Eq.rec Nat N0 (fun x _ => isZeroProp x) True.intro (Nat.succ n) (Eq.symm h)
theorem succ_inj {a b : Nat} (h : Eq (Nat.succ a) (Nat.succ b)) : Eq a b := congrArg pred h

def add (a b : Nat) : Nat := Nat.rec a (fun _ ih => Nat.succ ih) b
theorem add_succ (a b : Nat) : Eq (add a (Nat.succ b)) (Nat.succ (add a b)) := Eq.refl
theorem zero_add (a : Nat) : Eq (add N0 a) a :=
  Nat.rec (motive := fun x => Eq (add N0 x) x) Eq.refl (fun _ ih => congrArg Nat.succ ih) a
theorem succ_add (a b : Nat) : Eq (add (Nat.succ a) b) (Nat.succ (add a b)) :=
  Nat.rec (motive := fun x => Eq (add (Nat.succ a) x) (Nat.succ (add a x))) Eq.refl (fun _ ih => congrArg Nat.succ ih) b
theorem add_assoc (a b c : Nat) : Eq (add (add a b) c) (add a (add b c)) :=
  Nat.rec (motive := fun x => Eq (add (add a b) x) (add a (add b x))) Eq.refl (fun _ ih => congrArg Nat.succ ih) c
theorem add_comm (a b : Nat) : Eq (add a b) (add b a) :=
  Nat.rec (motive := fun x => Eq (add a x) (add x a)) (Eq.symm (zero_add a))
    (fun x ih => Eq.trans (congrArg Nat.succ ih) (Eq.symm (succ_add x a))) b
theorem add_right_cancel {a b c : Nat} : Eq (add a c) (add b c) → Eq a b :=
  Nat.rec (motive := fun x => Eq (add a x) (add b x) → Eq a b) (fun h => h) (fun _ ih h => ih (succ_inj h)) c
theorem add_left_cancel {a b c : Nat} (h : Eq (add a b) (add a c)) : Eq b c :=
  add_right_cancel (c := a) (Eq.trans (add_comm b a) (Eq.trans h (add_comm a c)))

def mul (a b : Nat) : Nat := Nat.rec N0 (fun _ ih => add ih a) b
def Le (a b : Nat) : Prop := Exists (fun k => Eq (add a k) b)
def Lt (a b : Nat) : Prop := Le (Nat.succ a) b
theorem le_refl (a : Nat) : Le a a := Exists.intro N0 Eq.refl
theorem le_trans {a b c : Nat} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      Exists.intro (add k1 k2)
        (Eq.trans (Eq.symm (add_assoc a k1 k2)) (Eq.trans (congrArg (fun z => add z k2) hk1) hk2))) h2) h1
theorem not_succ_le_self (a : Nat) (h : Le (Nat.succ a) a) : False :=
  Exists.rec (fun k hk =>
    succ_ne_zero k (add_left_cancel (Eq.trans (Eq.symm (add_succ a k)) (Eq.trans (Eq.symm (succ_add a k)) hk)))) h
theorem not_le_and_lt {a b : Nat} (hle : Le a b) (hlt : Lt b a) : False :=
  not_succ_le_self b (le_trans hlt hle)
theorem add_le_add {a b c d : Nat} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) :=
  Exists.rec (fun k1 hk1 =>
    Exists.rec (fun k2 hk2 =>
      have mid : Eq (add (add a c) (add k1 k2)) (add (add a k1) (add c k2)) :=
        Eq.trans (add_assoc a c (add k1 k2))
          (Eq.trans (congrArg (add a)
            (Eq.trans (Eq.symm (add_assoc c k1 k2))
              (Eq.trans (congrArg (fun z => add z k2) (add_comm c k1)) (add_assoc k1 c k2))))
            (Eq.symm (add_assoc a k1 (add c k2))))
      Exists.intro (add k1 k2)
        (Eq.trans mid (Eq.trans (congrArg (fun z => add z (add c k2)) hk1) (congrArg (add b) hk2)))) h2) h1

theorem bose_halfline_fee_damping_bound (dummy damped fee1 fee2 fee3 cap : Nat)
    (hMask : Le dummy (add damped (add fee1 (add fee2 fee3))))
    (h1 : Le fee1 cap) (h2 : Le fee2 cap) (h3 : Le fee3 cap) :
    Le dummy (add damped (mul cap N3)) :=
  have h23 : Le (add fee2 fee3) (add cap cap) := add_le_add h2 h3
  have h123 : Le (add fee1 (add fee2 fee3)) (add cap (add cap cap)) := add_le_add h1 h23
  have h3c : Eq (add cap (add cap cap)) (mul cap N3) :=
    Eq.trans (Eq.symm (add_assoc cap cap cap))
      (congrArg (fun z => add (add z cap) cap) (Eq.symm (zero_add cap)))
  le_trans hMask
    (add_le_add (le_refl damped)
      (Eq.rec (motive := fun z _ => Le (add fee1 (add fee2 fee3)) z) h123 h3c))

theorem activation_three_part_cap_five (gainSum lowCost highCost extCost : Nat)
    (hTotal : Le gainSum (add (add lowCost highCost) extCost))
    (hS : Le lowCost N1)
    (hT : Le highCost N2)
    (hB : Le extCost N2) :
    Le gainSum N5 :=
  le_trans hTotal (add_le_add (add_le_add hS hT) hB)

structure GaloisViewInvariance where
  Carrier     : Type
  ViewType    : Type
  act         : Carrier → Carrier
  withFinal   : Carrier → ViewType
  price       : ViewType → Nat
  conjEq      : ∀ y : Carrier, Eq (withFinal (act y)) (withFinal y)

theorem galois_conjugation_view_invariance (G : GaloisViewInvariance) (y : G.Carrier) :
    Eq (G.price (G.withFinal (G.act y))) (G.price (G.withFinal y)) :=
  congrArg G.price (G.conjEq y)

theorem fan_splitting_threshold_compose (baseThresh fieldThresh q : Nat)
    (hq : Le (add baseThresh fieldThresh) q) :
    And (Le baseThresh q) (Le fieldThresh q) :=
  And.intro
    (le_trans (Exists.intro fieldThresh Eq.refl) hq)
    (le_trans (Exists.intro baseThresh (add_comm fieldThresh baseThresh)) hq)

theorem digitsum_precision_telescoping_induction
    (Attainable : Nat → Prop) (m steps : Nat)
    (hInit : Attainable m)
    (hStep : ∀ j : Nat, Le m j → Attainable j → Attainable (Nat.succ j)) :
    Attainable (add m steps) :=
  Nat.rec
    (motive := fun k => Attainable (add m k))
    hInit
    (fun k ih => hStep (add m k) (Exists.intro k Eq.refl) ih)
    steps

theorem deep_upper_five_vs_telescoping_gain_contradiction
    (gainAt : Nat → Nat) (lowCost highCost extCost : Nat)
    (hS : Le lowCost N1)
    (hT : Le highCost N2)
    (hB : Le extCost N2)
    (hBase : Le N0 (gainAt N0))
    (hStep : ∀ j : Nat, Le j (gainAt j) → Le (Nat.succ j) (gainAt (Nat.succ j)))
    (hCapAt6 : Le (gainAt N6) (add (add lowCost highCost) extCost)) :
    False :=
  have hAtt6 : Le (add N0 N6) (gainAt (add N0 N6)) :=
    digitsum_precision_telescoping_induction (fun j => Le j (gainAt j)) N0 N6
      hBase (fun j _ ih => hStep j ih)
  have hGe6 : Le N6 (gainAt N6) :=
    Eq.rec (motive := fun z _ => Le z (gainAt z)) hAtt6 (zero_add N6)
  have hLe5 : Le (gainAt N6) N5 :=
    activation_three_part_cap_five (gainAt N6) lowCost highCost extCost hCapAt6 hS hT hB
  not_le_and_lt hLe5 hGe6

end
end DeepERHBlueprint
