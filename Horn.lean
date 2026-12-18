import Init

/-!
An abstract executable checker for finite lists of definite Horn clauses.
Atoms are natural numbers. Labels have already been resolved to whole clauses.
The model allows arbitrary finite arity and redundant deductions. A stricter
front end may reject such inputs. These proofs do not verify a Python program,
a parser, a search strategy, a serialization format, or a code generator.
-/
namespace Horn
set_option autoImplicit false

structure Rule where
  premises : List Nat
  conclusion : Nat
  deriving DecidableEq

/-- A clause with no premises is a fact. -/
def Models (rules : List Rule) (V : Nat → Prop) : Prop :=
  ∀ r ∈ rules, (∀ a ∈ r.premises, V a) → V r.conclusion

def Entails (rules : List Rule) (goal : Nat) : Prop :=
  ∀ V : Nat → Prop, Models rules V → V goal

/-- Check membership and every prerequisite before extending the known atoms. -/
def walk (rules : List Rule) (goal : Nat) : List Rule → List Nat → Bool
  | [], seen => decide (goal ∈ seen)
  | r :: rest, seen =>
    if r ∈ rules then
      if r.premises.all (fun a => decide (a ∈ seen)) then
        walk rules goal rest (r.conclusion :: seen)
      else false
    else false

def accepts (rules : List Rule) (goal : Nat) (steps : List Rule) : Bool :=
  walk rules goal steps []

/-- Every previously recorded atom must already hold in the interpretation. -/
theorem walk_sound {rules : List Rule} {goal : Nat} {V : Nat → Prop}
    (valid : Models rules V) (steps : List Rule) (seen : List Nat)
    (known : ∀ a ∈ seen, V a) (ok : walk rules goal steps seen = true) : V goal := by
  induction steps generalizing seen with
  | nil => exact known goal (of_decide_eq_true ok)
  | cons r rest ih =>
    unfold walk at ok
    split at ok
    · rename_i member
      split at ok
      · rename_i ready
        have added : V r.conclusion :=
          valid r member (fun a ha => known a
            (of_decide_eq_true (List.all_eq_true.mp ready a ha)))
        apply ih (r.conclusion :: seen) _ ok
        intro a ha
        cases List.mem_cons.mp ha with
        | inl eq => exact eq.symm ▸ added
        | inr old => exact known a old
      · cases ok
    · cases ok

theorem proof_sound {rules : List Rule} {goal : Nat} {steps : List Rule}
    (ok : accepts rules goal steps = true) : Entails rules goal := by
  intro V valid
  exact walk_sound valid steps [] (fun _ h => nomatch h) ok

/-- A valuation refutes entailment if all clauses hold while the goal fails. -/
def counterexample (rules : List Rule) (goal : Nat) (v : Nat → Bool) : Bool :=
  if v goal then false
  else rules.all (fun r => if r.premises.all v then v r.conclusion else true)

theorem counterexample_sound {rules : List Rule} {goal : Nat} {v : Nat → Bool}
    (ok : counterexample rules goal v = true) : ¬ Entails rules goal := by
  unfold counterexample at ok
  split at ok
  · cases ok
  · rename_i fails
    intro entails
    apply fails
    apply entails (fun a => v a = true)
    intro r hr ready
    have holds := List.all_eq_true.mp ok r hr
    have all_true : r.premises.all v = true := List.all_eq_true.mpr ready
    cases h : r.premises.all v with
    | false =>
      rw [all_true] at h
      cases h
    | true =>
      simp only [h, ite_true] at holds
      exact holds

theorem exclusive {rules : List Rule} {goal : Nat} {steps : List Rule} {v : Nat → Bool}
    (p : accepts rules goal steps = true)
    (c : counterexample rules goal v = true) : False :=
  counterexample_sound c (proof_sound p)

/-- Widening the seen atom set preserves walk acceptance: `walk` is monotone in `seen`. -/
theorem walk_monotonic_seen {rules : List Rule} {goal : Nat} (steps : List Rule)
    (seen1 seen2 : List Nat) (sub : ∀ a ∈ seen1, a ∈ seen2)
    (ok : walk rules goal steps seen1 = true) : walk rules goal steps seen2 = true := by
  induction steps generalizing seen1 seen2 with
  | nil =>
    unfold walk at ok ⊢
    exact decide_eq_true (sub goal (of_decide_eq_true ok))
  | cons r rest ih =>
    unfold walk at ok ⊢
    split at ok
    · rename_i hmem
      simp only [hmem, ite_true]
      split at ok
      · rename_i hready
        have hready2 : r.premises.all (fun a => decide (a ∈ seen2)) = true :=
          List.all_eq_true.mpr (fun a ha =>
            decide_eq_true (sub a (of_decide_eq_true (List.all_eq_true.mp hready a ha))))
        simp only [hready2, ite_true]
        apply ih (r.conclusion :: seen1) (r.conclusion :: seen2) _ ok
        intro a ha
        cases List.mem_cons.mp ha with
        | inl heq => exact heq ▸ List.mem_cons_self
        | inr htail => exact List.mem_cons_of_mem _ (sub a htail)
      · cases ok
    · cases ok

-- Facts 0 and 1 jointly imply 2. The clause 2 → 0 cannot bootstrap a proof.
def tiny : List Rule := [⟨[],0⟩, ⟨[],1⟩, ⟨[0,1],2⟩, ⟨[2],0⟩]
example : accepts tiny 2 [⟨[],0⟩, ⟨[],1⟩, ⟨[0,1],2⟩] = true := by decide
example : accepts tiny 2 [⟨[],0⟩, ⟨[0,1],2⟩] = false := by decide
example : accepts tiny 2 [⟨[],2⟩] = false := by decide
example : accepts tiny 2 [⟨[2],0⟩, ⟨[],1⟩, ⟨[0,1],2⟩] = false := by decide
example : counterexample (tiny.drop 1) 2 (fun i => i == 1) = true := by decide

#print axioms walk_sound
#print axioms proof_sound
#print axioms counterexample_sound
#print axioms exclusive
#print axioms walk_monotonic_seen

end Horn
