/- Objects, Axioms, and basic Notation, all in ZFC namespace -/

import Lean

namespace ZFC

noncomputable section

section objects
/-- `Set` represents the basic type; apart from propositions, everything is a set -/
axiom Set : Type

/--
`Set` can contain elements; `membership a b` claims a is in b, use `a ∈ b` as notation.
Referred to as `mem` in theorems.

Notation `a ∉ b` desugars to `¬ a ∈ b`.
-/
axiom membership : Set → Set → Prop

def notMembership : Set → Set → Prop := fun a b => ¬ membership a b

infix:50 (priority := high) " ∈ " => membership
notation:50 (priority := high) x:50 " ∉ " y:51 => ¬(x ∈ y)

/- simple delaborator to make `x ∉ y` remain prettyprinted. -/
section not_mem_notation
open Lean PrettyPrinter Delaborator in
@[app_unexpander Not]
def unexpandNotMem : Unexpander
  | `(Not $mem:term) =>
      match mem with
      | `($x ∈ $y) => `($x ∉ $y)
      | _ => throw ()
  | _ => throw ()
end not_mem_notation

/-
Allows bounded quantifer: `∀ x ∈ S, P x` desugars to `∀ x, x ∈ S → P x` and
`∃ x ∈ S, P x` desugars to `∃ x, x ∈ S → P x`.
-/
section bounded_quantifier_notation
syntax (priority := high) "∀ " ident " ∈ " term:51 ", " term:0 : term
macro_rules
  | `(∀ $x:ident ∈ $S:term, $body:term) => `(∀ $x:ident, $x ∈ $S → $body)
syntax (priority := high) "∃ " ident " ∈ " term:51 ", " term:0 : term
macro_rules
  | `(∃ $x:ident ∈ $S:term, $body:term) => `(∃ $x:ident, $x ∈ $S ∧ $body)
end bounded_quantifier_notation

/--
`subset A B` means every element in `A` is in `B` and is denoted as `A ⊆ B`
Referred to as `subset` in theorems.
-/
def subset (A B) := ∀ x, x ∈ A → x ∈ B

infix:50 (priority := high + 100) " ⊆ " => subset

end objects

/- ZFC axioms -/
section axioms

/--
Axiom of Extensionality

Defines equality between sets: `A = B` means every element in `A` is in `B` and vice versa.
-/
axiom extensionality {A B} : (A = B) ↔ ∀ x, x ∈ A ↔ x ∈ B

/--
Axiom of Empty

There exists an empty set `∅` that contains no elements. Referred to as `empty` in theorems.
-/
axiom empty : ∃ x : Set, ∀ y : Set, y ∉ x

notation:max (priority := high) "∅" => Classical.choose empty

/--
Axiom of Separation

Given a set `S` and some proposition `P x` (which can be viewed as a "filter"), there exists a set of
all elements in `S` that satisfy the proposition (filter `S` for `P x`).

Referred to as `sep` in theorems.
-/
axiom separation (S : Set) (P : Set → Prop) : ∃ (T : Set), ∀ x, x ∈ T ↔ (x ∈ S ∧ P x)

/-
Notation: `{x ∈ S, P x}` is the set of all elements in `x` in `S` that satisfy `P x`.
-/
section separation_notation

def separationSet (S : Set) (P : Set → Prop) : Set :=
  Classical.choose (separation S P)

syntax:max "{" Lean.Parser.Term.funBinder " ∈ " term " : " term "}" : term

macro_rules
  | `({ $x:funBinder ∈ $S:term : $P:term }) => `(separationSet $S (fun $x => $P))

@[app_unexpander separationSet]
def unexpandSeparation : Lean.PrettyPrinter.Unexpander
  | `($_ $S fun $x => $P) => `({ $x ∈ $S : $P})
  | _ => throw ()

end separation_notation

/-- From separation we can define setminus -/
def diff (A B : Set) : Set := separationSet A (fun x => x ∉ B)

infixl:65 " \\ " => diff  -- \ or \

/--
From separation we can define intersection: `A ∩ B = {x ∈ A : x ∈ B}`.
Referred to as `inter` in theorems.
-/
def inter (A B : Set) := {x ∈ A : x ∈ B}
infixl:70 (priority := high) " ∩ " => inter

/--
Axiom of Pairing

Given any two elements, there exists a `Set` containing those two elements only.
-/
axiom pairing (a b : Set) : ∃ (X : Set), ∀ y, (y ∈ X ↔ (y = a) ∨ (y = b))

/--
Axiom of Union

Given a set `S`,there exists a set of all elements in `S`.
-/
axiom union (S : Set) : ∃ (U : Set), ∀ x, x ∈ U ↔ ∃ s ∈ S, x ∈ s

/-
We use notation `⋃ S` (\bigcup) to be the union of all sets in `S` and
`a ∪ b` (\cup) to be the union of two sets (namely, `⋃ {a, b}`).

Union `⋃` is refered to as `union` and pairwise union `∪` is refered to as `biunion`.

From pairing and union, we can prove the existence of certain sets.
The following allows for notation `{e₁, e₂, ..., eₖ}` to construct a set of only those elements.
The set above desugars into `{e₁} ∪ {e₂} ∪ ⋯ ∪ {eₖ}`, where `{a} = single a` comes
from the pairing axiom with `a, a`.

Note that `{a} ∪ {b}` will be presented in the info view as the set `{a, b}`, which
could be simply the set `{a}` if `a = b`.
-/
section set_notation

open Lean
open Lean.Elab
open Lean.Elab.Term
open Lean.Meta
open Lean.PrettyPrinter
open Delaborator SubExpr

/-- `pair a b = {a b}` -/
def pair (a b : Set) : Set := Classical.choose (pairing a b)

/-- `single a = {a}` -/
def single (a : Set) : Set := Classical.choose (pairing a a)

/-- define `unionSet` to be witness of `union` -/
def unionSet (S : Set) := Classical.choose (union S)

-- notation
prefix:1000 "⋃ " => unionSet

/-- define `biunionSet A B` to be the set `A ∪ B` -/
def biunionSet (A B : Set) := Classical.choose (union (pair A B))

-- notation
infixl:65 (priority := high) " ∪ " => biunionSet

/- Set building notation -/
declare_syntax_cat set_cons
declare_syntax_cat set
syntax:max (priority := high + 100) "{" set_cons "}" : set
syntax:max (priority := high + 100) "{" "}" : set
syntax:max term : set_cons
syntax:max term ", " set_cons : set_cons
syntax:max set : term


partial def elab_set_cons :
    Syntax → TermElabM (TSyntax `term)
  | `(set| {}) => `(∅)
  | `(set| {$a:set_cons}) => elab_set_cons a
  | `(set_cons| $a:term) => `(single $a)
  | `(set_cons| $a:term, $b:set_cons) => do
    let b ← elab_set_cons b
    `((single $a) ∪ $b)
  | _ => do
  throwError "Failed to elaborate expression."

elab:max e:set:max : term => do
  elabTerm (← elab_set_cons e) none

/-- delaborator checks whenever we have (single x) ∪ stuff -/
partial def delab_set_cons : DelabM (TSyntax `set_cons) := do
  let e ← getExpr
  -- Try to match: (single a) ∪ rest
  if e.isAppOf ``biunionSet then
    let lhs := e.appFn!.appArg!
    -- Check if LHS is single
    if lhs.isAppOfArity ``single 1 then
      -- Delaborate the element inside singleton
      let aStx ← withAppFn (withAppArg (withAppArg delab))
      -- Recursively process RHS
      let restStx ← withAppArg delab_set_cons
      -- Build: a, rest
      `(set_cons| $aStx:term, $restStx:set_cons)
    else
      failure
  -- Base case: just single a (no more unions)
  else if e.isAppOfArity ``single 1 then
    let aStx ← withAppArg delab
    `(set_cons| $aStx:term)
  else
    failure

@[app_delab single, app_delab biunionSet]
def delabSetBuilder : Delab := do
  let stx ← delab_set_cons
  let termStx : TSyntax `term := ⟨← `(set| {$stx})⟩  -- unwrap and rewrap
  `($termStx)

end set_notation

/--
Axiom of Powerset

Given a set `S`, there exists a set of all subsets of `S`.
-/
axiom powerset (S : Set) : ∃ (T : Set), ∀ x, x ∈ T ↔ x ⊆ S

/-- notation: `𝒫 S` for the powerset of `S`. -/
def powersetSet (S : Set) := Classical.choose (powerset S)
prefix:1000 "𝒫 " => powersetSet

/-
Axiom of Infinity + definitions

We use `ω` to denote the smallest inductive set.
-/
section infinity

/--
Successor of `x` is the set `x ∪ {x}`. Denoted as `succ` in theorems,
use `x⁺` as notation.
-/
def succ (x : Set) := x ∪ {x}
postfix:1023 (priority := high) "⁺" => succ  -- but write it as \sup+

/-- Set `S` is inductive (`ind`) if `∅ ∈ S` and `∀ x ∈ S, x⁺ ∈ S` -/
def ind (S : Set) := ∅ ∈ S ∧ ∀ x ∈ S, x⁺ ∈ S

/--
Axiom of Infinity

There exists an inductive set.
-/
axiom infinity : ∃ (S : Set), ind S

def infinitySet := Classical.choose infinity

/-- The smallest inductive set is denoted `ω`. -/
def ω := {x ∈ infinitySet : ∀ S, ind S → x ∈ S}

end infinity

/--
Axiom of Foundation
-/
axiom foundation (S : Set) (h : S ≠ ∅) : ∃ x ∈ S, x ∩ S = ∅

end axioms

end

end ZFC
