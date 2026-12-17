module Cubical.Data.HSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool.More using (Bool*Set) public
open import Cubical.Data.HSet.Pi using (ΠSet) public
open import Cubical.Data.Bool using (Bool ; isSetBool)
open import Cubical.Data.Empty using (⊥ ; ⊥* ; isProp⊥ ; isProp⊥*)
open import Cubical.Data.Unit using (Unit* ; isSetUnit*)
open import Cubical.Data.Nat using (ℕ ; isSetℕ)
open import Cubical.Data.List using (List ; isOfHLevelList)
open import Cubical.Data.Maybe using (Maybe ; isOfHLevelMaybe)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; isSet⊎)
import Cubical.Data.Equality as Eq
open import Cubical.Data.Equality.More using (isSet→isSetEq)

private
  variable
    ℓ ℓ' : Level
    A : Type ℓ


⊥*Set : hSet ℓ
⊥*Set = ⊥* , isProp→isSet isProp⊥*

Unit*Set : hSet ℓ
Unit*Set = Unit* , isSetUnit*

BoolSet : hSet ℓ-zero
BoolSet = Bool , isSetBool

⊥Set : hSet ℓ-zero
⊥Set = ⊥ , isProp→isSet isProp⊥

ℕSet : hSet ℓ-zero
ℕSet = ℕ , isSetℕ

LiftSet : hSet ℓ → hSet (ℓ-max ℓ ℓ')
LiftSet {ℓ' = ℓ'} X = Lift ℓ' ⟨ X ⟩ , isOfHLevelLift 2 (X .snd)

ListSet : hSet ℓ → hSet ℓ
ListSet X = List ⟨ X ⟩ , isOfHLevelList 0 (X .snd)

MaybeSet : hSet ℓ → hSet ℓ
MaybeSet X = Maybe ⟨ X ⟩ , isOfHLevelMaybe 0 (X .snd)

ΣSet : (X : hSet ℓ) → (⟨ X ⟩ → hSet ℓ') → hSet (ℓ-max ℓ ℓ')
ΣSet X Y = (Σ[ x ∈ ⟨ X ⟩ ] ⟨ Y x ⟩) , isSetΣ (X .snd) λ x → Y x .snd

_×Set_ : hSet ℓ → hSet ℓ' → hSet (ℓ-max ℓ ℓ')
X ×Set Y = (⟨ X ⟩ × ⟨ Y ⟩) , isSet× (X .snd) (Y .snd)

PropSet : (P : Type ℓ) → isProp P → hSet ℓ
PropSet P isPropP = P , isProp→isSet isPropP

_⊎Set_ : hSet ℓ → hSet ℓ' → hSet (ℓ-max ℓ ℓ')
X ⊎Set Y = (⟨ X ⟩ ⊎ ⟨ Y ⟩) , isSet⊎ (X .snd) (Y .snd)

EqSet : (X : hSet ℓ) → ⟨ X ⟩ → ⟨ X ⟩ → hSet ℓ
EqSet X x y = PropSet (x Eq.≡ y) (isSet→isSetEq (X .snd))
