module Cubical.Data.HSet.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

private
  variable
    ℓ ℓ' : Level

ΠSet : (X : hSet ℓ) → (⟨ X ⟩ → hSet ℓ') → hSet (ℓ-max ℓ ℓ')
ΠSet X Y = (∀ x → ⟨ Y x ⟩) , isSetΠ λ x → Y x .snd
