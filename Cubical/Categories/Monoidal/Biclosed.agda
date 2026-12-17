{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Monoidal.Biclosed where

open import Cubical.Foundations.Prelude
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Residual

record BiclosedMonoidalCategory (ℓ ℓ' : Level) : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  no-eta-equality
  field
    M : MonoidalCategory ℓ ℓ'
  open MonoidalCategory M public
  field
    ⊸s : AllRightResiduals M
    ⟜s : AllLeftResiduals M
  open RightResidualsNotation ⊸s public using (_⊸_ ; module ⊸ue)
  open LeftResidualsNotation ⟜s public using (_⟜_ ; module ⟜ue)
