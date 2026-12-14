{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedProduct.SetIndexed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.IndexedProduct.Base public
  hiding (IndexedProducts ; module IndexedProductsNotation)

private
  variable
    ℓC ℓC' : Level

module _ (C : Category ℓC ℓC') where
  IndexedProducts : (ℓ : Level) → Type _
  IndexedProducts ℓ = ∀ (X : hSet ℓ) (c⟨x⟩ : ⟨ X ⟩ → C .Category.ob)
    → ΠTy C c⟨x⟩
