{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedCoproduct.Disjoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Relation.Nullary

open import Cubical.Categories.Category
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.IndexedCoproduct.Base

private
  variable
    ℓC ℓC' ℓ : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} (bp : BinProducts C) (init : Initial' C)
  (⊕s : IndexedCoproducts C ℓ) (eqs : Equalizers C)
  where
  private
    module C = Category C
    module ⊕ (X : hSet ℓ) (c : ⟨ X ⟩ → C.ob) = ⊕TyNotation c (⊕s X c)
    module bp a b = BinProductNotation (bp (a , b))

  Disjoint : Type _
  Disjoint = ∀ (X : hSet ℓ) (A : ⟨ X ⟩ → C.ob) {x x' : ⟨ X ⟩} → ¬ x ≡ x'
    → C [ eqs (bp.π₁ (A x) (A x') C.⋆ ⊕.inj X A x)
              (bp.π₂ (A x) (A x') C.⋆ ⊕.inj X A x') .vertex
        , init .vertex ]
