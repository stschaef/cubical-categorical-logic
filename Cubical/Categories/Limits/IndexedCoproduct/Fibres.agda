{-# OPTIONS --lossy-unification #-}
-- TODO upstream to ccl
module Cubical.Categories.Limits.IndexedCoproduct.Fibres where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.IndexedCoproduct.Base

private
  variable
    ℓC ℓC' ℓ : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} (term : Terminal' C)
  (⊕s : IndexedCoproducts C ℓ) (eqs : Equalizers C) where
  private
    module C = Category C
    module ⊕ (X : hSet ℓ) (c : ⟨ X ⟩ → C.ob) = ⊕TyNotation c (⊕s X c)
    module 𝟙 = TerminalNotation term

  module _ (X : hSet ℓ) (A : ⟨ X ⟩ → C.ob) where
    shape : C [ ⊕s X A .vertex , ⊕s X (λ _ → 𝟙.𝟙) .vertex ]
    shape = ⊕.case X A λ x → 𝟙.!t C.⋆ ⊕.inj X (λ _ → 𝟙.𝟙) x

    at : ⟨ X ⟩ → C [ ⊕s X A .vertex , ⊕s X (λ _ → 𝟙.𝟙) .vertex ]
    at x = 𝟙.!t C.⋆ ⊕.inj X (λ _ → 𝟙.𝟙) x

    record FibreAt (x : ⟨ X ⟩) : Type ℓC' where
      no-eta-equality
      field
        fibre : C [ eqs shape (at x) .vertex , A x ]
        fibre-β : fibre C.⋆ ⊕.inj X A x ≡ eqs shape (at x) .element .fst

  CoproductFibres : Type _
  CoproductFibres =
    ∀ (X : hSet ℓ) (A : ⟨ X ⟩ → C.ob) (x : ⟨ X ⟩) → FibreAt X A x
