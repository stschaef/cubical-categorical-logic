{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.String where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Foundations.HLevels using (hSet)
open import Cubical.Data.Unit
open import Cubical.Data.Bool.More using (binaryFamily ; Bool*Set)
open import Cubical.Data.Empty using (rec*)

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Monoidal

private
  variable
    ℓ ℓO : Level

module _ {Ob : Type ℓO} (Σ₀ : hSet ℓ) (unit : Ob) (⌈_⌉ : ⟨ Σ₀ ⟩ → Ob) where
  StringNilCode : SPF Ob (Unit* {ℓ})
  StringNilCode = node Kₛ (λ _ → unit) rec*

  StringConsCode : ⟨ Σ₀ ⟩ → SPF Ob (Unit* {ℓ})
  StringConsCode c = node ⊗ₛ rec*
    (binaryFamily (node Kₛ (λ _ → ⌈ c ⌉) rec*) (Var tt*))

  StringStepCode : SPF Ob (Unit* {ℓ})
  StringStepCode = node (⊕ₛ Σ₀) rec* StringConsCode

  StringCode : SPF Ob (Unit* {ℓ})
  StringCode = node (⊕ₛ Bool*Set) rec*
    (binaryFamily StringNilCode StringStepCode)
