{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Monoidal.Tiny where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Dual
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More

private
  variable
    ℓC ℓC' : Level

module _ (M : MonoidalCategory ℓC ℓC') (⟜s : AllLeftResiduals M)
  (bp : BinProducts (MonoidalCategory.C M))
  (term : Terminal' (MonoidalCategory.C M))
  where
  private
    module M = MonoidalCategory M
    module ⟜ = LeftResidualsNotation ⟜s
    module 𝟙 = TerminalNotation term
  open BinProductsNotation bp

  module _ (p b : M.ob) where
    ⟜-unit : M.C [ b , (p M.⊗ b) ⟜.⟜ p ]
    ⟜-unit = ⟜.lda {a = p} {b = p M.⊗ b} M.id

    ⟜-frobenius : M.C [ p M.⊗ (b ⟜.⟜ p) , b × (p M.⊗ 𝟙.𝟙) ]
    ⟜-frobenius = ⟜.app {a = p} {b = b} ,p (M.id M.⊗ₕ 𝟙.!t)

  record isTiny (p : M.ob) : Type (ℓ-max ℓC ℓC') where
    no-eta-equality
    field
      isIso-unit : ∀ b → isIso M.C (⟜-unit p b)
      isIso-frobenius : ∀ b → isIso M.C (⟜-frobenius p b)

module _ (M : MonoidalCategory ℓC ℓC') (⊸s : AllRightResiduals M)
  (bp : BinProducts (MonoidalCategory.C M))
  (term : Terminal' (MonoidalCategory.C M))
  where
  private
    module M = MonoidalCategory M

  ⊸-unit : ∀ p b → M.C [ b , _ ]
  ⊸-unit = ⟜-unit (M ^co) (⊸s→⟜s^co ⊸s) bp term

  ⊸-frobenius : ∀ p b → M.C [ _ , _ ]
  ⊸-frobenius = ⟜-frobenius (M ^co) (⊸s→⟜s^co ⊸s) bp term

  isTinyRight : M.ob → Type (ℓ-max ℓC ℓC')
  isTinyRight = isTiny (M ^co) (⊸s→⟜s^co ⊸s) bp term
