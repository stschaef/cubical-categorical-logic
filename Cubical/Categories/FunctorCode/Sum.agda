{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Sum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum

open import Cubical.Categories.Category
open import Cubical.Categories.Displayed.Base

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓS ℓS' ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ (S₁ : Signature ℓS ℓP ℓA) (S₂ : Signature ℓS' ℓP ℓA) where
  private
    module S₁ = Signature S₁
    module S₂ = Signature S₂

  _⊎Sig_ : Signature (ℓ-max ℓS ℓS') ℓP ℓA
  _⊎Sig_ .Signature.Shape = S₁.Shape ⊎ S₂.Shape
  _⊎Sig_ .Signature.Param (inl s) = S₁.Param s
  _⊎Sig_ .Signature.Param (inr s) = S₂.Param s
  _⊎Sig_ .Signature.Arity (inl s) = S₁.Arity s
  _⊎Sig_ .Signature.Arity (inr s) = S₂.Arity s

  infixl 6 _⊎Sig_

module _ {S₁ : Signature ℓS ℓP ℓA} {S₂ : Signature ℓS' ℓP ℓA}
  {C : Category ℓC ℓC'} where
  _⊎Interp_ : Interpretation S₁ C → Interpretation S₂ C
    → Interpretation (S₁ ⊎Sig S₂) C
  (Sh₁ ⊎Interp Sh₂) .interp (inl s) = Sh₁ .interp s
  (Sh₁ ⊎Interp Sh₂) .interp (inr s) = Sh₂ .interp s

  infixl 6 _⊎Interp_

  module _ {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {Sh₁ : Interpretation S₁ C}
    {Sh₂ : Interpretation S₂ C} where
    _⊎Interpᴰ_ : Interpretationᴰ S₁ Cᴰ Sh₁ → Interpretationᴰ S₂ Cᴰ Sh₂
      → Interpretationᴰ (S₁ ⊎Sig S₂) Cᴰ (Sh₁ ⊎Interp Sh₂)
    (Sh₁ᴰ ⊎Interpᴰ Sh₂ᴰ) .interpᴰ (inl s) = Sh₁ᴰ .interpᴰ s
    (Sh₁ᴰ ⊎Interpᴰ Sh₂ᴰ) .interpᴰ (inr s) = Sh₂ᴰ .interpᴰ s

    infixl 6 _⊎Interpᴰ_
