{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Constant where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor.Constant

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

ConstantSignature : (ℓP ℓA : Level) → Signature ℓ-zero ℓP ℓA
ConstantSignature ℓP ℓA .Signature.Shape = Unit
ConstantSignature ℓP ℓA .Signature.Param _ = Unit*
ConstantSignature ℓP ℓA .Signature.Arity _ = ⊥*

module _ (C : Category ℓC ℓC') where
  ConstantInterpretation : Interpretation (ConstantSignature ℓP ℓA) C
  ConstantInterpretation .interp _ p = Constant _ C (p tt*)

  module _ (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
    ConstantInterpretationᴰ :
      Interpretationᴰ (ConstantSignature ℓP ℓA) Cᴰ ConstantInterpretation
    ConstantInterpretationᴰ .interpᴰ _ pᴰ = Constantᴰ _ Cᴰ (pᴰ tt*)
