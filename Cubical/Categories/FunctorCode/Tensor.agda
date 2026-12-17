{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Tensor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Empty
open import Cubical.Data.Unit

open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Monoidal.Base

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

TensorSignature : (ℓP ℓA : Level) → Signature ℓ-zero ℓP ℓA
TensorSignature ℓP ℓA .Signature.Shape = Unit
TensorSignature ℓP ℓA .Signature.Param _ = ⊥*
TensorSignature ℓP ℓA .Signature.Arity _ = Bool*

module _ (M : MonoidalCategory ℓC ℓC') where
  private
    module M = MonoidalCategory M

  TensorInterpretation : Interpretation (TensorSignature ℓP ℓA) M.C
  TensorInterpretation .interp _ _ =
    M.─⊗─ ∘F (πC _ (λ _ → M.C) true* ,F πC _ (λ _ → M.C) false*)

  module _ (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') where
    private
      module Mᴰ = MonoidalCategoryᴰ Mᴰ

    TensorInterpretationᴰ :
      Interpretationᴰ (TensorSignature ℓP ℓA) Mᴰ.Cᴰ TensorInterpretation
    TensorInterpretationᴰ .interpᴰ _ _ =
      Mᴰ.─⊗ᴰ─ ∘Fᴰ (πCᴰ _ Mᴰ.Cᴰ true* ,Fᴰ πCᴰ _ Mᴰ.Cᴰ false*)
