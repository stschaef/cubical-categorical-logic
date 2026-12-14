{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.IndexedProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Empty

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedProduct.Functor
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct.Functor

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

IndexedProductSignature : (ℓP ℓA : Level) → Signature (ℓ-suc ℓA) ℓP ℓA
IndexedProductSignature ℓP ℓA .Signature.Shape = hSet ℓA
IndexedProductSignature ℓP ℓA .Signature.Param _ = ⊥*
IndexedProductSignature ℓP ℓA .Signature.Arity Y = ⟨ Y ⟩

module _ {C : Category ℓC ℓC'} (&s : IndexedProducts C ℓA) where
  IndexedProductInterpretation : Interpretation (IndexedProductSignature ℓP ℓA)
    C
  IndexedProductInterpretation .interp Y _ = &F &s Y

  module _ {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} (&sᴰ : IndexedProductsᴰ Cᴰ &s) where
    IndexedProductInterpretationᴰ :
      Interpretationᴰ (IndexedProductSignature ℓP ℓA) Cᴰ
        IndexedProductInterpretation
    IndexedProductInterpretationᴰ .interpᴰ Y _ = &Fᴰ &sᴰ Y
