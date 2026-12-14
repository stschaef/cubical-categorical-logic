{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.StrictlyPositive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Sum
open import Cubical.Categories.FunctorCode.Constant
open import Cubical.Categories.FunctorCode.IndexedCoproduct
open import Cubical.Categories.FunctorCode.IndexedProduct

private
  variable
    ℓ ℓO ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

StrictlyPositiveSignature : (ℓ : Level) → Signature (ℓ-suc ℓ) ℓ ℓ
StrictlyPositiveSignature ℓ =
  ConstantSignature ℓ ℓ ⊎Sig IndexedCoproductSignature ℓ ℓ
  ⊎Sig IndexedProductSignature ℓ ℓ

pattern Kₛ = inl (inl tt)
pattern ⊕ₛ Y = inl (inr Y)
pattern &ₛ Y = inr Y

SPF : Type ℓO → Type ℓ → Type (ℓ-max (ℓ-suc ℓ) ℓO)
SPF {ℓ = ℓ} = Code (StrictlyPositiveSignature ℓ)

module _ {C : Category ℓC ℓC'}
  (&s : IndexedProducts C ℓ)
  (⊕s : IndexedCoproducts C ℓ)
  where
  StrictlyPositiveInterpretation :
    Interpretation (StrictlyPositiveSignature ℓ) C
  StrictlyPositiveInterpretation =
    ConstantInterpretation C
    ⊎Interp IndexedCoproductInterpretation ⊕s
    ⊎Interp IndexedProductInterpretation &s

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {&s : IndexedProducts C ℓ}
  {⊕s : IndexedCoproducts C ℓ}
  (&sᴰ : IndexedProductsᴰ Cᴰ &s)
  (⊕sᴰ : IndexedCoproductsᴰ Cᴰ ⊕s)
  where
  StrictlyPositiveInterpretationᴰ :
    Interpretationᴰ (StrictlyPositiveSignature ℓ) Cᴰ
      (StrictlyPositiveInterpretation &s ⊕s)
  StrictlyPositiveInterpretationᴰ =
    ConstantInterpretationᴰ C Cᴰ
    ⊎Interpᴰ IndexedCoproductInterpretationᴰ ⊕s ⊕sᴰ
    ⊎Interpᴰ IndexedProductInterpretationᴰ &s &sᴰ
