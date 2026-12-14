{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.IndexedCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Empty

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Limits.IndexedCoproduct.Functor
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct.Functor

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

IndexedCoproductSignature : (ℓP ℓA : Level) → Signature (ℓ-suc ℓA) ℓP ℓA
IndexedCoproductSignature ℓP ℓA .Signature.Shape = hSet ℓA
IndexedCoproductSignature ℓP ℓA .Signature.Param _ = ⊥*
IndexedCoproductSignature ℓP ℓA .Signature.Arity Y = ⟨ Y ⟩

module _ {C : Category ℓC ℓC'} (⊕s : IndexedCoproducts C ℓA) where
  IndexedCoproductInterpretation : Interpretation
    (IndexedCoproductSignature ℓP ℓA) C
  IndexedCoproductInterpretation .interp Y _ = ⊕F ⊕s Y

  module _ {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} (⊕sᴰ : IndexedCoproductsᴰ Cᴰ ⊕s) where
    IndexedCoproductInterpretationᴰ :
      Interpretationᴰ (IndexedCoproductSignature ℓP ℓA) Cᴰ
        IndexedCoproductInterpretation
    IndexedCoproductInterpretationᴰ .interpᴰ Y _ = ⊕Fᴰ ⊕sᴰ Y
