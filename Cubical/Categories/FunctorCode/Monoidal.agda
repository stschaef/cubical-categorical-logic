{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Monoidal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum
open import Cubical.Data.Unit

open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Displayed.Monoidal.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ResidualD
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Sum
import Cubical.Categories.FunctorCode.StrictlyPositive as SP
open import Cubical.Categories.FunctorCode.Tensor
open import Cubical.Categories.FunctorCode.LeftResidual
open import Cubical.Categories.FunctorCode.RightResidual

private
  variable
    ℓ ℓO ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

StrictlyPositiveSignature : (ℓ : Level) → Signature (ℓ-suc ℓ) ℓ ℓ
StrictlyPositiveSignature ℓ =
  SP.StrictlyPositiveSignature ℓ ⊎Sig TensorSignature ℓ ℓ ⊎Sig
    LeftResidualSignature ℓ ℓ
  ⊎Sig RightResidualSignature ℓ ℓ

pattern Kₛ = inl (inl (inl SP.Kₛ))
pattern ⊕ₛ Y = inl (inl (inl (SP.⊕ₛ Y)))
pattern &ₛ Y = inl (inl (inl (SP.&ₛ Y)))
pattern ⊗ₛ = inl (inl (inr tt))
pattern ⟜ₛ = inl (inr tt)
pattern ⊸ₛ = inr tt

SPF : Type ℓO → Type ℓ → Type (ℓ-max (ℓ-suc ℓ) ℓO)
SPF {ℓ = ℓ} = Code (StrictlyPositiveSignature ℓ)

module _ (M : MonoidalCategory ℓC ℓC')
  (&s : IndexedProducts (MonoidalCategory.C M) ℓ)
  (⊕s : IndexedCoproducts (MonoidalCategory.C M) ℓ)
  (⟜s : AllLeftResiduals M)
  (⊸s : AllRightResiduals M)
  where
  StrictlyPositiveInterpretation :
    Interpretation (StrictlyPositiveSignature ℓ) (MonoidalCategory.C M)
  StrictlyPositiveInterpretation =
    SP.StrictlyPositiveInterpretation &s ⊕s ⊎Interp TensorInterpretation M
    ⊎Interp LeftResidualInterpretation M ⟜s ⊎Interp RightResidualInterpretation
      M ⊸s

module _ {M : MonoidalCategory ℓC ℓC'} (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ')
  {&s : IndexedProducts (MonoidalCategory.C M) ℓ}
  {⊕s : IndexedCoproducts (MonoidalCategory.C M) ℓ}
  {⟜s : AllLeftResiduals M}
  {⊸s : AllRightResiduals M}
  (&sᴰ : IndexedProductsᴰ (MonoidalCategoryᴰ.Cᴰ Mᴰ) &s)
  (⊕sᴰ : IndexedCoproductsᴰ (MonoidalCategoryᴰ.Cᴰ Mᴰ) ⊕s)
  (⟜sᴰ : AllLeftResidualsᴰ Mᴰ ⟜s)
  (⊸sᴰ : AllRightResidualsᴰ Mᴰ ⊸s)
  where
  StrictlyPositiveInterpretationᴰ :
    Interpretationᴰ (StrictlyPositiveSignature ℓ) (MonoidalCategoryᴰ.Cᴰ Mᴰ)
      (StrictlyPositiveInterpretation M &s ⊕s ⟜s ⊸s)
  StrictlyPositiveInterpretationᴰ =
    SP.StrictlyPositiveInterpretationᴰ &sᴰ ⊕sᴰ ⊎Interpᴰ TensorInterpretationᴰ
      M Mᴰ
    ⊎Interpᴰ LeftResidualInterpretationᴰ M ⟜s Mᴰ ⟜sᴰ
    ⊎Interpᴰ RightResidualInterpretationᴰ M ⊸s Mᴰ ⊸sᴰ
