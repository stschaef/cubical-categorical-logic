{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct.Functor
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Function

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedProduct.Functor
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct

private
  variable
    ℓ ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functorᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {&s : IndexedProducts C ℓ} (&sᴰ : IndexedProductsᴰ Cᴰ &s) (Y : hSet ℓ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module &ᴰ {c : ⟨ Y ⟩ → C.ob} (aᴰ : ∀ y → Cᴰ.ob[ c y ]) = &TyᴰNotation
      (&s Y c) (&sᴰ Y aᴰ)

  &Fᴰ : Functorᴰ (&F &s Y) (PowerCategoryᴰ ⟨ Y ⟩ Cᴰ) Cᴰ
  &Fᴰ .F-obᴰ aᴰ = &sᴰ Y aᴰ .fst
  &Fᴰ .F-homᴰ {xᴰ = aᴰ} {yᴰ = bᴰ} fᴰ = &ᴰ.ldaᴰ bᴰ
    (λ y → &ᴰ.appᴰ aᴰ y Cᴰ.⋆ᴰ fᴰ y)
  &Fᴰ .F-idᴰ {xᴰ = aᴰ} = Cᴰ.rectify $ Cᴰ.≡out $ &ᴰ.&extᴰ aᴰ λ y →
    &ᴰ.&βᴰ aᴰ _ y ∙ Cᴰ.⋆IdR _ ∙ sym (Cᴰ.⋆IdL _)
  &Fᴰ .F-seqᴰ {xᴰ = aᴰ} {yᴰ = bᴰ} {zᴰ = cᴰ} fᴰ gᴰ =
    Cᴰ.rectify $ Cᴰ.≡out $ &ᴰ.&extᴰ cᴰ λ y →
      &ᴰ.&βᴰ cᴰ _ y
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ sym (&ᴰ.&βᴰ bᴰ _ y) ⟩⋆⟨⟩
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨⟩⋆⟨ sym (&ᴰ.&βᴰ cᴰ _ y) ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
