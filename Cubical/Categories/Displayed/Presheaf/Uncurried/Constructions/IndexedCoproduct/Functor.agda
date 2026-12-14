{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct.Functor
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Function

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Limits.IndexedCoproduct.Functor
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct

private
  variable
    ℓ ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functorᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {⊕s : IndexedCoproducts C ℓ} (⊕sᴰ : IndexedCoproductsᴰ Cᴰ ⊕s) (Y : hSet ℓ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module ⊕ᴰ {c : ⟨ Y ⟩ → C.ob} (aᴰ : ∀ y → Cᴰ.ob[ c y ]) = ⊕TyᴰNotation
      (⊕s Y c) (⊕sᴰ Y aᴰ)

  ⊕Fᴰ : Functorᴰ (⊕F ⊕s Y) (PowerCategoryᴰ ⟨ Y ⟩ Cᴰ) Cᴰ
  ⊕Fᴰ .F-obᴰ aᴰ = ⊕sᴰ Y aᴰ .fst
  ⊕Fᴰ .F-homᴰ {xᴰ = aᴰ} {yᴰ = bᴰ} fᴰ = ⊕ᴰ.caseᴰ aᴰ
    (λ y → fᴰ y Cᴰ.⋆ᴰ ⊕ᴰ.injᴰ bᴰ y)
  ⊕Fᴰ .F-idᴰ {xᴰ = aᴰ} = Cᴰ.rectify $ Cᴰ.≡out $ ⊕ᴰ.⊕extᴰ aᴰ λ y →
    ⊕ᴰ.⊕βᴰ aᴰ _ y ∙ Cᴰ.⋆IdL _ ∙ sym (Cᴰ.⋆IdR _)
  ⊕Fᴰ .F-seqᴰ {xᴰ = aᴰ} {yᴰ = bᴰ} {zᴰ = cᴰ} fᴰ gᴰ =
    Cᴰ.rectify $ Cᴰ.≡out $ ⊕ᴰ.⊕extᴰ aᴰ λ y →
      ⊕ᴰ.⊕βᴰ aᴰ _ y
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨⟩⋆⟨ sym (⊕ᴰ.⊕βᴰ bᴰ _ y) ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ sym (⊕ᴰ.⊕βᴰ aᴰ _ y) ⟩⋆⟨⟩
      ∙ Cᴰ.⋆Assoc _ _ _
