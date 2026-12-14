{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedCoproduct.Functor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Limits.IndexedCoproduct.Base

private
  variable
    ℓC ℓC' ℓ : Level

open Functor

module _ {C : Category ℓC ℓC'} (⊕s : IndexedCoproducts C ℓ) (Y : hSet ℓ) where
  private
    module C = Category C
    module ⊕c (c : ⟨ Y ⟩ → C.ob) = ⊕TyNotation c (⊕s Y c)

  ⊕F : Functor (PowerCategory ⟨ Y ⟩ C) C
  ⊕F .F-ob c = ⊕c.vert c
  ⊕F .F-hom {x = c} {y = c'} f = ⊕c.case c (λ y → f y C.⋆ ⊕c.inj c' y)
  ⊕F .F-id {x = c} =
    cong (⊕c.case c) (funExt λ y → C.⋆IdL _)
    ∙ sym (⊕c.⊕η c C.id ∙ cong (⊕c.case c) (funExt λ y → C.⋆IdR _))
  ⊕F .F-seq {x = c} {y = c'} {z = c''} f g =
    cong (⊕c.case c) (funExt λ y →
      C.⋆Assoc _ _ _
      ∙ cong (f y C.⋆_) (sym (⊕c.⊕β c' _ y))
      ∙ sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ ⊕c.case c' (λ y → g y C.⋆ ⊕c.inj c'' y)) (sym (⊕c.⊕β c _ y))
      ∙ C.⋆Assoc _ _ _)
    ∙ sym (⊕c.⊕η c _)
