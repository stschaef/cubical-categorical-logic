{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedProduct.Functor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed

private
  variable
    ℓC ℓC' ℓ : Level

open Functor

module _ {C : Category ℓC ℓC'} (&s : IndexedProducts C ℓ) (Y : hSet ℓ) where
  private
    module C = Category C
    module Π (c : ⟨ Y ⟩ → C.ob) = ΠTyNotation c (&s Y c)

  &F : Functor (PowerCategory ⟨ Y ⟩ C) C
  &F .F-ob c = Π.vertex c
  &F .F-hom {x = c} {y = c'} f = Π.lda c' (λ y → Π.app c y C.⋆ f y)
  &F .F-id {x = c} =
    cong (Π.lda c) (funExt λ y → C.⋆IdR _)
    ∙ sym (Π.Πη c C.id ∙ cong (Π.lda c) (funExt λ y → C.⋆IdL _))
  &F .F-seq {x = c} {y = c'} {z = c''} f g =
    cong (Π.lda c'') (funExt λ y →
      sym (C.⋆Assoc _ _ _)
      ∙ cong (C._⋆ g y) (sym (Π.Πβ c' _ y))
      ∙ C.⋆Assoc _ _ _
      ∙ cong (Π.lda c' (λ y → Π.app c y C.⋆ f y) C.⋆_) (sym (Π.Πβ c'' _ y))
      ∙ sym (C.⋆Assoc _ _ _))
    ∙ sym (Π.Πη c'' _)
