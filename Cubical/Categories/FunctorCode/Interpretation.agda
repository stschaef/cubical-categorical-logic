{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Interpretation where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power

open import Cubical.Categories.FunctorCode.Base

private
  variable
    ℓS ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ (Sig : Signature ℓS ℓP ℓA) where
  open Signature Sig

  record Interpretation (C : Category ℓC ℓC') : Type
    (ℓ-max (ℓ-max ℓS ℓP) (ℓ-max (ℓ-max ℓA ℓC) ℓC')) where
    field
      interp : ∀ s → (Param s → Category.ob C)
        → Functor (PowerCategory (Arity s) C) C

  open Interpretation public

  record Interpretationᴰ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
    (Sh : Interpretation C)
    : Type (ℓ-max (ℓ-max (ℓ-max ℓS ℓP) (ℓ-max (ℓ-max ℓA ℓC) ℓC'))
        (ℓ-max ℓCᴰ ℓCᴰ')) where
    field
      interpᴰ : ∀ s {p} → (∀ i → Categoryᴰ.ob[_] Cᴰ (p i))
        → Functorᴰ (Sh .interp s p) (PowerCategoryᴰ (Arity s) Cᴰ) Cᴰ

  open Interpretationᴰ public

  module _ {C : Category ℓC ℓC'} (Sh : Interpretation C) where
    private
      module C = Category C

    el : ∀ {X : Type ℓA} → Code Sig C.ob X → Functor (PowerCategory X C) C
    el (Var x) = πC _ (λ _ → C) x
    el (node s p F) = Sh .interp s p ∘F Π-intro _ (λ _ → C) (λ a → el (F a))

    module _ {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} (Shᴰ : Interpretationᴰ Cᴰ Sh) where
      elᴰ : ∀ {X : Type ℓA} (F : Code Sig C.ob X)
        → Codeᴰ Sig (Categoryᴰ.ob[_] Cᴰ) F
        → Functorᴰ (el F) (PowerCategoryᴰ X Cᴰ) Cᴰ
      elᴰ (Var x) _ = πCᴰ _ Cᴰ x
      elᴰ (node s p F) (pᴰ , Fᴰ) =
        Shᴰ .interpᴰ s pᴰ ∘Fᴰ Π-introᴰ _ Cᴰ (λ a → elᴰ (F a) (Fᴰ a))
