{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedCoproduct.Distributive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.HSet.Pi using (ΠSet)

open import Cubical.Categories.Category
open import Cubical.Categories.Isomorphism
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedCoproduct.Base

private
  variable
    ℓC ℓC' ℓ : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} (&s : IndexedProducts C ℓ)
  (⊕s : IndexedCoproducts C ℓ) where
  private
    module C = Category C
    module & (X : hSet ℓ) (c : ⟨ X ⟩ → C.ob) = ΠTyNotation c (&s X c)
    module ⊕ (X : hSet ℓ) (c : ⟨ X ⟩ → C.ob) = ⊕TyNotation c (⊕s X c)

  module _ (X : hSet ℓ) (Y : ⟨ X ⟩ → hSet ℓ) (A : ∀ x → ⟨ Y x ⟩ → C.ob) where
    private
      choose : (∀ x → ⟨ Y x ⟩) → C.ob
      choose f = &s X (λ x → A x (f x)) .vertex

      sumAt : ⟨ X ⟩ → C.ob
      sumAt x = ⊕s (Y x) (A x) .vertex

    distributeΠ : C [ ⊕s (ΠSet X Y) choose .vertex , &s X sumAt .vertex ]
    distributeΠ = ⊕.case (ΠSet X Y) choose λ f →
      &.lda X sumAt λ x →
        &.app X (λ x → A x (f x)) x C.⋆ ⊕.inj (Y x) (A x) (f x)

  Distributive : Type _
  Distributive = ∀ (X : hSet ℓ) (Y : ⟨ X ⟩ → hSet ℓ) (A : ∀ x → ⟨ Y x ⟩ → C.ob)
    → isIso C (distributeΠ X Y A)
