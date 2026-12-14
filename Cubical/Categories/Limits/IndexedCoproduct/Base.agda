{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedCoproduct.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed

private
  variable
    ℓC ℓC' ℓ : Level

module _ (C : Category ℓC ℓC') where
  ⊕Ty : {X : Type ℓ} → (X → C .Category.ob) → Type _
  ⊕Ty = ΠTy (C ^op)

  IndexedCoproducts : (ℓ : Level) → Type _
  IndexedCoproducts = IndexedProducts (C ^op)

module ⊕TyNotation {C : Category ℓC ℓC'} {X : Type ℓ} c⟨x⟩
  (Σc : ⊕Ty C {X = X} c⟨x⟩) where
  private
    module C = Category C
    module Σc = ΠTyNotation {C = C ^op} c⟨x⟩ Σc

  vert : C.ob
  vert = Σc.vertex

  inj : ∀ x → C [ c⟨x⟩ x , vert ]
  inj = Σc.app

  case : ∀ {Γ} → (∀ x → C [ c⟨x⟩ x , Γ ]) → C [ vert , Γ ]
  case = Σc.lda

  ⊕β : ∀ {Γ} (f : ∀ x → C [ c⟨x⟩ x , Γ ]) → ∀ x → inj x C.⋆ case f ≡ f x
  ⊕β = Σc.Πβ

  ⊕η : ∀ {Γ} (f : C [ vert , Γ ]) → f ≡ case (λ x → inj x C.⋆ f)
  ⊕η = Σc.Πη

module IndexedCoproductsNotation {C : Category ℓC ℓC'} {ℓ}
  (⊕s : IndexedCoproducts C ℓ) where
  ⊕ : (X : hSet ℓ) → (⟨ X ⟩ → C .Category.ob) → C .Category.ob
  ⊕ X c = ⊕s X c .UniversalElement.vertex

  module _ (X : hSet ℓ) {c : ⟨ X ⟩ → C .Category.ob} where
    open ⊕TyNotation c (⊕s X c) hiding (vert) public
