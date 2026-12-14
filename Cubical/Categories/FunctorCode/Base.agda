{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

private
  variable
    ℓS ℓP ℓA ℓO ℓO' ℓOᴰ : Level

record Signature (ℓS ℓP ℓA : Level) : Type (ℓ-suc (ℓ-max ℓS (ℓ-max ℓP ℓA)))
  where
  no-eta-equality
  field
    Shape : Type ℓS
    Param : Shape → Type ℓP
    Arity : Shape → Type ℓA

module _ (Sig : Signature ℓS ℓP ℓA) where
  open Signature Sig

  data Code (Ob : Type ℓO) (X : Type ℓA) : Type
    (ℓ-max (ℓ-max ℓS ℓP) (ℓ-max ℓA ℓO)) where
    Var : X → Code Ob X
    node : (s : Shape) → (Param s → Ob) → (Arity s → Code Ob X) → Code Ob X

  module _ {Ob : Type ℓO} (Obᴰ : Ob → Type ℓOᴰ) {X : Type ℓA} where
    Codeᴰ : Code Ob X → Type (ℓ-max (ℓ-max ℓP ℓA) ℓOᴰ)
    Codeᴰ (Var x) = Unit*
    Codeᴰ (node s p F) = (∀ i → Obᴰ (p i)) × (∀ a → Codeᴰ (F a))

module _ {Sig : Signature ℓS ℓP ℓA} {Ob : Type ℓO} {Ob' : Type ℓO'}
  {X : Type ℓA} where
  replaceParams : (F : Code Sig Ob X) → Codeᴰ Sig (λ _ → Ob') F → Code Sig Ob' X
  replaceParams (Var x) _ = Var x
  replaceParams (node s p F) (p' , F') = node s p'
    (λ a → replaceParams (F a) (F' a))
