{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.Decoding where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Instances.Power

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓS ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ {Sig : Signature ℓS ℓP ℓA} {C : Category ℓC ℓC'}
  (Sh : Interpretation Sig C) where
  open Signature Sig
  private
    module C = Category C
    Pow : Type ℓA → Category _ _
    Pow X = PowerCategory X C

  record Decoding : Type (ℓ-max (ℓ-max (ℓ-suc ℓA) (ℓ-max ℓS ℓP)) (ℓ-max ℓC ℓC'))
    where
    no-eta-equality
    field
      El : ∀ {X : Type ℓA} → Code Sig C.ob X → Functor (Pow X) C
      El-Var : ∀ {X : Type ℓA} (x : X) → NatIso (El (Var x)) (πC X (λ _ → C) x)
      El-node : ∀ {X : Type ℓA} s p (F : Arity s → Code Sig C.ob X)
        → NatIso (El (node s p F))
          (Sh .interp s p ∘F Π-intro (Arity s) (λ _ → C) (λ a → El (F a)))

    ElFam : ∀ {X : Type ℓA} → (X → Code Sig C.ob X) → Functor (Pow X) (Pow X)
    ElFam F = Π-intro _ (λ _ → C) (λ x → El (F x))

  open Decoding

  strictDecoding : Decoding
  strictDecoding .El = el Sig Sh
  strictDecoding .El-Var x = idNatIso _
  strictDecoding .El-node s p F = idNatIso _

module _ {Sig : Signature ℓS ℓP ℓA} {C : Category ℓC ℓC'}
  {Sh : Interpretation Sig C}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} (Shᴰ : Interpretationᴰ Sig Cᴰ Sh)
    (dec : Decoding Sh)
  where
  open Signature Sig
  private
    module C = Category C
    module Cᴰ = Categoryᴰ Cᴰ
    module dec = Decoding dec
    Powᴰ : (X : Type ℓA) → Categoryᴰ (PowerCategory X C) _ _
    Powᴰ X = PowerCategoryᴰ X Cᴰ

  record Decodingᴰ : Type
    (ℓ-max (ℓ-max (ℓ-max (ℓ-suc ℓA) (ℓ-max ℓS ℓP)) (ℓ-max ℓC ℓC'))
                                 (ℓ-max ℓCᴰ ℓCᴰ')) where
    no-eta-equality
    field
      Elᴰ : ∀ {X : Type ℓA} (F : Code Sig C.ob X) → Codeᴰ Sig Cᴰ.ob[_] F
        → Functorᴰ (dec.El F) (Powᴰ X) Cᴰ
      El-Varᴰ : ∀ {X : Type ℓA} (x : X)
        → NatIsoᴰ (dec.El-Var x) (Elᴰ (Var x) tt*) (πCᴰ X Cᴰ x)
      El-nodeᴰ : ∀ {X : Type ℓA} s {p} (F : Arity s → Code Sig C.ob X)
        (pᴰ : ∀ i → Cᴰ.ob[ p i ]) (Fᴰ : ∀ a → Codeᴰ Sig Cᴰ.ob[_] (F a))
        → NatIsoᴰ (dec.El-node s p F) (Elᴰ (node s p F) (pᴰ , Fᴰ))
            (Shᴰ .interpᴰ s pᴰ ∘Fᴰ Π-introᴰ (Arity s) Cᴰ
              (λ a → Elᴰ (F a) (Fᴰ a)))

    ElFamᴰ : ∀ {X : Type ℓA} (F : X → Code Sig C.ob X)
      → (∀ x → Codeᴰ Sig Cᴰ.ob[_] (F x))
      → Functorᴰ (dec.ElFam F) (Powᴰ X) (Powᴰ X)
    ElFamᴰ F Fᴰ = Π-introᴰ _ Cᴰ (λ x → Elᴰ (F x) (Fᴰ x))
