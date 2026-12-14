{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.InitialAlgebra where


open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Instances.FunctorAlgebras
open import Cubical.Categories.Displayed.Limits.InitialAlgebra
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Decoding

private
  variable
    ℓS ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ {Sig : Signature ℓS ℓP ℓA} {C : Category ℓC ℓC'}
  {Sh : Interpretation Sig C}
  (dec : Decoding Sh)
  where
  InitialAlgebras : Type _
  InitialAlgebras = ∀ {X : Type ℓA} (F : X → Code Sig (Category.ob C) X)
    → InitialAlgebra (Decoding.ElFam dec F)

module _ {Sig : Signature ℓS ℓP ℓA} {C : Category ℓC ℓC'}
  {Sh : Interpretation Sig C}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {Shᴰ : Interpretationᴰ Sig Cᴰ Sh}
  {dec : Decoding Sh}
  (decᴰ : Decodingᴰ Shᴰ dec)
  where
  private
    module decᴰ = Decodingᴰ decᴰ

  InitialAlgebrasᴰ : InitialAlgebras dec → Type _
  InitialAlgebrasᴰ μs = ∀ {X : Type ℓA} (F : X → Code Sig (Category.ob C) X)
    (Fᴰ : ∀ x → Codeᴰ Sig (Categoryᴰ.ob[_] Cᴰ) (F x))
    → InitialAlgebraᴰ (decᴰ.ElFamᴰ F Fᴰ) (μs F)

  VerticalInitialAlgebras : InitialAlgebras dec → Type _
  VerticalInitialAlgebras μs =
    ∀ {X : Type ℓA} (F : X → Code Sig (Category.ob C) X)
    (Fᴰ : ∀ x → Codeᴰ Sig (Categoryᴰ.ob[_] Cᴰ) (F x))
    → VerticalInitialAlgebra (decᴰ.ElFamᴰ F Fᴰ) (μs F)

  VerticalInitialAlgebras→InitialAlgebrasᴰ : (lifts : isFibration Cᴰ)
    (μs : InitialAlgebras dec) → VerticalInitialAlgebras μs
    → InitialAlgebrasᴰ μs
  VerticalInitialAlgebras→InitialAlgebrasᴰ lifts μs μsⱽ {X} F Fᴰ =
    VerticalInitialAlgebra→InitialAlgebraᴰ (decᴰ.ElFamᴰ F Fᴰ)
      (isFibrationPowerᴰ X Cᴰ lifts) (μs F) (μsⱽ F Fᴰ)
