{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.LeftResidual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Monoidal.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ResidualD

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ

LeftResidualSignature : (ℓP ℓA : Level) → Signature ℓ-zero ℓP ℓA
LeftResidualSignature ℓP ℓA .Signature.Shape = Unit
LeftResidualSignature ℓP ℓA .Signature.Param _ = Unit*
LeftResidualSignature ℓP ℓA .Signature.Arity _ = Unit*

module _ (M : MonoidalCategory ℓC ℓC') (⟜s : AllLeftResiduals M) where
  private
    module M = MonoidalCategory M

  LeftResidualInterpretation : Interpretation (LeftResidualSignature ℓP ℓA) M.C
  LeftResidualInterpretation .interp _ p =
    ⟜Functor M ⟜s (p tt*) ∘F πC _ (λ _ → M.C) tt*

  module _ (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') (⟜sᴰ : AllLeftResidualsᴰ Mᴰ ⟜s)
    where
    private
      module Mᴰ = MonoidalCategoryᴰ Mᴰ

    LeftResidualInterpretationᴰ :
      Interpretationᴰ (LeftResidualSignature ℓP ℓA) Mᴰ.Cᴰ
        LeftResidualInterpretation
    LeftResidualInterpretationᴰ .interpᴰ _ pᴰ =
      ⟜Functorᴰ ⟜s Mᴰ ⟜sᴰ (pᴰ tt*) ∘Fᴰ πCᴰ _ Mᴰ.Cᴰ tt*
