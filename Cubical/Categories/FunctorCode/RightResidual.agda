{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.FunctorCode.RightResidual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Dual
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Monoidal.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ResidualD

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.LeftResidual

private
  variable
    ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ

RightResidualSignature : (ℓP ℓA : Level) → Signature ℓ-zero ℓP ℓA
RightResidualSignature = LeftResidualSignature

module _ (M : MonoidalCategory ℓC ℓC') (⊸s : AllRightResiduals M) where
  private
    module M = MonoidalCategory M

  RightResidualInterpretation : Interpretation (RightResidualSignature ℓP ℓA)
    M.C
  RightResidualInterpretation = LeftResidualInterpretation (M ^co) (⊸s→⟜s^co ⊸s)

  module _ (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') (⊸sᴰ : AllRightResidualsᴰ Mᴰ ⊸s)
    where
    private
      module Mᴰ = MonoidalCategoryᴰ Mᴰ

    RightResidualInterpretationᴰ :
      Interpretationᴰ (RightResidualSignature ℓP ℓA) Mᴰ.Cᴰ
        RightResidualInterpretation
    RightResidualInterpretationᴰ .interpᴰ _ pᴰ =
      ⊸Functorᴰ ⊸s Mᴰ ⊸sᴰ (pᴰ tt*) ∘Fᴰ πCᴰ _ Mᴰ.Cᴰ tt*
