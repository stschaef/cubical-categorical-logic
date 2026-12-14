{-# OPTIONS --lossy-unification #-}
{- Displayed inverses of roll, over any inverse of roll in the base -}
module Cubical.Categories.FunctorCode.InitialAlgebra.Unroll where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Instances.FunctorAlgebras
open import Cubical.Categories.Displayed.Limits.InitialAlgebra
open import Cubical.Categories.Displayed.Limits.InitialAlgebra.Unroll

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Decoding
open import Cubical.Categories.FunctorCode.InitialAlgebra

private
  variable
    ℓS ℓP ℓA ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ {Sig : Signature ℓS ℓP ℓA} {C : Category ℓC ℓC'}
  {Sh : Interpretation Sig C}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {Shᴰ : Interpretationᴰ Sig Cᴰ Sh}
  {dec : Decoding Sh}
  (decᴰ : Decodingᴰ Shᴰ dec) {μs : InitialAlgebras dec}
  (μsᴰ : InitialAlgebrasᴰ decᴰ μs)
  where
  Unrollsᴰ : Type _
  Unrollsᴰ = ∀ {X : Type ℓA} (F : X → Code Sig (Category.ob C) X)
    (Fᴰ : ∀ x → Codeᴰ Sig (Categoryᴰ.ob[_] Cᴰ) (F x))
    (i : isIso (PowerCategory X C) (InitialAlgebraNotation.in-alg (μs F)))
    → isIsoᴰ (PowerCategoryᴰ X Cᴰ) i
        (InitialAlgebraᴰNotation.rollᴰ (μs F) (μsᴰ F Fᴰ))

  foldUnrollsᴰ : Unrollsᴰ
  foldUnrollsᴰ F Fᴰ = roll-isIsoᴰ (μs F) (μsᴰ F Fᴰ)
