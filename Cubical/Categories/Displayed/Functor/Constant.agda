{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Functor.Constant where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functors.Constant
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

open Functorᴰ

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') (Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ')
  {d : D .Category.ob} (dᴰ : Categoryᴰ.ob[_] Dᴰ d)
  where
  private
    module Dᴰ = Categoryᴰ Dᴰ

  Constantᴰ : Functorᴰ (Constant C D d) Cᴰ Dᴰ
  Constantᴰ .F-obᴰ _ = dᴰ
  Constantᴰ .F-homᴰ _ = Dᴰ.idᴰ
  Constantᴰ .F-idᴰ = refl
  Constantᴰ .F-seqᴰ _ _ = symP (Dᴰ.⋆IdRᴰ Dᴰ.idᴰ)
