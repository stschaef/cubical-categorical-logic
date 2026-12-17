-- A power category has the pointwise terminal object
module Cubical.Categories.Instances.Power.Terminal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Terminal.More

private
  variable
    ℓ ℓC ℓC' : Level

open UniversalElement

module _ (X : Type ℓ) {C : Category ℓC ℓC'} (term : Terminal' C) where
  private
    module 𝟙 = UniversalElementNotation term

  PowerTerminal : Terminal' (PowerCategory X C)
  PowerTerminal .vertex _ = 𝟙.vertex
  PowerTerminal .element = tt
  PowerTerminal .universal Γ = isIsoToIsEquiv
    ( (λ _ x → 𝟙.intro tt)
    , (λ _ → refl)
    , λ f → funExt λ x → 𝟙.universalIso (Γ x) .Iso.ret (f x))
