-- A power category has the pointwise initial object
module Cubical.Categories.Instances.Power.Initial where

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

module _ (X : Type ℓ) {C : Category ℓC ℓC'} (init : Initial' C) where
  private
    module 𝟘 = UniversalElementNotation init

  PowerInitial : Initial' (PowerCategory X C)
  PowerInitial .vertex _ = 𝟘.vertex
  PowerInitial .element = tt
  PowerInitial .universal Γ = isIsoToIsEquiv
    ( (λ _ x → 𝟘.intro tt)
    , (λ _ → refl)
    , λ f → funExt λ x → 𝟘.universalIso (Γ x) .Iso.ret (f x))
