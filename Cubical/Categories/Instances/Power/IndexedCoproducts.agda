-- A power category has pointwise set-indexed coproducts
module Cubical.Categories.Instances.Power.IndexedCoproducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.IndexedCoproduct.Base

private
  variable
    ℓ ℓC ℓC' : Level

open UniversalElement

module _ (X : Type ℓ) {C : Category ℓC ℓC'} {ℓY} (⊕s : IndexedCoproducts C ℓY) where
  private
    module ⊕ Y c = UniversalElementNotation (⊕s Y c)

  PowerIndexedCoproducts : IndexedCoproducts (PowerCategory X C) ℓY
  PowerIndexedCoproducts Y c .vertex x = ⊕.vertex Y (λ y → c y x)
  PowerIndexedCoproducts Y c .element y x = ⊕.element Y (λ y → c y x) y
  PowerIndexedCoproducts Y c .universal Γ = isIsoToIsEquiv
    ( (λ f x → ⊕.intro Y (λ y → c y x) (λ y → f y x))
    , (λ f → funExt λ y → funExt λ x →
        funExt⁻ (⊕.universalIso Y (λ y → c y x) (Γ x) .Iso.sec (λ y → f y x)) y)
    , λ h → funExt λ x → ⊕.universalIso Y (λ y → c y x) (Γ x) .Iso.ret (h x))
