-- A power category has pointwise exponentials
module Cubical.Categories.Instances.Power.Exponentials where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Exponentials.Small

open import Cubical.Categories.Instances.Power.BinProducts

private
  variable
    ℓ ℓC ℓC' : Level

open UniversalElement

module _ (X : Type ℓ) {C : Category ℓC ℓC'} {bp : BinProducts C}
  (exps : AllExponentiable C bp) where
  private
    module ⇒ a b = UniversalElementNotation (exps a b)

  PowerExponentials : AllExponentiable (PowerCategory X C) (PowerBinProducts X bp)
  PowerExponentials A B .vertex x = ⇒.vertex (A x) (B x)
  PowerExponentials A B .element x = ⇒.element (A x) (B x)
  PowerExponentials A B .universal Γ = isIsoToIsEquiv
    ( (λ k x → ⇒.intro (A x) (B x) (k x))
    , (λ k → funExt λ x → ⇒.universalIso (A x) (B x) (Γ x) .Iso.sec (k x))
    , λ h → funExt λ x → ⇒.universalIso (A x) (B x) (Γ x) .Iso.ret (h x))
