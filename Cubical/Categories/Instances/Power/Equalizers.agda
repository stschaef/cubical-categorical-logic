-- A power category has pointwise equalizers
module Cubical.Categories.Instances.Power.Equalizers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Equalizer

private
  variable
    ℓ ℓC ℓC' : Level

open UniversalElement

module _ (X : Type ℓ) {C : Category ℓC ℓC'} (eqs : Equalizers C) where
  private
    module C = Category C
    module Eq {a b} (f g : C [ a , b ]) = UniversalElementNotation (eqs f g)

  PowerEqualizers : Equalizers (PowerCategory X C)
  PowerEqualizers f g .vertex x = Eq.vertex (f x) (g x)
  PowerEqualizers f g .element .fst x = Eq.element (f x) (g x) .fst
  PowerEqualizers f g .element .snd = funExt λ x → Eq.element (f x) (g x) .snd
  PowerEqualizers {b = B} f g .universal Γ = isIsoToIsEquiv
    ( (λ (k , e) x → Eq.intro (f x) (g x) (k x , funExt⁻ e x))
    , (λ (k , e) → ΣPathPProp (λ _ → PowerCategory X C .Category.isSetHom _ _)
        (funExt λ x → cong fst
          (Eq.universalIso (f x) (g x) (Γ x) .Iso.sec (k x , funExt⁻ e x))))
    , λ h → funExt λ x →
        cong (Eq.intro (f x) (g x))
          (ΣPathPProp (λ _ → C.isSetHom _ _) refl)
        ∙ Eq.universalIso (f x) (g x) (Γ x) .Iso.ret (h x))
