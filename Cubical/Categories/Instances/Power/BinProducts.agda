-- A power category has pointwise binary products
module Cubical.Categories.Instances.Power.BinProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.BinProduct.More

private
  variable
    ℓ ℓC ℓC' : Level

open UniversalElement

module _ (X : Type ℓ) {C : Category ℓC ℓC'} (bp : BinProducts C) where
  private
    module C = Category C
    module × (a b : C.ob) = UniversalElementNotation (bp (a , b))

  PowerBinProducts : BinProducts (PowerCategory X C)
  PowerBinProducts (A , B) .vertex x = ×.vertex (A x) (B x)
  PowerBinProducts (A , B) .element .fst x = ×.element (A x) (B x) .fst
  PowerBinProducts (A , B) .element .snd x = ×.element (A x) (B x) .snd
  PowerBinProducts (A , B) .universal Γ = isIsoToIsEquiv
    ( (λ (f , g) x → ×.intro (A x) (B x) (f x , g x))
    , (λ (f , g) → ΣPathP
        ( funExt (λ x → cong fst (×.universalIso (A x) (B x) (Γ x) .Iso.sec (f x , g x)))
        , funExt (λ x → cong snd (×.universalIso (A x) (B x) (Γ x) .Iso.sec (f x , g x)))))
    , λ h → funExt λ x → ×.universalIso (A x) (B x) (Γ x) .Iso.ret (h x))
