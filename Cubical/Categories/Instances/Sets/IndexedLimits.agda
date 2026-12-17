{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Sets.IndexedLimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.Properties using (IxProductsSET)
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Presheaf.Representable

private
  variable
    ℓ ℓ' : Level

open UniversalElement

EqualizersSET : Equalizers (SET ℓ)
EqualizersSET {a = a} {b = b} f g .vertex =
  (Σ[ x ∈ ⟨ a ⟩ ] f x ≡ g x) , isSetΣ (a .snd) λ _ → isProp→isSet (b .snd _ _)
EqualizersSET f g .element = fst , funExt snd
EqualizersSET {a = a} {b = b} f g .universal Γ = isIsoToIsEquiv
  ( (λ (h , e) γ → h γ , funExt⁻ e γ)
  , (λ _ → ΣPathPProp (λ _ → isSetΠ (λ _ → b .snd) _ _) refl)
  , (λ h → funExt λ γ → ΣPathPProp (λ _ → b .snd _ _) refl))

IndexedProductsSET : IndexedProducts (SET (ℓ-max ℓ ℓ')) ℓ
IndexedProductsSET X = IxProductsSET ⟨ X ⟩

IndexedCoproductsSET : IndexedCoproducts (SET (ℓ-max ℓ ℓ')) ℓ
IndexedCoproductsSET X c .vertex =
  (Σ[ x ∈ ⟨ X ⟩ ] ⟨ c x ⟩) , isSetΣ (X .snd) λ x → c x .snd
IndexedCoproductsSET X c .element x e = x , e
IndexedCoproductsSET X c .universal Γ = isIsoToIsEquiv
  ((λ h z → h (z .fst) (z .snd)) , (λ _ → refl) , (λ _ → refl))
