{-# OPTIONS --lossy-unification #-}
-- Limits and colimits in PROP, as universal elements in a thin category
module Cubical.Categories.Instances.Props.Limits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥*)
open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.HLevels
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Instances.Props
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Exponentials.Small

private
  variable
    ℓ ℓC ℓC' ℓP : Level

open UniversalElement

module _ {C : Category ℓC ℓC'} (thin : hasPropHoms C) {P : Presheaf C ℓP}
  (isPropP : ∀ c → isProp ⟨ P ⟅ c ⟆ ⟩) where
  thinUE : (v : C .Category.ob) (e : ⟨ P ⟅ v ⟆ ⟩)
    → (∀ Γ → ⟨ P ⟅ Γ ⟆ ⟩ → C [ Γ , v ]) → UniversalElement C P
  thinUE v e intro .vertex = v
  thinUE v e intro .element = e
  thinUE v e intro .universal Γ = isIsoToIsEquiv
    (intro Γ , (λ _ → isPropP Γ _ _) , λ _ → thin _ _)

TerminalPROP : Terminal' (PROP ℓ)
TerminalPROP = thinUE hasPropHomsPROP (λ _ → isPropUnit) (Unit* , isPropUnit*) tt
  λ _ _ _ → tt*

InitialPROP : Initial' (PROP ℓ)
InitialPROP = thinUE (λ {x} {y} → hasPropHomsPROP {x = y} {y = x})
  (λ _ → isPropUnit) (⊥* , λ ()) tt λ _ _ ()

BinProductsPROP : BinProducts (PROP ℓ)
BinProductsPROP (A , B) = thinUE hasPropHomsPROP
  (λ Γ → isProp× (hasPropHomsPROP {x = Γ} {y = A}) (hasPropHomsPROP {x = Γ} {y = B}))
  ((⟨ A ⟩ × ⟨ B ⟩) , isProp× (A .snd) (B .snd)) (fst , snd)
  λ _ (f , g) γ → f γ , g γ

ExponentialsPROP : AllExponentiable (PROP ℓ) BinProductsPROP
ExponentialsPROP A B = thinUE hasPropHomsPROP
  (λ Γ → hasPropHomsPROP {x = BinProductsPROP (Γ , A) .vertex} {y = B})
  ((⟨ A ⟩ → ⟨ B ⟩) , isProp→ (B .snd)) (λ (f , a) → f a)
  λ _ h γ a → h (γ , a)

EqualizersPROP : Equalizers (PROP ℓ)
EqualizersPROP {a = A} {b = B} f g = thinUE hasPropHomsPROP
  (λ Γ → isPropΣ (hasPropHomsPROP {x = Γ} {y = A})
    λ _ → isProp→isSet (hasPropHomsPROP {x = Γ} {y = B}) _ _)
  A ((λ x → x) , hasPropHomsPROP {x = A} {y = B} _ _) λ _ (p , _) → p

IndexedProductsPROP : IndexedProducts (PROP (ℓ-max ℓ ℓP)) ℓ
IndexedProductsPROP Y c = thinUE hasPropHomsPROP
  (λ Γ → isPropΠ λ y → hasPropHomsPROP {x = Γ} {y = c y})
  ((∀ y → ⟨ c y ⟩) , isPropΠ λ y → c y .snd) (λ y t → t y)
  λ _ h γ y → h y γ

IndexedCoproductsPROP : IndexedCoproducts (PROP (ℓ-max ℓ ℓP)) ℓ
IndexedCoproductsPROP Y c = thinUE (λ {x} {y} → hasPropHomsPROP {x = y} {y = x})
  (λ Γ → isPropΠ λ y → hasPropHomsPROP {x = c y} {y = Γ})
  (∥ Σ[ y ∈ ⟨ Y ⟩ ] ⟨ c y ⟩ ∥₁ , squash₁) (λ y t → ∣ y , t ∣₁)
  λ Γ h → PT.rec (Γ .snd) λ (y , t) → h y t
