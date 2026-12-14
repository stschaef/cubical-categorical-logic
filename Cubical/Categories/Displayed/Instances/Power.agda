{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Power where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration

private
  variable
    ℓ ℓC ℓC' ℓCᴰ ℓCᴰ' ℓD ℓD' ℓDᴰ ℓDᴰ' : Level

open Categoryᴰ
open Functorᴰ
open PshHom
open PshIso

module _ (X : Type ℓ) {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module Cᴰ = Categoryᴰ Cᴰ

  PowerCategoryᴰ : Categoryᴰ (PowerCategory X C) (ℓ-max ℓ ℓCᴰ) (ℓ-max ℓ ℓCᴰ')
  PowerCategoryᴰ .ob[_] c = ∀ x → Cᴰ.ob[ c x ]
  PowerCategoryᴰ .Hom[_][_,_] f cᴰ c'ᴰ = ∀ x → Cᴰ [ f x ][ cᴰ x , c'ᴰ x ]
  PowerCategoryᴰ .idᴰ x = Cᴰ.idᴰ
  PowerCategoryᴰ ._⋆ᴰ_ fᴰ gᴰ x = fᴰ x Cᴰ.⋆ᴰ gᴰ x
  PowerCategoryᴰ .⋆IdLᴰ fᴰ i x = Cᴰ.⋆IdLᴰ (fᴰ x) i
  PowerCategoryᴰ .⋆IdRᴰ fᴰ i x = Cᴰ.⋆IdRᴰ (fᴰ x) i
  PowerCategoryᴰ .⋆Assocᴰ fᴰ gᴰ hᴰ i x = Cᴰ.⋆Assocᴰ (fᴰ x) (gᴰ x) (hᴰ x) i
  PowerCategoryᴰ .isSetHomᴰ = isSetΠ λ _ → Cᴰ.isSetHomᴰ

  private
    module PCᴰ = Fibers PowerCategoryᴰ
    module Cᴰ' = Fibers Cᴰ

  PowerCategoryᴰ-∫≡ : ∀ {c c'} {f g : PowerCategory X C [ c , c' ]}
    {cᴰ : PCᴰ.ob[ c ]} {c'ᴰ : PCᴰ.ob[ c' ]}
    {fᴰ : PCᴰ.Hom[ f ][ cᴰ , c'ᴰ ]} {gᴰ : PCᴰ.Hom[ g ][ cᴰ , c'ᴰ ]}
    → (∀ x → fᴰ x Cᴰ'.∫≡ gᴰ x)
    → fᴰ PCᴰ.∫≡ gᴰ
  PowerCategoryᴰ-∫≡ e i .fst x = e x i .fst
  PowerCategoryᴰ-∫≡ e i .snd x = e x i .snd

  πCᴰ : (x : X) → Functorᴰ (πC X (λ _ → C) x) PowerCategoryᴰ Cᴰ
  πCᴰ x .F-obᴰ cᴰ = cᴰ x
  πCᴰ x .F-homᴰ fᴰ = fᴰ x
  πCᴰ x .F-idᴰ = refl
  πCᴰ x .F-seqᴰ _ _ = refl

  module _ {D : Category ℓD ℓD'} {Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ'}
    {Fs : X → Functor D C} (Fsᴰ : ∀ x → Functorᴰ (Fs x) Dᴰ Cᴰ)
    where
    Π-introᴰ : Functorᴰ (Π-intro X (λ _ → C) Fs) Dᴰ PowerCategoryᴰ
    Π-introᴰ .F-obᴰ dᴰ x = Fsᴰ x .F-obᴰ dᴰ
    Π-introᴰ .F-homᴰ fᴰ x = Fsᴰ x .F-homᴰ fᴰ
    Π-introᴰ .F-idᴰ i x = Fsᴰ x .F-idᴰ i
    Π-introᴰ .F-seqᴰ fᴰ gᴰ i x = Fsᴰ x .F-seqᴰ fᴰ gᴰ i

  isFibrationPowerᴰ : isFibration Cᴰ → isFibration PowerCategoryᴰ
  isFibrationPowerᴰ lifts cᴰ d f .fst x = lifts (cᴰ x) (d x) (f x) .fst
  isFibrationPowerᴰ lifts cᴰ d f .snd = Isos→PshIso
    (λ (Γ , Γᴰ , g) → iso
      (λ gᴰ x → L._⋆πⱽ x (gᴰ x))
      (λ gfᴰ x → L.introᴰ x (gfᴰ x))
      (λ gfᴰ → funExt λ x → Cᴰ'.rectify $ Cᴰ'.≡out $ L.βᴰ x (gfᴰ x))
      (λ gᴰ → funExt λ x → Cᴰ'.rectify $ Cᴰ'.≡out $ sym $ L.ηᴰ x (gᴰ x)))
    λ _ _ _ _ → funExt λ x →
      Cᴰ'.rectify $ Cᴰ'.≡out $
        L.⟨_⟩⋆πⱽ x (at x (sym (PCᴰ.reind-filler _)))
        ∙ L.⋆πⱽ-natural x
        ∙ at x (PCᴰ.reind-filler _)
    where
    module L (x : X) = CartesianLiftNotation Cᴰ (lifts (cᴰ x) (d x) (f x))

    at : ∀ (x : X) {c c'} {f g : PowerCategory X C [ c , c' ]}
      {cᴰ : PCᴰ.ob[ c ]} {c'ᴰ : PCᴰ.ob[ c' ]}
      {fᴰ : PCᴰ.Hom[ f ][ cᴰ , c'ᴰ ]} {gᴰ : PCᴰ.Hom[ g ][ cᴰ , c'ᴰ ]}
      → fᴰ PCᴰ.∫≡ gᴰ → fᴰ x Cᴰ'.∫≡ gᴰ x
    at x e = cong (λ h → h .fst x , h .snd x) e
