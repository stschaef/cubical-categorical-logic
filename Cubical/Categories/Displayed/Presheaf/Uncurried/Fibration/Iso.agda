{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration.Iso where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open isIso

module CartesianLiftIsoNotation {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ')
  {x y} {f : C [ x , y ]} (f-iso : isIso C f) {yᴰ : Categoryᴰ.ob[_] Cᴰ y}
  (f*yᴰ : CartesianLift Cᴰ f yᴰ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
  open CartesianLiftNotation Cᴰ f*yᴰ public

  σᴰ : Cᴰ [ f-iso .inv ][ yᴰ , f*yᴰ .fst ]
  σᴰ = introᴰ (Cᴰ.reind (sym (f-iso .sec)) Cᴰ.idᴰ)

  σπ : (σᴰ Cᴰ.⋆ᴰ πⱽ) Cᴰ.∫≡ Cᴰ.idᴰ
  σπ = βᴰ' _ ∙ sym (Cᴰ.reind-filler _)

  private
    cancelR : ∀ {Γ} {g g' : C [ Γ , x ]} → g C.⋆ f ≡ g' C.⋆ f → g ≡ g'
    cancelR {g = g} {g'} p =
      sym (C.⋆IdR g) ∙ cong (g C.⋆_) (sym (f-iso .ret)) ∙ sym (C.⋆Assoc g f _)
      ∙ cong (C._⋆ f-iso .inv) p ∙ C.⋆Assoc g' f _ ∙ cong (g' C.⋆_) (f-iso .ret)
      ∙ C.⋆IdR g'

  πⱽ-cancel : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {g g' : C [ Γ , x ]}
    {gᴰ : Cᴰ [ g ][ Γᴰ , f*yᴰ .fst ]} {g'ᴰ : Cᴰ [ g' ][ Γᴰ , f*yᴰ .fst ]}
    → (gᴰ Cᴰ.⋆ᴰ πⱽ) Cᴰ.∫≡ (g'ᴰ Cᴰ.⋆ᴰ πⱽ)
    → gᴰ Cᴰ.∫≡ g'ᴰ
  πⱽ-cancel p = extensionalityᴰ (cancelR (cong fst p')) p'
    where
    p' = ⋆πⱽ≡⋆ᴰπⱽ _ ∙ p ∙ sym (⋆πⱽ≡⋆ᴰπⱽ _)

  πσ : (πⱽ Cᴰ.⋆ᴰ σᴰ) Cᴰ.∫≡ Cᴰ.idᴰ
  πσ = πⱽ-cancel
    (Cᴰ.⋆Assoc _ _ _ ∙ Cᴰ.⟨⟩⋆⟨ σπ ⟩ ∙ Cᴰ.⋆IdR _ ∙ sym (Cᴰ.⋆IdL _))
