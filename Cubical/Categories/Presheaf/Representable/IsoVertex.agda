{-# OPTIONS --lossy-unification #-}
-- A universal element restricted along an isomorphism of vertices is universal
module Cubical.Categories.Presheaf.Representable.IsoVertex where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More

private
  variable
    ℓC ℓC' ℓP : Level

open isIso

module _ {C : Category ℓC ℓC'} (P : Presheaf C ℓP) where
  private
    module C = Category C
    module P = PresheafNotation P

  isUniversal-isoVertex : ∀ {v v'} {e : P.p[ v ]} → isUniversal C P v e
    → (f : CatIso C v' v) → isUniversal C P v' (f .fst P.⋆ e)
  isUniversal-isoVertex {v} {v'} {e} univ f = isPshIso→isUniversal P λ A →
    (λ x → ue.intro x C.⋆ f .snd .inv)
    , (λ x → sym (P.⋆Assoc _ _ _)
        ∙ P.⟨ C.⋆Assoc _ _ _ ∙ C.⟨ refl ⟩⋆⟨ f .snd .sec ⟩ ∙ C.⋆IdR _ ⟩⋆⟨⟩
        ∙ ue.β)
    , λ h → C.⟨ ue.intro⟨ sym (P.⋆Assoc _ _ _) ⟩ ∙ sym ue.η ⟩⋆⟨ refl ⟩
        ∙ C.⋆Assoc _ _ _ ∙ C.⟨ refl ⟩⋆⟨ f .snd .ret ⟩ ∙ C.⋆IdR _
    where
    module ue = UniversalElementNotation (isUniversal→UniversalElement P univ)
