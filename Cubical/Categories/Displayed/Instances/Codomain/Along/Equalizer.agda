{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Equalizer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv.Dependent

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; module PullbackNotation)
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Equalizer
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

private
  variable
    ℓ ℓM ℓM' ℓN ℓN' : Level

open Functor
open isIsoOver

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N)
  (pb : Pullbacks N) where
  open CodomainAlongNotation W
  private
    module M = Category M
    module N = Category N

  module _ {a b : M.ob} {f g : M [ a , b ]} (eq : Equalizer M f g)
    {P : Cᴰ.ob[ a ]} {Q : Cᴰ.ob[ b ]}
    (fᴰ : Cᴰ [ f ][ P , Q ]) (gᴰ : Cᴰ [ g ][ P , Q ])
    (eqN : Equalizer N (fᴰ .fst) (gᴰ .fst)) where
    private
      module E = EqualizerNotation eq
      module EN = EqualizerNotation eqN
      module PB = PullbackNotation (pb (W ⟪ E.eqπ ⟫) (EN.eqπ N.⋆ P .snd))

      vert : Cᴰ.ob[ E.vert ]
      vert = PB.vert , PB.pbπ₁

      π : Cᴰ [ E.eqπ ][ vert , P ]
      π .fst = PB.pbπ₂ N.⋆ EN.eqπ
      π .snd = N.⋆Assoc _ _ _ ∙ sym PB.pbCommutes

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {h : M [ Γ , a ]}
        {e : h M.⋆ f ≡ h M.⋆ g} (hᴰ : Cᴰ [ h ][ Γᴰ , P ])
        (eᴰ : hᴰ .fst N.⋆ fᴰ .fst ≡ hᴰ .fst N.⋆ gᴰ .fst) where
        intro : Cᴰ [ E.eqIntro h e ][ Γᴰ , vert ]
        intro .fst = PB.pbIntro (Γᴰ .snd N.⋆ W ⟪ E.eqIntro h e ⟫)
          (EN.eqIntro (hᴰ .fst) eᴰ)
          ( N.⋆Assoc _ _ _
          ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) (cong fst E.eqzue.β) ⟩
          ∙ sym (hᴰ .snd)
          ∙ N.⟨ sym (cong fst EN.eqzue.β) ⟩⋆⟨ refl ⟩
          ∙ N.⋆Assoc _ _ _)
        intro .snd = PB.pbβ₁

    EqualizerᴰCodomain : Equalizerᴰ Cᴰ fᴰ gᴰ eq
    EqualizerᴰCodomain .fst = vert
    EqualizerᴰCodomain .snd .fst .fst = π
    EqualizerᴰCodomain .snd .fst .snd = Cᴰ≡ _
      ( reind-fst _ _
      ∙ N.⋆Assoc _ _ _
      ∙ N.⟨ refl ⟩⋆⟨ EN.eqπ-eq ⟩
      ∙ sym (N.⋆Assoc _ _ _)
      ∙ sym (reind-fst _ _))
    EqualizerᴰCodomain .snd .snd Γ Γᴰ .inv (h , e) (hᴰ , eᴰ) =
      intro hᴰ
        (sym (reind-fst _ _) ∙ (λ i → eᴰ i .fst) ∙ reind-fst _ _)
    EqualizerᴰCodomain .snd .snd Γ Γᴰ .rightInv (h , e) (hᴰ , eᴰ) =
      ΣPathPProp (λ _ → isOfHLevelPathP' 1 Cᴰ.isSetHomᴰ _ _)
        (Cᴰ≡ _
          ( reind-fst _ _
          ∙ sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ PB.pbβ₂ ⟩⋆⟨ refl ⟩
          ∙ cong fst EN.eqzue.β))
    EqualizerᴰCodomain .snd .snd Γ Γᴰ .leftInv k kᴰ = Cᴰ≡ _
      (PB.pbIntro≡
        ( cong (λ z → Γᴰ .snd N.⋆ W ⟪ z ⟫) (sym E.eqzue.η)
        ∙ sym (kᴰ .snd))
        (EN.eqzue.intro≡
          (ΣPathPProp (λ _ → N.isSetHom _ _)
            (reind-fst _ _ ∙ sym (N.⋆Assoc _ _ _)))))

  EqualizersᴰCodomain : Equalizers N → (eqs : Equalizers M)
    → Equalizersᴰ Cᴰ eqs
  EqualizersᴰCodomain eqN eqs fᴰ gᴰ =
    EqualizerᴰCodomain (eqs _ _) fᴰ gᴰ (eqN _ _)
