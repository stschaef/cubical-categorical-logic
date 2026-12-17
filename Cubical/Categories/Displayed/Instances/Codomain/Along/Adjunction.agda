{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Adjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; module PullbackNotation)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.RightAdjointD

private
  variable
    ℓB₁ ℓB₁' ℓB₂ ℓB₂' ℓC ℓC' : Level

open Functor
open Functorᴰ
open NatTrans
open isIsoOver

module _ {B₁ : Category ℓB₁ ℓB₁'} {B₂ : Category ℓB₂ ℓB₂'}
  {C : Category ℓC ℓC'} (F : Functor B₁ B₂)
  (G₁ : Functor B₁ C) (G₂ : Functor B₂ C) (φ : NatTrans G₁ (G₂ ∘F F)) where
  private
    module C = Category C
    module 𝟙 = CodomainAlongNotation G₁
    module 𝟚 = CodomainAlongNotation G₂

  LeftAdjointᴰCodomain : Functorᴰ F 𝟙.Cᴰ 𝟚.Cᴰ
  LeftAdjointᴰCodomain .F-obᴰ {x} P = P .fst , P .snd C.⋆ φ ⟦ x ⟧
  LeftAdjointᴰCodomain .F-homᴰ {x} {y} {f} (h , e) .fst = h
  LeftAdjointᴰCodomain .F-homᴰ {x} {y} {f} {P} {Q} (h , e) .snd =
    sym (C.⋆Assoc _ _ _)
    ∙ C.⟨ e ⟩⋆⟨ refl ⟩
    ∙ C.⋆Assoc _ _ _
    ∙ C.⟨ refl ⟩⋆⟨ φ .N-hom f ⟩
    ∙ sym (C.⋆Assoc _ _ _)
  LeftAdjointᴰCodomain .F-idᴰ = 𝟚.Cᴰ≡ (F .F-id) refl
  LeftAdjointᴰCodomain .F-seqᴰ _ _ =
    𝟚.Cᴰ≡ (F .F-seq _ _) refl

  module _ (pb : Pullbacks C) (R : RightAdjoint F) where
    private
      ↓ᴰ = LeftAdjointᴰCodomain

    module _ {a : Category.ob B₂} (Q : 𝟚.Cᴰ.ob[ a ]) where
      private
        module A = UniversalElementNotation (R a)
        u : C [ G₁ ⟅ A.vertex ⟆ , G₂ ⟅ a ⟆ ]
        u = φ ⟦ A.vertex ⟧ C.⋆ G₂ ⟪ A.element ⟫
        module PB = PullbackNotation (pb u (Q .snd))

        vert : 𝟙.Cᴰ.ob[ A.vertex ]
        vert = PB.vert , PB.pbπ₁

        app : 𝟚.Cᴰ [ A.element ][ ↓ᴰ .F-obᴰ vert , Q ]
        app .fst = PB.pbπ₂
        app .snd = sym PB.pbCommutes ∙ sym (C.⋆Assoc _ _ _)

        module _ {Γ} {P : 𝟙.Cᴰ.ob[ Γ ]} {f : B₂ [ F ⟅ Γ ⟆ , a ]}
          (fᴰ : 𝟚.Cᴰ [ f ][ ↓ᴰ .F-obᴰ P , Q ]) where
          intro-eq : (P .snd C.⋆ G₁ ⟪ A.intro f ⟫) C.⋆ u ≡ fᴰ .fst C.⋆ Q .snd
          intro-eq =
            C.⋆Assoc _ _ _
            ∙ C.⟨ refl ⟩⋆⟨ sym (C.⋆Assoc _ _ _)
                ∙ C.⟨ φ .N-hom (A.intro f) ⟩⋆⟨ refl ⟩
                ∙ C.⋆Assoc _ _ _
                ∙ C.⟨ refl ⟩⋆⟨ 𝟚.W-seq _ _ ∙ cong (G₂ ⟪_⟫) A.β ⟩ ⟩
            ∙ sym (C.⋆Assoc _ _ _)
            ∙ sym (fᴰ .snd)

          intro : 𝟙.Cᴰ [ A.intro f ][ P , vert ]
          intro .fst = PB.pbIntro _ _ intro-eq
          intro .snd = PB.pbβ₁

      RightAdjointAtᴰCodomain : RightAdjointAtᴰ ↓ᴰ Q (R a)
      RightAdjointAtᴰCodomain .fst = vert
      RightAdjointAtᴰCodomain .snd .fst = app
      RightAdjointAtᴰCodomain .snd .snd Γ P .inv f fᴰ = intro fᴰ
      RightAdjointAtᴰCodomain .snd .snd Γ P .rightInv f fᴰ =
        𝟚.Cᴰ≡ _ (𝟚.reind-fst _ _ ∙ PB.pbβ₂)
      RightAdjointAtᴰCodomain .snd .snd Γ P .leftInv g gᴰ =
        𝟙.Cᴰ≡ _
          (PB.pbIntro≡
            ( cong (λ z → P .snd C.⋆ G₁ ⟪ z ⟫) (sym A.η) ∙ sym (gᴰ .snd))
            (𝟚.reind-fst _ _))

    RightAdjointᴰCodomain : RightAdjointᴰ ↓ᴰ R
    RightAdjointᴰCodomain Q = RightAdjointAtᴰCodomain Q
