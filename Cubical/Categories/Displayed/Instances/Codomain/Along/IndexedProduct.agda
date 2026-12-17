{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Instances.Codomain.Along.IndexedProduct
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; module PullbackNotation)
open import Cubical.Categories.Presheaf.Morphism.Alt using (PshIso→Isos)
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct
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

  module _ {X : Type ℓ} {c : X → M.ob} (&c : ΠTy M c)
    (P : ∀ x → Cᴰ.ob[ c x ])
    (&Wc : ΠTy N (λ x → W ⟅ c x ⟆)) (&eP : ΠTy N (λ x → P x .fst)) where
    private
      module A = ΠTyNotation c &c
      module F = ΠTyNotation _ &Wc
      module E = ΠTyNotation _ &eP

      t : N [ W ⟅ A.vertex ⟆ , F.vertex ]
      t = F.lda (λ x → W ⟪ A.app x ⟫)

      s : N [ E.vertex , F.vertex ]
      s = F.lda (λ x → E.app x N.⋆ P x .snd)

      module PB = PullbackNotation (pb t s)

      vert : Cᴰ.ob[ A.vertex ]
      vert = PB.vert , PB.pbπ₁

      app : ∀ x → Cᴰ [ A.app x ][ vert , P x ]
      app x .fst = PB.pbπ₂ N.⋆ E.app x
      app x .snd =
        N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym (F.Πβ _ x) ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym PB.pbCommutes ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ F.Πβ _ x ⟩

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → M [ Γ , c x ]}
        (fᴰ : ∀ x → Cᴰ [ f x ][ Γᴰ , P x ]) where
        intro : Cᴰ [ A.lda f ][ Γᴰ , vert ]
        intro .fst = PB.pbIntro (Γᴰ .snd N.⋆ W ⟪ A.lda f ⟫)
          (E.lda (λ x → fᴰ x .fst))
          (F.extensionality (funExt λ x →
            N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ F.Πβ _ x ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) (A.Πβ f x) ⟩
            ∙ sym (fᴰ x .snd)
            ∙ N.⟨ sym (E.Πβ _ x) ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ sym (F.Πβ _ x) ⟩
            ∙ sym (N.⋆Assoc _ _ _)))
        intro .snd = PB.pbβ₁

    &TyᴰCodomain : &Tyᴰ Cᴰ P &c
    &TyᴰCodomain .fst = vert
    &TyᴰCodomain .snd .fst = app
    &TyᴰCodomain .snd .snd Γ Γᴰ .inv f fᴰ = intro fᴰ
    &TyᴰCodomain .snd .snd Γ Γᴰ .rightInv f fᴰ = funExt λ x →
      Cᴰ≡ (λ j → Iso.sec (PshIso→Isos A.asPshIso Γ) f j x)
        ( reind-fst _ _
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ PB.pbβ₂ ⟩⋆⟨ refl ⟩
        ∙ E.Πβ _ x)
    &TyᴰCodomain .snd .snd Γ Γᴰ .leftInv g gᴰ = Cᴰ≡ _
      (PB.pbIntro≡
        ( cong (λ z → Γᴰ .snd N.⋆ W ⟪ z ⟫) (sym A.η)
        ∙ sym (gᴰ .snd))
        (E.intro≡ (funExt λ x → reind-fst _ _ ∙ sym (N.⋆Assoc _ _ _))))

  IndexedProductsᴰCodomain : IndexedProducts N ℓ
    → (&s : IndexedProducts M ℓ) → IndexedProductsᴰ Cᴰ &s
  IndexedProductsᴰCodomain &N &s X P =
    &TyᴰCodomain (&s X _) P (&N X _) (&N X _)
