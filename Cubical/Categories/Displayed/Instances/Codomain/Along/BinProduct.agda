{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.BinProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; module PullbackNotation)
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt using (PshIso→Isos)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (BinProductᴰ ; BinProductsᴰ)
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

open Functor
open isIsoOver

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N)
  (pb : Pullbacks N) (bpN : BinProducts N) where
  open CodomainAlongNotation W
  private
    module M = Category M
    module N = Category N

  module _ {a b : M.ob} (a×b : BinProduct M (a , b))
    (P : Cᴰ.ob[ a ]) (Q : Cᴰ.ob[ b ]) where
    private
      module A = BinProductNotation a×b
      module F = BinProductNotation (bpN (W ⟅ a ⟆ , W ⟅ b ⟆))
      module E = BinProductNotation (bpN (P .fst , Q .fst))

      t : N [ W ⟅ A.vert ⟆ , F.vert ]
      t = W ⟪ A.π₁ ⟫ F.,p W ⟪ A.π₂ ⟫

      s : N [ E.vert , F.vert ]
      s = (E.π₁ N.⋆ P .snd) F.,p (E.π₂ N.⋆ Q .snd)

      module PB = PullbackNotation (pb t s)

      vert : Cᴰ.ob[ A.vert ]
      vert = PB.vert , PB.pbπ₁

      π₁ᴰ : Cᴰ [ A.π₁ ][ vert , P ]
      π₁ᴰ .fst = PB.pbπ₂ N.⋆ E.π₁
      π₁ᴰ .snd =
        N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym F.×β₁ ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym PB.pbCommutes ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ F.×β₁ ⟩

      π₂ᴰ : Cᴰ [ A.π₂ ][ vert , Q ]
      π₂ᴰ .fst = PB.pbπ₂ N.⋆ E.π₂
      π₂ᴰ .snd =
        N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym F.×β₂ ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym PB.pbCommutes ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ F.×β₂ ⟩

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : M [ Γ , a ]} {g : M [ Γ , b ]}
        (fᴰ : Cᴰ [ f ][ Γᴰ , P ]) (gᴰ : Cᴰ [ g ][ Γᴰ , Q ]) where
        intro : Cᴰ [ f A.,p g ][ Γᴰ , vert ]
        intro .fst = PB.pbIntro (Γᴰ .snd N.⋆ W ⟪ f A.,p g ⟫)
          (fᴰ .fst E.,p gᴰ .fst)
          (F.,p-extensionality
            ( N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ F.×β₁ ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) A.×β₁ ⟩
            ∙ sym (fᴰ .snd)
            ∙ N.⟨ sym E.×β₁ ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ sym F.×β₁ ⟩
            ∙ sym (N.⋆Assoc _ _ _))
            ( N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ F.×β₂ ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) A.×β₂ ⟩
            ∙ sym (gᴰ .snd)
            ∙ N.⟨ sym E.×β₂ ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ sym F.×β₂ ⟩
            ∙ sym (N.⋆Assoc _ _ _)))
        intro .snd = PB.pbβ₁

        introβ₁ : intro .fst N.⋆ π₁ᴰ .fst ≡ fᴰ .fst
        introβ₁ = sym (N.⋆Assoc (intro .fst) PB.pbπ₂ E.π₁)
          ∙ N.⟨ PB.pbβ₂ ⟩⋆⟨ refl ⟩ ∙ E.×β₁

        introβ₂ : intro .fst N.⋆ π₂ᴰ .fst ≡ gᴰ .fst
        introβ₂ = sym (N.⋆Assoc (intro .fst) PB.pbπ₂ E.π₂)
          ∙ N.⟨ PB.pbβ₂ ⟩⋆⟨ refl ⟩ ∙ E.×β₂

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {h : M [ Γ , A.vert ]}
        (hᴰ : Cᴰ [ h ][ Γᴰ , vert ]) where
        introη : hᴰ .fst N.⋆ PB.pbπ₂
          ≡ ((hᴰ .fst N.⋆ π₁ᴰ .fst) E.,p (hᴰ .fst N.⋆ π₂ᴰ .fst))
        introη = sym (E.,p≡
          (sym (N.⋆Assoc (hᴰ .fst) PB.pbπ₂ E.π₁))
          (sym (N.⋆Assoc (hᴰ .fst) PB.pbπ₂ E.π₂)))

    BinProductᴰCodomain : BinProductᴰ Cᴰ a×b P Q
    BinProductᴰCodomain .fst = vert
    BinProductᴰCodomain .snd .fst = π₁ᴰ , π₂ᴰ
    BinProductᴰCodomain .snd .snd Γ Γᴰ .inv _ (fᴰ , gᴰ) = intro fᴰ gᴰ
    BinProductᴰCodomain .snd .snd Γ Γᴰ .rightInv fg (fᴰ , gᴰ) = ΣPathP
      ( Cᴰ≡ (λ j → Iso.sec (PshIso→Isos A.×ue.asPshIso Γ) fg j .fst)
          (reind-fst _ (intro fᴰ gᴰ Cᴰ.⋆ᴰ π₁ᴰ) ∙ introβ₁ fᴰ gᴰ)
      , Cᴰ≡ (λ j → Iso.sec (PshIso→Isos A.×ue.asPshIso Γ) fg j .snd)
          (reind-fst _ (intro fᴰ gᴰ Cᴰ.⋆ᴰ π₂ᴰ) ∙ introβ₂ fᴰ gᴰ))
    BinProductᴰCodomain .snd .snd Γ Γᴰ .leftInv h hᴰ = Cᴰ≡ _
      (PB.pbIntro≡
        ( cong (λ z → Γᴰ .snd N.⋆ W ⟪ z ⟫) (sym A.×ue.η)
        ∙ sym (hᴰ .snd))
        ( cong₂ E._,p_ (reind-fst _ (hᴰ Cᴰ.⋆ᴰ π₁ᴰ)) (reind-fst _ (hᴰ Cᴰ.⋆ᴰ π₂ᴰ))
        ∙ sym (introη hᴰ)))

  BinProductsᴰCodomain : (bp : BinProducts M) → BinProductsᴰ Cᴰ bp
  BinProductsᴰCodomain bp P Q = BinProductᴰCodomain (bp _) P Q
