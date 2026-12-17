{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Instances.Codomain.Along.IndexedCoproduct
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Foundations.Isomorphism

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt using (PshIso→Isos)
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

private
  variable
    ℓ ℓM ℓM' ℓN ℓN' : Level

open Functor
open isIsoOver

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N)
  where
  open CodomainAlongNotation W
  private
    module M = Category M
    module N = Category N

  module _ {X : Type ℓ} {c : X → M.ob} (⊕c : ⊕Ty M c)
    (P : ∀ x → Cᴰ.ob[ c x ]) (⊕eP : ⊕Ty N (λ x → P x .fst)) where
    private
      module A = ⊕TyNotation c ⊕c
      module E = ⊕TyNotation _ ⊕eP
      module Eue = UniversalElementNotation ⊕eP
      module ⊕ue = UniversalElementNotation ⊕c

      vert : Cᴰ.ob[ A.vert ]
      vert = E.vert , E.case (λ x → P x .snd N.⋆ W ⟪ A.inj x ⟫)

      inj : ∀ x → Cᴰ [ A.inj x ][ P x , vert ]
      inj x .fst = E.inj x
      inj x .snd = E.⊕β _ x

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → M [ c x , Γ ]}
        (fᴰ : ∀ x → Cᴰ [ f x ][ P x , Γᴰ ]) where
        case : Cᴰ [ A.case f ][ vert , Γᴰ ]
        case .fst = E.case (λ x → fᴰ x .fst)
        case .snd = Eue.extensionality (funExt λ x →
          sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ E.⊕β _ x ⟩⋆⟨ refl ⟩
          ∙ fᴰ x .snd
          ∙ N.⟨ refl ⟩⋆⟨ sym (W-seq _ _ ∙ cong (W ⟪_⟫) (A.⊕β f x)) ⟩
          ∙ sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ sym (E.⊕β _ x) ⟩⋆⟨ refl ⟩
          ∙ N.⋆Assoc _ _ _)

    ⊕TyᴰCodomain : ⊕Tyᴰ Cᴰ P ⊕c
    ⊕TyᴰCodomain .fst = vert
    ⊕TyᴰCodomain .snd .fst = inj
    ⊕TyᴰCodomain .snd .snd Γ Γᴰ .inv f fᴰ = case fᴰ
    ⊕TyᴰCodomain .snd .snd Γ Γᴰ .rightInv f fᴰ = funExt λ x →
      Cᴰ^op≡ (λ j → Iso.sec (PshIso→Isos ⊕ue.asPshIso Γ) f j x)
        ( reind^op-fst {P = Γᴰ} {Q = P x} _ _
        ∙ E.⊕β _ x)
    ⊕TyᴰCodomain .snd .snd Γ Γᴰ .leftInv g gᴰ = Cᴰ^op≡ _
      (Eue.intro≡ (funExt λ x → reind^op-fst {P = Γᴰ} {Q = P x} _ _))

  IndexedCoproductsᴰCodomain : IndexedCoproducts N ℓ
    → (⊕s : IndexedCoproducts M ℓ) → IndexedCoproductsᴰ Cᴰ ⊕s
  IndexedCoproductsᴰCodomain ⊕N ⊕s X P =
    ⊕TyᴰCodomain (⊕s X _) P (⊕N X _)
