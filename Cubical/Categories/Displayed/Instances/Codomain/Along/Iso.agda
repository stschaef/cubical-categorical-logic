{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Iso where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

open Functor
open isIso
open isIsoᴰ

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N) where
  private
    module M = Category M
    module N = Category N
  open CodomainAlongNotation W

  isIsoᴰCodomainAlong : ∀ {x y} {f : M [ x , y ]} (fi : isIso M f)
    {P : Cᴰ.ob[ x ]} {Q : Cᴰ.ob[ y ]} (φ : Cᴰ [ f ][ P , Q ])
    (k : N [ Q .fst , P .fst ])
    → k N.⋆ φ .fst ≡ N.id → φ .fst N.⋆ k ≡ N.id
    → isIsoᴰ Cᴰ fi φ
  isIsoᴰCodomainAlong fi {P} {Q} φ k ksec kret .invᴰ = k , inv-sq
    where
    inv-sq : k N.⋆ P .snd ≡ Q .snd N.⋆ W ⟪ fi .inv ⟫
    inv-sq =
      sym (N.⋆IdR _)
      ∙ N.⟨ refl ⟩⋆⟨ sym (W .F-id) ∙ cong (W ⟪_⟫) (sym (fi .ret))
          ∙ W .F-seq _ _ ⟩
      ∙ sym (N.⋆Assoc _ _ _)
      ∙ N.⟨ N.⋆Assoc _ _ _ ∙ N.⟨ refl ⟩⋆⟨ sym (φ .snd) ⟩
          ∙ sym (N.⋆Assoc _ _ _) ∙ N.⟨ ksec ⟩⋆⟨ refl ⟩ ∙ N.⋆IdL _ ⟩⋆⟨ refl ⟩
  isIsoᴰCodomainAlong fi φ k ksec kret .secᴰ = Cᴰ≡ (fi .sec) ksec
  isIsoᴰCodomainAlong fi φ k ksec kret .retᴰ = Cᴰ≡ (fi .ret) kret
