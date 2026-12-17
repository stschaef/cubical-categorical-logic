{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Presheaf.Constructions.Equalizer where


open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.More
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.Reindex

private
  variable
    ℓC ℓC' ℓD ℓD' ℓP ℓP' ℓQ ℓQ' : Level

open Functor
open PshHom
open PshIso

module _ {C : Category ℓC ℓC'} {P : Presheaf C ℓP} {Q : Presheaf C ℓQ}
  (α β : PshHom P Q) where
  private
    module C = Category C
    module P = PresheafNotation P
    module Q = PresheafNotation Q

  EqualizerPsh : Presheaf C (ℓ-max ℓP ℓQ)
  EqualizerPsh .F-ob c =
    (Σ[ p ∈ P.p[ c ] ] α .N-ob c p ≡ β .N-ob c p)
    , isSetΣ P.isSetPsh (λ _ → isProp→isSet (Q.isSetPsh _ _))
  EqualizerPsh .F-hom f (p , e) =
    f P.⋆ p
    , α .N-hom _ _ f p ∙ cong (f Q.⋆_) e ∙ sym (β .N-hom _ _ f p)
  EqualizerPsh .F-id =
    funExt λ (p , e) → ΣPathPProp (λ _ → Q.isSetPsh _ _) (P.⋆IdL p)
  EqualizerPsh .F-seq f g =
    funExt λ (p , e) → ΣPathPProp (λ _ → Q.isSetPsh _ _) (P.⋆Assoc g f p)

  equalizerπ : PshHom EqualizerPsh P
  equalizerπ .N-ob _ = fst
  equalizerπ .N-hom _ _ _ _ = refl

module _ {C : Category ℓC ℓC'}
  {P : Presheaf C ℓP} {Q : Presheaf C ℓQ}
  {P' : Presheaf C ℓP'} {Q' : Presheaf C ℓQ'}
  {α β : PshHom P Q} {α' β' : PshHom P' Q'}
  (φ : PshIso P P') (ψ : PshIso Q Q')
  (sqα : α ⋆PshHom ψ .trans ≡ φ .trans ⋆PshHom α')
  (sqβ : β ⋆PshHom ψ .trans ≡ φ .trans ⋆PshHom β')
  where
  private
    module Q = PresheafNotation Q
    module Q' = PresheafNotation Q'

    sqα-ob : ∀ c p
      → ψ .trans .N-ob c (α .N-ob c p) ≡ α' .N-ob c (φ .trans .N-ob c p)
    sqα-ob c = funExt⁻ (funExt⁻ (cong N-ob sqα) c)

    sqβ-ob : ∀ c p
      → ψ .trans .N-ob c (β .N-ob c p) ≡ β' .N-ob c (φ .trans .N-ob c p)
    sqβ-ob c = funExt⁻ (funExt⁻ (cong N-ob sqβ) c)

  EqualizerPshIso : PshIso (EqualizerPsh α β) (EqualizerPsh α' β')
  EqualizerPshIso .trans .N-ob c (p , e) .fst = φ .trans .N-ob c p
  EqualizerPshIso .trans .N-ob c (p , e) .snd =
    sym (sqα-ob c p) ∙ cong (ψ .trans .N-ob c) e ∙ sqβ-ob c p
  EqualizerPshIso .trans .N-hom c c' f (p , e) =
    ΣPathPProp (λ _ → Q'.isSetPsh _ _) (φ .trans .N-hom c c' f p)
  EqualizerPshIso .nIso c .fst (p' , e') .fst = φ .nIso c .fst p'
  EqualizerPshIso .nIso c .fst (p' , e') .snd =
    sym (ψ .nIso c .snd .snd _)
    ∙ cong (ψ .nIso c .fst)
        ( sqα-ob c _
        ∙ cong (α' .N-ob c) (φ .nIso c .snd .fst p')
        ∙ e'
        ∙ cong (β' .N-ob c) (sym (φ .nIso c .snd .fst p'))
        ∙ sym (sqβ-ob c _))
    ∙ ψ .nIso c .snd .snd _
  EqualizerPshIso .nIso c .snd .fst (p' , e') =
    ΣPathPProp (λ _ → Q'.isSetPsh _ _) (φ .nIso c .snd .fst p')
  EqualizerPshIso .nIso c .snd .snd (p , e) =
    ΣPathPProp (λ _ → Q.isSetPsh _ _) (φ .nIso c .snd .snd p)

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
  {P : Presheaf D ℓP} {Q : Presheaf D ℓQ}
  (F : Functor C D) (α β : PshHom P Q)
  where
  private
    module Q = PresheafNotation Q

  reindEqualizerPsh :
    PshIso (reindPsh F (EqualizerPsh α β))
      (EqualizerPsh (reindPshHom F α) (reindPshHom F β))
  reindEqualizerPsh = Isos→PshIso (λ _ → idIso)
    (λ _ _ _ _ → ΣPathPProp (λ _ → Q.isSetPsh _ _) refl)
