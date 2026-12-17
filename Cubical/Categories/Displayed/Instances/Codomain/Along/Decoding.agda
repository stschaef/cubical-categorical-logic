{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Decoding where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Decoding

private
  variable
    ℓS ℓP ℓA ℓD ℓD' ℓDᴰ ℓDᴰ' ℓM ℓM' ℓN ℓN' : Level

open Functor
open Functorᴰ
open NatTrans
open NatIso
open NatTransᴰ
open NatIsoᴰ
open isIso
open isIsoᴰ

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N) where
  open CodomainAlongNotation W
  private
    module M = Category M
    module N = Category N

  module _ {D : Category ℓD ℓD'} {Dᴰ : Categoryᴰ D ℓDᴰ ℓDᴰ'}
    {G H : Functor D M} (ν : NatIso G H) (Hᴰ : Functorᴰ H Dᴰ Cᴰ) where
    private
      module ν⁻ = NatTrans (symNatIso ν .trans)

      tri : ∀ {d} → W ⟪ ν .nIso d .inv ⟫ N.⋆ W ⟪ ν .trans .N-ob d ⟫ ≡ N.id
      tri = W-seq _ _ ∙ cong (W ⟪_⟫) (ν .nIso _ .sec) ∙ W .F-id

    LiftAlongIsoCodomain : Functorᴰ G Dᴰ Cᴰ
    LiftAlongIsoCodomain .F-obᴰ dᴰ =
      Hᴰ .F-obᴰ dᴰ .fst , Hᴰ .F-obᴰ dᴰ .snd N.⋆ W ⟪ ν .nIso _ .inv ⟫
    LiftAlongIsoCodomain .F-homᴰ fᴰ .fst = Hᴰ .F-homᴰ fᴰ .fst
    LiftAlongIsoCodomain .F-homᴰ fᴰ .snd =
      sym (N.⋆Assoc _ _ _)
      ∙ N.⟨ Hᴰ .F-homᴰ fᴰ .snd ⟩⋆⟨ refl ⟩
      ∙ N.⋆Assoc _ _ _
      ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) (ν⁻.N-hom _)
          ∙ sym (W-seq _ _) ⟩
      ∙ sym (N.⋆Assoc _ _ _)
    LiftAlongIsoCodomain .F-idᴰ =
      Codomain≡ N _ (λ i → Hᴰ .F-idᴰ i .fst)
    LiftAlongIsoCodomain .F-seqᴰ fᴰ gᴰ =
      Codomain≡ N _ (λ i → Hᴰ .F-seqᴰ fᴰ gᴰ i .fst)

    private
      component : ∀ {d} (dᴰ : Categoryᴰ.ob[_] Dᴰ d)
        → Cᴰ [ ν .trans .N-ob d ][ LiftAlongIsoCodomain .F-obᴰ dᴰ
            , Hᴰ .F-obᴰ dᴰ ]
      component dᴰ .fst = N.id
      component dᴰ .snd =
        N.⋆IdL _
        ∙ sym (N.⋆IdR _)
        ∙ N.⟨ refl ⟩⋆⟨ sym tri ⟩
        ∙ sym (N.⋆Assoc _ _ _)

      compInv : ∀ {d} (dᴰ : Categoryᴰ.ob[_] Dᴰ d)
        → Cᴰ [ ν .nIso d .inv ][ Hᴰ .F-obᴰ dᴰ
            , LiftAlongIsoCodomain .F-obᴰ dᴰ ]
      compInv dᴰ .fst = N.id
      compInv dᴰ .snd = N.⋆IdL _

    LiftAlongIsoCodomainIso : NatIsoᴰ ν LiftAlongIsoCodomain Hᴰ
    LiftAlongIsoCodomainIso .transᴰ .N-obᴰ = component
    LiftAlongIsoCodomainIso .transᴰ .N-homᴰ fᴰ =
      Codomain≡ N _ (N.⋆IdR _ ∙ sym (N.⋆IdL _))
    LiftAlongIsoCodomainIso .nIsoᴰ dᴰ =
      isisoᴰ (compInv dᴰ) (Codomain≡ N _ (N.⋆IdL _))
        (Codomain≡ N _ (N.⋆IdL _))

  module _ {Sig : Signature ℓS ℓP ℓA} {Sh : Interpretation Sig M}
    (Shᴰ : Interpretationᴰ Sig Cᴰ Sh) (dec : Decoding Sh) where
    private
      module dec = Decoding dec
      open Signature Sig

      ElCod : ∀ {X : Type ℓA} (F : Code Sig M.ob X) → Codeᴰ Sig Cᴰ.ob[_] F
        → Functorᴰ (dec.El F) (PowerCategoryᴰ X Cᴰ) Cᴰ
      ElCod (Var x) _ = LiftAlongIsoCodomain (dec.El-Var x) (πCᴰ _ Cᴰ x)
      ElCod (node s p F) (pᴰ , Fᴰ) = LiftAlongIsoCodomain (dec.El-node s p F)
        (Shᴰ .interpᴰ s pᴰ ∘Fᴰ Π-introᴰ _ Cᴰ (λ a → ElCod (F a) (Fᴰ a)))

    open Decodingᴰ

    DecodingᴰCodomain : Decodingᴰ Shᴰ dec
    DecodingᴰCodomain .Elᴰ = ElCod
    DecodingᴰCodomain .El-Varᴰ x =
      LiftAlongIsoCodomainIso (dec.El-Var x) (πCᴰ _ Cᴰ x)
    DecodingᴰCodomain .El-nodeᴰ s {p} F pᴰ Fᴰ =
      LiftAlongIsoCodomainIso (dec.El-node s p F)
        (Shᴰ .interpᴰ s pᴰ ∘Fᴰ Π-introᴰ _ Cᴰ (λ a → ElCod (F a) (Fᴰ a)))
