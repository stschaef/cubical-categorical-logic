{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Functor.LiftAlongIso where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration.Iso

private
  variable
    ℓB ℓB' ℓBᴰ ℓBᴰ' ℓE ℓE' ℓEᴰ ℓEᴰ' : Level

open Functor
open Functorᴰ
open NatTrans
open NatIso
open NatTransᴰ
open NatIsoᴰ
open isIsoᴰ

module _ {B : Category ℓB ℓB'} {E : Category ℓE ℓE'}
  {Bᴰ : Categoryᴰ B ℓBᴰ ℓBᴰ'} {Eᴰ : Categoryᴰ E ℓEᴰ ℓEᴰ'}
  {H K : Functor B E} (u : NatIso H K) (Kᴰ : Functorᴰ K Bᴰ Eᴰ)
  (u*Kᴰ : ∀ {b} (bᴰ : Categoryᴰ.ob[_] Bᴰ b)
    → CartesianLift Eᴰ (u .trans .N-ob b) (Kᴰ .F-obᴰ bᴰ))
  where
  private
    module E = Category E
    module Eᴰ = Fibers Eᴰ
    module lift {b} (bᴰ : Categoryᴰ.ob[_] Bᴰ b) =
      CartesianLiftIsoNotation Eᴰ (u .nIso b) (u*Kᴰ bᴰ)

  liftFunctorᴰ : Functorᴰ H Bᴰ Eᴰ
  liftFunctorᴰ .F-obᴰ bᴰ = u*Kᴰ bᴰ .fst
  liftFunctorᴰ .F-homᴰ {f = f} {bᴰ} {b'ᴰ} fᴰ = lift.introᴰ b'ᴰ
    (Eᴰ.reind (cong (E._⋆ _) (E.⋆IdL _) ∙ sym (u .trans .N-hom f))
      (lift.πⱽ bᴰ Eᴰ.⋆ᴰ Kᴰ .F-homᴰ fᴰ))
  liftFunctorᴰ .F-idᴰ {xᴰ = bᴰ} =
    Eᴰ.rectify $ Eᴰ.≡out $ lift.πⱽ-cancel bᴰ
      ( lift.βᴰ' bᴰ _
      ∙ sym (Eᴰ.reind-filler _)
      ∙ Eᴰ.⟨⟩⋆⟨ Eᴰ.≡in (Kᴰ .F-idᴰ) ⟩
      ∙ Eᴰ.⋆IdR _
      ∙ sym (Eᴰ.⋆IdL _))
  liftFunctorᴰ .F-seqᴰ {xᴰ = bᴰ} {b'ᴰ} {b''ᴰ} fᴰ gᴰ =
    Eᴰ.rectify $ Eᴰ.≡out $ lift.πⱽ-cancel b''ᴰ
      ( lift.βᴰ' b''ᴰ _
      ∙ sym (Eᴰ.reind-filler _)
      ∙ Eᴰ.⟨⟩⋆⟨ Eᴰ.≡in (Kᴰ .F-seqᴰ fᴰ gᴰ) ⟩
      ∙ sym (Eᴰ.⋆Assoc _ _ _)
      ∙ Eᴰ.⟨ Eᴰ.reind-filler _ ∙ sym (lift.βᴰ' b'ᴰ _) ⟩⋆⟨⟩
      ∙ Eᴰ.⋆Assoc _ _ _
      ∙ Eᴰ.⟨⟩⋆⟨ Eᴰ.reind-filler _ ∙ sym (lift.βᴰ' b''ᴰ _) ⟩
      ∙ sym (Eᴰ.⋆Assoc _ _ _))

  private
    Hᴰ = liftFunctorᴰ

    π' : ∀ {b} (bᴰ : Categoryᴰ.ob[_] Bᴰ b)
      → Eᴰ [ u .trans .N-ob b ][ Hᴰ .F-obᴰ bᴰ , Kᴰ .F-obᴰ bᴰ ]
    π' bᴰ = Eᴰ.reind (E.⋆IdL _) (lift.πⱽ bᴰ)

    π'∫ : ∀ {b} (bᴰ : Categoryᴰ.ob[_] Bᴰ b) → π' bᴰ Eᴰ.∫≡ lift.πⱽ bᴰ
    π'∫ bᴰ = sym (Eᴰ.reind-filler _)

  liftFunctorᴰ-iso : NatIsoᴰ u liftFunctorᴰ Kᴰ
  liftFunctorᴰ-iso .transᴰ .N-obᴰ = π'
  liftFunctorᴰ-iso .transᴰ .N-homᴰ {xᴰ = bᴰ} {b'ᴰ} fᴰ =
    Eᴰ.rectify $ Eᴰ.≡out $
      Eᴰ.⟨⟩⋆⟨ π'∫ b'ᴰ ⟩
      ∙ lift.βᴰ' b'ᴰ _
      ∙ sym (Eᴰ.reind-filler _)
      ∙ Eᴰ.⟨ sym (π'∫ bᴰ) ⟩⋆⟨⟩
  liftFunctorᴰ-iso .nIsoᴰ bᴰ .invᴰ = lift.σᴰ bᴰ
  liftFunctorᴰ-iso .nIsoᴰ bᴰ .secᴰ =
    Eᴰ.rectify $ Eᴰ.≡out $ Eᴰ.⟨⟩⋆⟨ π'∫ bᴰ ⟩ ∙ lift.σπ bᴰ
  liftFunctorᴰ-iso .nIsoᴰ bᴰ .retᴰ =
    Eᴰ.rectify $ Eᴰ.≡out $ Eᴰ.⟨ π'∫ bᴰ ⟩⋆⟨⟩ ∙ lift.πσ bᴰ
