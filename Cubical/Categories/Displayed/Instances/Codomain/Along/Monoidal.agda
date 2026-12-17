{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Monoidal where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.Monoidal.Properties
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.NaturalTransformation
open import Cubical.Categories.Displayed.NaturalTransformation.More
open import Cubical.Categories.Displayed.Monoidal.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Iso

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

open Functor
open NatTrans
open NatIso
open isIso
open Functorᴰ
open NatTransᴰ
open NatIsoᴰ

module _ {M : MonoidalCategory ℓM ℓM'} {N : MonoidalCategory ℓN ℓN'}
  (W : LaxMonoidalFunctor M N) where
  open CodomainAlongNotation (LaxMonoidalFunctor.F W)
  private
    module M = MonoidalCategory M
    module N = MonoidalCategory N
    module W = LaxMonoidalFunctor W

    μ-nat : ∀ {A A' B B'} (f : M.C [ A , A' ]) (g : M.C [ B , B' ])
      → (W.F ⟪ f ⟫ N.⊗ₕ W.F ⟪ g ⟫) N.⋆ W.μ⟨ A' , B' ⟩
        ≡ W.μ⟨ A , B ⟩ N.⋆ W.F ⟪ f M.⊗ₕ g ⟫
    μ-nat f g = W.μ .N-hom (f , g)

  private
    _⊗Cod_ : ∀ {A B} → Cᴰ.ob[ A ] → Cᴰ.ob[ B ] → Cᴰ.ob[ A M.⊗ B ]
    (P ⊗Cod Q) .fst = P .fst N.⊗ Q .fst
    (P ⊗Cod Q) .snd = (P .snd N.⊗ₕ Q .snd) N.⋆ W.μ⟨ _ , _ ⟩

    ⊗Cod-hom : ∀ {A A' B B'} {f : M.C [ A , A' ]} {g : M.C [ B , B' ]}
      {P P' Q Q'} → Cᴰ [ f ][ P , P' ] → Cᴰ [ g ][ Q , Q' ]
      → Cᴰ [ f M.⊗ₕ g ][ P ⊗Cod Q , P' ⊗Cod Q' ]
    ⊗Cod-hom {f = f} {g} φ ψ .fst = φ .fst N.⊗ₕ ψ .fst
    ⊗Cod-hom {f = f} {g} φ ψ .snd =
      sym (N.⋆Assoc _ _ _)
      ∙ N.⟨ sym (⊗-seq N _ _ _ _) ∙ cong₂ N._⊗ₕ_ (φ .snd) (ψ .snd)
            ∙ ⊗-seq N _ _ _ _ ⟩⋆⟨ refl ⟩
      ∙ N.⋆Assoc _ _ _
      ∙ N.⟨ refl ⟩⋆⟨ μ-nat f g ⟩
      ∙ sym (N.⋆Assoc _ _ _)

    unitCod : Cᴰ.ob[ M.unit ]
    unitCod = N.unit , W.ε

    module _ {A B C} (P : Cᴰ.ob[ A ]) (Q : Cᴰ.ob[ B ]) (R : Cᴰ.ob[ C ]) where
      αCod : Cᴰ [ M.α⟨ A , B , C ⟩ ][ P ⊗Cod (Q ⊗Cod R) , (P ⊗Cod Q) ⊗Cod R ]
      αCod .fst = N.α⟨ _ , _ , _ ⟩
      αCod .snd =
        N.⟨ refl ⟩⋆⟨ N.⟨ cong (N._⊗ₕ R .snd) refl
            ∙ cong₂ N._⊗ₕ_ refl (sym (N.⋆IdR _)) ∙ ⊗-seq N _ _ _ _ ⟩⋆⟨ refl ⟩
          ∙ N.⋆Assoc _ _ _ ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.α .trans .N-hom _) ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym (N.⋆Assoc _ _ _) ∙ W.αμ-law _ _ _ ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ sym (⊗-seq N _ _ _ _)
                ∙ cong₂ N._⊗ₕ_ (N.⋆IdR _) refl ⟩⋆⟨ refl ⟩ ⟩⋆⟨ refl ⟩

    module _ {A} (P : Cᴰ.ob[ A ]) where
      ηCod : Cᴰ [ M.η⟨ A ⟩ ][ unitCod ⊗Cod P , P ]
      ηCod .fst = N.η⟨ _ ⟩
      ηCod .snd =
        sym (N.η .trans .N-hom _)
        ∙ N.⟨ refl ⟩⋆⟨ sym (W.ηε-law _) ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ sym (⊗-seq N _ _ _ _)
                ∙ cong₂ N._⊗ₕ_ (N.⋆IdL _) (N.⋆IdR _) ⟩⋆⟨ refl ⟩ ⟩⋆⟨ refl ⟩

      ρCod : Cᴰ [ M.ρ⟨ A ⟩ ][ P ⊗Cod unitCod , P ]
      ρCod .fst = N.ρ⟨ _ ⟩
      ρCod .snd =
        sym (N.ρ .trans .N-hom _)
        ∙ N.⟨ refl ⟩⋆⟨ sym (W.ρε-law _) ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ sym (⊗-seq N _ _ _ _)
                ∙ cong₂ N._⊗ₕ_ (N.⋆IdR _) (N.⋆IdL _) ⟩⋆⟨ refl ⟩ ⟩⋆⟨ refl ⟩

  open TensorStrᴰ
  open MonoidalStrᴰ

  MonoidalStrᴰCodomain : MonoidalStrᴰ M Cᴰ
  MonoidalStrᴰCodomain .tenstrᴰ .─⊗ᴰ─ .F-obᴰ (P , Q) = P ⊗Cod Q
  MonoidalStrᴰCodomain .tenstrᴰ .─⊗ᴰ─ .F-homᴰ (φ , ψ) = ⊗Cod-hom φ ψ
  MonoidalStrᴰCodomain .tenstrᴰ .─⊗ᴰ─ .F-idᴰ =
    Codomain≡ N.C _ (N.─⊗─ .F-id)
  MonoidalStrᴰCodomain .tenstrᴰ .─⊗ᴰ─ .F-seqᴰ _ _ =
    Codomain≡ N.C _ (N.─⊗─ .F-seq _ _)
  MonoidalStrᴰCodomain .tenstrᴰ .unitᴰ = unitCod
  MonoidalStrᴰCodomain .αᴰ .transᴰ .N-obᴰ (P , Q , R) = αCod P Q R
  MonoidalStrᴰCodomain .αᴰ .transᴰ .N-homᴰ _ =
    Codomain≡ N.C _ (N.α .trans .N-hom _)
  MonoidalStrᴰCodomain .αᴰ .nIsoᴰ (P , Q , R) =
    isIsoᴰCodomainAlong W.F (M.α .nIso _) (αCod P Q R) N.α⁻¹⟨ _ , _ , _ ⟩
      (N.α .nIso _ .sec) (N.α .nIso _ .ret)
  MonoidalStrᴰCodomain .ηᴰ .transᴰ .N-obᴰ = ηCod
  MonoidalStrᴰCodomain .ηᴰ .transᴰ .N-homᴰ _ =
    Codomain≡ N.C _ (N.η .trans .N-hom _)
  MonoidalStrᴰCodomain .ηᴰ .nIsoᴰ P =
    isIsoᴰCodomainAlong W.F (M.η .nIso _) (ηCod P) N.η⁻¹⟨ _ ⟩
      (N.η .nIso _ .sec) (N.η .nIso _ .ret)
  MonoidalStrᴰCodomain .ρᴰ .transᴰ .N-obᴰ = ρCod
  MonoidalStrᴰCodomain .ρᴰ .transᴰ .N-homᴰ _ =
    Codomain≡ N.C _ (N.ρ .trans .N-hom _)
  MonoidalStrᴰCodomain .ρᴰ .nIsoᴰ P =
    isIsoᴰCodomainAlong W.F (M.ρ .nIso _) (ρCod P) N.ρ⁻¹⟨ _ ⟩
      (N.ρ .nIso _ .sec) (N.ρ .nIso _ .ret)
  MonoidalStrᴰCodomain .pentagonᴰ _ _ _ _ =
    Codomain≡ N.C _ (N.pentagon _ _ _ _)
  MonoidalStrᴰCodomain .triangleᴰ _ _ = Codomain≡ N.C _ (N.triangle _ _)

  MonoidalCategoryᴰCodomain : MonoidalCategoryᴰ M _ _
  MonoidalCategoryᴰCodomain .MonoidalCategoryᴰ.Cᴰ = Cᴰ
  MonoidalCategoryᴰCodomain .MonoidalCategoryᴰ.monstrᴰ = MonoidalStrᴰCodomain
