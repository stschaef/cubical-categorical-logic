{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Instances.Codomain.Along.InitialAlgebra
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.Dependent

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Product
open import Cubical.Categories.Instances.Power
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; Slice; module PullbackNotation)
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt using (PshIso→Isos)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.Power
open import Cubical.Categories.Displayed.Instances.FunctorAlgebras
open import Cubical.Categories.Displayed.Limits.InitialAlgebra
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

open import Cubical.Categories.FunctorCode.Base
open import Cubical.Categories.FunctorCode.Interpretation
open import Cubical.Categories.FunctorCode.Decoding
open import Cubical.Categories.FunctorCode.InitialAlgebra

private
  variable
    ℓS ℓP ℓA ℓM ℓM' ℓN ℓN' : Level

open Functor
open Functorᴰ
open isIsoOver

module _ {M : Category ℓM ℓM'} {N : Category ℓN ℓN'} (W : Functor M N)
  where
  open CodomainAlongNotation W
  private
    module M = Category M
    module N = Category N

  module _ {Sig : Signature ℓS ℓP ℓA} {Sh : Interpretation Sig M}
    {Shᴰ : Interpretationᴰ Sig Cᴰ Sh} {dec : Decoding Sh}
    (decᴰ : Decodingᴰ Shᴰ dec) where
    private
      module dec = Decoding dec
      module decᴰ = Decodingᴰ decᴰ

    module _ {X : Type ℓA} (F : X → Code Sig M.ob X)
      (Fᴰ : ∀ x → Codeᴰ Sig Cᴰ.ob[_] (F x)) where
      private
        Pow = PowerCategory X M
        El : X → Functor Pow M
        El x = dec.El (F x)

        Elᴰ : ∀ x → Functorᴰ (El x) (PowerCategoryᴰ X Cᴰ) Cᴰ
        Elᴰ x = decᴰ.Elᴰ (F x) (Fᴰ x)

        ElFst : ∀ x {A B : X → M.ob} {f g : Pow [ A , B ]} (q : f ≡ g)
          {Aᴰ : ∀ x → Cᴰ.ob[ A x ]} {Bᴰ : ∀ x → Cᴰ.ob[ B x ]}
          {φ : ∀ x → Cᴰ [ f x ][ Aᴰ x , Bᴰ x ]}
          {ψ : ∀ x → Cᴰ [ g x ][ Aᴰ x , Bᴰ x ]}
          → (∀ x → φ x .fst ≡ ψ x .fst)
          → Elᴰ x .F-homᴰ φ .fst ≡ Elᴰ x .F-homᴰ ψ .fst
        ElFst x q {φ = φ} {ψ = ψ} e i = Elᴰ x .F-homᴰ {f = q i}
          (λ y → Cᴰ≡ (funExt⁻ q y) {φ = φ y} {ψ = ψ y} (e y) i) .fst

      module _ (μF : InitialAlgebra (dec.ElFam F)) where
        private
          module μF = UniversalElementNotation μF

          μ : X → M.ob
          μ = μF.vertex .fst

          roll : ∀ x → M [ El x ⟅ μ ⟆ , μ x ]
          roll = μF.vertex .snd

        SliceFamilies : Category _ _
        SliceFamilies = ΠC X (λ x → Slice N (W ⟅ μ x ⟆))

        verticalSliceHom : ∀ {A B : Category.ob SliceFamilies}
          → SliceFamilies [ A , B ] → ∀ x → Cᴰ [ M.id ][ A x , B x ]
        verticalSliceHom f x .fst = f x .fst
        verticalSliceHom f x .snd =
          f x .snd ∙ sym (N.⋆IdR _) ∙ cong (_ N.⋆_) (sym (W .F-id))

        SliceElFam : Functor SliceFamilies SliceFamilies
        SliceElFam .F-ob A x =
          Elᴰ x .F-obᴰ A .fst , Elᴰ x .F-obᴰ A .snd N.⋆ W ⟪ roll x ⟫
        SliceElFam .F-hom f x .fst = Elᴰ x .F-homᴰ (verticalSliceHom f) .fst
        SliceElFam .F-hom f x .snd =
          sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ Elᴰ x .F-homᴰ (verticalSliceHom f) .snd ⟩⋆⟨ refl ⟩
          ∙ N.⋆Assoc _ _ _
          ∙ N.⟨ refl ⟩⋆⟨ N.⟨ cong (W ⟪_⟫) (El x .F-id) ∙ W .F-id ⟩⋆⟨ refl ⟩
              ∙ N.⋆IdL _ ⟩
        SliceElFam .F-id = funExt λ x →
          ΣPathPProp (λ _ → N.isSetHom _ _)
            (ElFst x refl {φ = verticalSliceHom (Category.id SliceFamilies)}
              {ψ = λ _ → Cᴰ.idᴰ} (λ _ → refl)
            ∙ λ i → Elᴰ x .F-idᴰ i .fst)
        SliceElFam .F-seq f g = funExt λ x →
          ΣPathPProp (λ _ → N.isSetHom _ _)
            (ElFst x (funExt λ _ → sym (M.⋆IdL _))
              {φ = verticalSliceHom (f ⋆⟨ SliceFamilies ⟩ g)}
              {ψ = λ y → verticalSliceHom f y Cᴰ.⋆ᴰ verticalSliceHom g y}
              (λ _ → refl)
            ∙ λ i → Elᴰ x .F-seqᴰ (verticalSliceHom f) (verticalSliceHom g) i
              .fst)

        module _ (pb : Pullbacks N) (μS : InitialAlgebra SliceElFam) where
          private
            module μS = UniversalElementNotation μS

            μᴰ : ∀ x → Cᴰ.ob[ μ x ]
            μᴰ = μS.vertex .fst

            rollᴰ : ∀ x → Cᴰ [ roll x ][ Elᴰ x .F-obᴰ μᴰ , μᴰ x ]
            rollᴰ x .fst = μS.vertex .snd x .fst
            rollᴰ x .snd = μS.vertex .snd x .snd

            module _ {B : X → M.ob} {β : ∀ x → M [ El x ⟅ B ⟆ , B x ]}
              (Bᴰ : ∀ x → Cᴰ.ob[ B x ])
              (βᴰ : ∀ x → Cᴰ [ β x ][ Elᴰ x .F-obᴰ Bᴰ , Bᴰ x ])
              (h : ∀ x → M [ μ x , B x ])
              (sq : ∀ x → roll x M.⋆ h x ≡ El x ⟪ h ⟫ M.⋆ β x) where
              module PB (x : X) = PullbackNotation (pb (W ⟪ h x ⟫) (Bᴰ x .snd))

              P : Category.ob SliceFamilies
              P x = PB.vert x , PB.pbπ₁ x

              π₂ : ∀ x → Cᴰ [ h x ][ P x , Bᴰ x ]
              π₂ x .fst = PB.pbπ₂ x
              π₂ x .snd = sym (PB.pbCommutes x)

              γ : SliceFamilies [ SliceElFam ⟅ P ⟆ , P ]
              γ x .fst = PB.pbIntro x (Elᴰ x .F-obᴰ P .snd N.⋆ W ⟪ roll x ⟫)
                (Elᴰ x .F-homᴰ π₂ .fst N.⋆ βᴰ x .fst)
                ( N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W ⟪_⟫) (sq x)
                    ∙ W .F-seq _ _ ⟩
                ∙ sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ sym (Elᴰ x .F-homᴰ π₂ .snd) ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ sym (βᴰ x .snd) ⟩
                ∙ sym (N.⋆Assoc _ _ _))
              γ x .snd = PB.pbβ₁ x

              sfold : SliceFamilies [ μᴰ , P ]
              sfold = μS.intro {c = P , γ} tt .fst

              sfold-sq : ∀ x → rollᴰ x .fst N.⋆ sfold x .fst
                ≡ (SliceElFam ⟪ sfold ⟫) x .fst N.⋆ γ x .fst
              sfold-sq x i = μS.intro {c = P , γ} tt .snd i x .fst

              foldᴰ : ∀ x → Cᴰ [ h x ][ μᴰ x , Bᴰ x ]
              foldᴰ x .fst = sfold x .fst N.⋆ PB.pbπ₂ x
              foldᴰ x .snd =
                N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ sym (PB.pbCommutes x) ⟩
                ∙ sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ sfold x .snd ⟩⋆⟨ refl ⟩

              foldᴰ-sq : ∀ x → rollᴰ x .fst N.⋆ foldᴰ x .fst
                ≡ Elᴰ x .F-homᴰ foldᴰ .fst N.⋆ βᴰ x .fst
              foldᴰ-sq x =
                sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ sfold-sq x ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ PB.pbβ₂ x ⟩
                ∙ sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ sym (λ i →
                        Elᴰ x .F-seqᴰ (verticalSliceHom sfold) π₂ i .fst)
                    ∙ ElFst x (funExt λ _ → M.⋆IdL _)
                        {φ = λ y → verticalSliceHom sfold y Cᴰ.⋆ᴰ π₂ y}
                        {ψ = foldᴰ}
                        (λ _ → refl) ⟩⋆⟨ refl ⟩

              module _ (h' : ∀ x → M [ μ x , B x ]) (r : h ≡ h')
                (hᴰ : ∀ x → Cᴰ [ h' x ][ μᴰ x , Bᴰ x ])
                (hsq : ∀ x → rollᴰ x .fst N.⋆ hᴰ x .fst
                  ≡ Elᴰ x .F-homᴰ hᴰ .fst N.⋆ βᴰ x .fst) where
                private
                  u : SliceFamilies [ μᴰ , P ]
                  u x .fst = PB.pbIntro x (μᴰ x .snd) (hᴰ x .fst)
                    ( cong (λ g → μᴰ x .snd N.⋆ W ⟪ g x ⟫) r
                    ∙ sym (hᴰ x .snd))
                  u x .snd = PB.pbβ₁ x

                  u-sq : ∀ x → rollᴰ x .fst N.⋆ u x .fst
                    ≡ (SliceElFam ⟪ u ⟫) x .fst N.⋆ γ x .fst
                  u-sq x = PB.pbExtensionality x
                    ( N.⋆Assoc _ _ _
                    ∙ N.⟨ refl ⟩⋆⟨ PB.pbβ₁ x ⟩
                    ∙ rollᴰ x .snd
                    ∙ sym ((SliceElFam ⟪ u ⟫) x .snd)
                    ∙ N.⟨ refl ⟩⋆⟨ sym (PB.pbβ₁ x) ⟩
                    ∙ sym (N.⋆Assoc _ _ _))
                    ( N.⋆Assoc _ _ _
                    ∙ N.⟨ refl ⟩⋆⟨ PB.pbβ₂ x ⟩
                    ∙ hsq x
                    ∙ N.⟨ ElFst x (funExt λ y → sym (M.⋆IdL _ ∙ funExt⁻ r y))
                          {φ = hᴰ} {ψ = λ y → verticalSliceHom u y Cᴰ.⋆ᴰ π₂ y}
                          (λ y → sym (PB.pbβ₂ y))
                        ∙ (λ i →
                          Elᴰ x .F-seqᴰ (verticalSliceHom u) π₂ i .fst)
                      ⟩⋆⟨ refl ⟩
                    ∙ N.⋆Assoc _ _ _
                    ∙ N.⟨ refl ⟩⋆⟨ sym (PB.pbβ₂ x) ⟩
                    ∙ sym (N.⋆Assoc _ _ _))

                  uAlg : ALG SliceElFam [ μS.vertex , (P , γ) ]
                  uAlg .fst = u
                  uAlg .snd = funExt λ x →
                    ΣPathPProp (λ _ → N.isSetHom _ _) (u-sq x)

                  u≡sfold : u ≡ sfold
                  u≡sfold = cong fst (μS.extensionality
                    {f = uAlg} {f' = μS.intro {c = P , γ} tt} refl)

                foldᴰ-unique : ∀ x → foldᴰ x .fst ≡ hᴰ x .fst
                foldᴰ-unique x =
                  cong (λ g → g x .fst N.⋆ PB.pbπ₂ x) (sym u≡sfold)
                  ∙ PB.pbβ₂ x

          InitialAlgebraᴰCodomain : InitialAlgebraᴰ (decᴰ.ElFamᴰ F Fᴰ) μF
          InitialAlgebraᴰCodomain .fst = μᴰ , rollᴰ
          InitialAlgebraᴰCodomain .snd .fst = tt
          InitialAlgebraᴰCodomain .snd .snd (B , β) (Bᴰ , βᴰ) .inv _ _ =
            foldᴰ Bᴰ βᴰ (f .fst) (λ x → funExt⁻ (f .snd) x)
            , funExt λ x → Cᴰ≡ (λ i → f .snd i x)
                (foldᴰ-sq Bᴰ βᴰ (f .fst) (λ x → funExt⁻ (f .snd) x) x)
            where
            f = μF.intro {c = B , β} tt
          InitialAlgebraᴰCodomain .snd .snd (B , β) (Bᴰ , βᴰ) .rightInv _ _ =
            refl
          InitialAlgebraᴰCodomain .snd .snd (B , β) (Bᴰ , βᴰ) .leftInv
            (h' , sq') (hᴰ , hsq) =
            ΣPathP
              ( funExt uniq
              , isProp→PathP
                  (λ i → isOfHLevelPathP' 1 (isSetΠ λ x → Cᴰ.isSetHomᴰ) _ _)
                  _ _)
            where
            f = μF.intro {c = B , β} tt
            r = Iso.ret (PshIso→Isos μF.asPshIso (B , β)) (h' , sq')
            hsq' : ∀ x → rollᴰ x .fst N.⋆ hᴰ x .fst
              ≡ Elᴰ x .F-homᴰ hᴰ .fst N.⋆ βᴰ x .fst
            hsq' x i = hsq i x .fst
            uniq : ∀ x → PathP (λ i → Cᴰ [ r i .fst x ][ μᴰ x , Bᴰ x ])
              (foldᴰ Bᴰ βᴰ (f .fst) (λ x → funExt⁻ (f .snd) x) x) (hᴰ x)
            uniq x = Cᴰ≡ (λ i → r i .fst x)
              (foldᴰ-unique Bᴰ βᴰ (f .fst) (λ x → funExt⁻ (f .snd) x)
                h' (λ i x → r i .fst x) hᴰ hsq' x)

    SliceInitialAlgebras : InitialAlgebras dec → Type _
    SliceInitialAlgebras μs = ∀ {X : Type ℓA} (F : X → Code Sig M.ob X)
      (Fᴰ : ∀ x → Codeᴰ Sig Cᴰ.ob[_] (F x))
      → InitialAlgebra (SliceElFam F Fᴰ (μs F))

    InitialAlgebrasᴰCodomain : Pullbacks N → (μs : InitialAlgebras dec)
      → SliceInitialAlgebras μs → InitialAlgebrasᴰ decᴰ μs
    InitialAlgebrasᴰCodomain pb μs μS F Fᴰ =
      InitialAlgebraᴰCodomain F Fᴰ (μs F) pb (μS F Fᴰ)
