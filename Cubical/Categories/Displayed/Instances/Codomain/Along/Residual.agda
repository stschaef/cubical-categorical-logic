{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Residual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Dependent

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Functor
open import Cubical.Categories.Monoidal.Properties
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Limits.Pullback.Alt
  using (Pullbacks; module PullbackNotation)
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Monoidal.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ResidualD
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Monoidal
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

open Functor
open NatTrans
open isIsoOver

module _ {M : MonoidalCategory ℓM ℓM'} {N : MonoidalCategory ℓN ℓN'}
  (W : LaxMonoidalFunctor M N) (pb : Pullbacks (MonoidalCategory.C N)) where
  open CodomainAlongNotation (LaxMonoidalFunctor.F W)
  private
    module M = MonoidalCategory M
    module N = MonoidalCategory N
    module W = LaxMonoidalFunctor W
    Mᴰ = MonoidalCategoryᴰCodomain W
    module Mᴰ = MonoidalCategoryᴰ Mᴰ

    W⊗id : ∀ {A A' B} (f : M.C [ A , A' ])
      → (W.F ⟪ f ⟫ N.⊗ₕ N.id) N.⋆ W.μ⟨ A' , B ⟩
        ≡ W.μ⟨ A , B ⟩ N.⋆ W.F ⟪ f M.⊗ₕ M.id ⟫
    W⊗id {A' = A'} {B} f =
      cong (λ z → (W.F ⟪ f ⟫ N.⊗ₕ z) N.⋆ W.μ⟨ A' , B ⟩) (sym (W.F .F-id))
      ∙ W.μ .N-hom (f , M.id)

    id⊗W : ∀ {A B B'} (g : M.C [ B , B' ])
      → (N.id N.⊗ₕ W.F ⟪ g ⟫) N.⋆ W.μ⟨ A , B' ⟩
        ≡ W.μ⟨ A , B ⟩ N.⋆ W.F ⟪ M.id M.⊗ₕ g ⟫
    id⊗W {A = A} {B' = B'} g =
      cong (λ z → (z N.⊗ₕ W.F ⟪ g ⟫) N.⋆ W.μ⟨ A , B' ⟩) (sym (W.F .F-id))
      ∙ W.μ .N-hom (M.id , g)

  module _ {a b : M.ob} (a⊸b : RightResidual M a b)
    (P : Cᴰ.ob[ a ]) (Q : Cᴰ.ob[ b ])
    (eP⊸Wb : RightResidual N (P .fst) (W.F ⟅ b ⟆))
    (eP⊸eQ : RightResidual N (P .fst) (Q .fst)) where
    private
      module A = RightResidualNotation a⊸b
      module L = RightResidualNotation eP⊸Wb
      module R = RightResidualNotation eP⊸eQ

      l : N.C [ W.F ⟅ A.vert ⟆ , L.vert ]
      l = L.lda (((N.id N.⊗ₕ P .snd) N.⋆ W.μ⟨ _ , _ ⟩) N.⋆ W.F ⟪ A.app ⟫)

      r : N.C [ R.vert , L.vert ]
      r = L.lda (R.app N.⋆ Q .snd)

      module PB = PullbackNotation (pb l r)

      vert : Cᴰ.ob[ A.vert ]
      vert = PB.vert , PB.pbπ₁

      app : Cᴰ [ A.app ][ vert Mᴰ.⊗ᴰ P , Q ]
      app .fst = (PB.pbπ₂ N.⊗ₕ N.id) N.⋆ R.app
      app .snd =
        N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym L.⊸ue.β ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (⊗id-seq N _ _) ∙ cong (N._⊗ₕ N.id) (sym PB.pbCommutes)
            ∙ ⊗id-seq N _ _ ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ L.⊸ue.β ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.⋆Assoc _ _ _) ∙ N.⟨ sym (⊗-mix N _ _) ⟩⋆⟨ refl ⟩
            ⟩⋆⟨ refl ⟩

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : M.C [ Γ M.⊗ a , b ]}
        (pᴰ : Cᴰ [ f ][ Γᴰ Mᴰ.⊗ᴰ P , Q ]) where
        intro-eq : (Γᴰ .snd N.⋆ W.F ⟪ A.lda f ⟫) N.⋆ l ≡ R.lda (pᴰ .fst) N.⋆ r
        intro-eq =
          L.⊸ue.intro-natural
          ∙ cong L.lda
            ( sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ N.⟨ ⊗id-seq N _ _ ⟩⋆⟨ refl ⟩
                    ∙ N.⋆Assoc _ _ _
                    ∙ N.⟨ refl ⟩⋆⟨ ⊗-interchange N _ _ ⟩
                    ∙ sym (N.⋆Assoc _ _ _) ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _ ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ N.⟨ W⊗id (A.lda f) ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W.F ⟪_⟫) A.⊸ue.β ⟩ ⟩
            ∙ sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ N.⟨ sym (⊗-mix N _ _) ⟩⋆⟨ refl ⟩ ⟩⋆⟨ refl ⟩
            ∙ sym (pᴰ .snd)
            ∙ N.⟨ sym R.⊸ue.β ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _)
          ∙ sym L.⊸ue.intro-natural

        intro : Cᴰ [ A.lda f ][ Γᴰ , vert ]
        intro .fst = PB.pbIntro _ _ intro-eq
        intro .snd = PB.pbβ₁

    RightResidualᴰCodomain : RightResidualᴰ Mᴰ P Q a⊸b
    RightResidualᴰCodomain .fst = vert
    RightResidualᴰCodomain .snd .fst = app
    RightResidualᴰCodomain .snd .snd Γ Γᴰ .inv f pᴰ = intro pᴰ
    RightResidualᴰCodomain .snd .snd Γ Γᴰ .rightInv f pᴰ = Cᴰ≡ _
      ( reind-fst _ _
      ∙ sym (N.⋆Assoc _ _ _)
      ∙ N.⟨ sym (⊗id-seq N _ _) ∙ cong (N._⊗ₕ N.id) PB.pbβ₂ ⟩⋆⟨ refl ⟩
      ∙ R.⊸ue.β)
    RightResidualᴰCodomain .snd .snd Γ Γᴰ .leftInv g fᴰ = Cᴰ≡ _
      (PB.pbIntro≡
        ( cong (λ z → Γᴰ .snd N.⋆ W.F ⟪ z ⟫) (sym A.⊸ue.η)
        ∙ sym (fᴰ .snd))
        (R.⊸ue.intro≡
          (reind-fst _ _ ∙ sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ sym (⊗id-seq N _ _) ⟩⋆⟨ refl ⟩)))

  module _ {a b : M.ob} (b⟜a : LeftResidual M a b)
    (P : Cᴰ.ob[ a ]) (Q : Cᴰ.ob[ b ])
    (Wb⟜eP : LeftResidual N (P .fst) (W.F ⟅ b ⟆))
    (eQ⟜eP : LeftResidual N (P .fst) (Q .fst)) where
    private
      module A = LeftResidualNotation b⟜a
      module L = LeftResidualNotation Wb⟜eP
      module R = LeftResidualNotation eQ⟜eP

      l : N.C [ W.F ⟅ A.vert ⟆ , L.vert ]
      l = L.lda (((P .snd N.⊗ₕ N.id) N.⋆ W.μ⟨ _ , _ ⟩) N.⋆ W.F ⟪ A.app ⟫)

      r : N.C [ R.vert , L.vert ]
      r = L.lda (R.app N.⋆ Q .snd)

      module PB = PullbackNotation (pb l r)

      vert : Cᴰ.ob[ A.vert ]
      vert = PB.vert , PB.pbπ₁

      app : Cᴰ [ A.app ][ P Mᴰ.⊗ᴰ vert , Q ]
      app .fst = (N.id N.⊗ₕ PB.pbπ₂) N.⋆ R.app
      app .snd =
        N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ sym L.⟜ue.β ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (id⊗-seq N _ _) ∙ cong (N.id N.⊗ₕ_) (sym PB.pbCommutes)
            ∙ id⊗-seq N _ _ ⟩⋆⟨ refl ⟩
        ∙ N.⋆Assoc _ _ _
        ∙ N.⟨ refl ⟩⋆⟨ L.⟜ue.β ⟩
        ∙ sym (N.⋆Assoc _ _ _)
        ∙ N.⟨ sym (N.⋆Assoc _ _ _) ∙ N.⟨ sym (⊗-mix' N _ _) ⟩⋆⟨ refl ⟩
            ⟩⋆⟨ refl ⟩

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : M.C [ a M.⊗ Γ , b ]}
        (pᴰ : Cᴰ [ f ][ P Mᴰ.⊗ᴰ Γᴰ , Q ]) where
        intro-eq : (Γᴰ .snd N.⋆ W.F ⟪ A.lda f ⟫) N.⋆ l ≡ R.lda (pᴰ .fst) N.⋆ r
        intro-eq =
          L.⟜ue.intro-natural
          ∙ cong L.lda
            ( sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ sym (N.⋆Assoc _ _ _)
                ∙ N.⟨ N.⟨ id⊗-seq N _ _ ⟩⋆⟨ refl ⟩
                    ∙ N.⋆Assoc _ _ _
                    ∙ N.⟨ refl ⟩⋆⟨ sym (⊗-interchange N _ _) ⟩
                    ∙ sym (N.⋆Assoc _ _ _) ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _ ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _
            ∙ N.⟨ refl ⟩⋆⟨ N.⟨ id⊗W (A.lda f) ⟩⋆⟨ refl ⟩
                ∙ N.⋆Assoc _ _ _
                ∙ N.⟨ refl ⟩⋆⟨ W-seq _ _ ∙ cong (W.F ⟪_⟫) A.⟜ue.β ⟩ ⟩
            ∙ sym (N.⋆Assoc _ _ _)
            ∙ N.⟨ N.⟨ sym (⊗-mix' N _ _) ⟩⋆⟨ refl ⟩ ⟩⋆⟨ refl ⟩
            ∙ sym (pᴰ .snd)
            ∙ N.⟨ sym R.⟜ue.β ⟩⋆⟨ refl ⟩
            ∙ N.⋆Assoc _ _ _)
          ∙ sym L.⟜ue.intro-natural

        intro : Cᴰ [ A.lda f ][ Γᴰ , vert ]
        intro .fst = PB.pbIntro _ _ intro-eq
        intro .snd = PB.pbβ₁

    LeftResidualᴰCodomain : LeftResidualᴰ Mᴰ P Q b⟜a
    LeftResidualᴰCodomain .fst = vert
    LeftResidualᴰCodomain .snd .fst = app
    LeftResidualᴰCodomain .snd .snd Γ Γᴰ .inv f pᴰ = intro pᴰ
    LeftResidualᴰCodomain .snd .snd Γ Γᴰ .rightInv f pᴰ = Cᴰ≡ _
      ( reind-fst _ _
      ∙ sym (N.⋆Assoc _ _ _)
      ∙ N.⟨ sym (id⊗-seq N _ _) ∙ cong (N.id N.⊗ₕ_) PB.pbβ₂ ⟩⋆⟨ refl ⟩
      ∙ R.⟜ue.β)
    LeftResidualᴰCodomain .snd .snd Γ Γᴰ .leftInv g fᴰ = Cᴰ≡ _
      (PB.pbIntro≡
        ( cong (λ z → Γᴰ .snd N.⋆ W.F ⟪ z ⟫) (sym A.⟜ue.η)
        ∙ sym (fᴰ .snd))
        (R.⟜ue.intro≡
          (reind-fst _ _ ∙ sym (N.⋆Assoc _ _ _)
          ∙ N.⟨ sym (id⊗-seq N _ _) ⟩⋆⟨ refl ⟩)))

  AllRightResidualsᴰCodomain : (⊸N : AllRightResiduals N)
    (⊸M : AllRightResiduals M) → AllRightResidualsᴰ Mᴰ ⊸M
  AllRightResidualsᴰCodomain ⊸N ⊸M P Q =
    RightResidualᴰCodomain (⊸M _ _) P Q (⊸N _ _) (⊸N _ _)

  AllLeftResidualsᴰCodomain : (⟜N : AllLeftResiduals N)
    (⟜M : AllLeftResiduals M) → AllLeftResidualsᴰ Mᴰ ⟜M
  AllLeftResidualsᴰCodomain ⟜N ⟜M P Q =
    LeftResidualᴰCodomain (⟜M _ _) P Q (⟜N _ _) (⟜N _ _)
