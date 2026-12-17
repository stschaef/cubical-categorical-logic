{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ResidualD
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory.Base
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.BinProduct.More
open import Cubical.Categories.Displayed.Monoidal.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.RightAdjointD

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functor
open Functorᴰ

module _ {M : MonoidalCategory ℓC ℓC'} (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') where
  private
    module M = MonoidalCategory M
    module Mᴰ = MonoidalCategoryᴰ Mᴰ
    module Cᴰ = Fibers Mᴰ.Cᴰ

  -⊗ᴰ_ : ∀ {a} → Cᴰ.ob[ a ] → Functorᴰ (-⊗_ M a) Mᴰ.Cᴰ Mᴰ.Cᴰ
  -⊗ᴰ aᴰ = Mᴰ.─⊗ᴰ─ ∘Fᴰ linjᴰ Mᴰ.Cᴰ Mᴰ.Cᴰ aᴰ

  _⊗ᴰ- : ∀ {a} → Cᴰ.ob[ a ] → Functorᴰ (_⊗- M a) Mᴰ.Cᴰ Mᴰ.Cᴰ
  aᴰ ⊗ᴰ- = Mᴰ.─⊗ᴰ─ ∘Fᴰ rinjᴰ Mᴰ.Cᴰ Mᴰ.Cᴰ aᴰ

  module _ {a b : M.ob} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ]) where
    RightResidualᴰSpec : Presheafᴰ (reindPsh (-⊗_ M a) (M.C [-, b ])) Mᴰ.Cᴰ ℓCᴰ'
    RightResidualᴰSpec = RightAdjointᴰSpec (-⊗ᴰ aᴰ) bᴰ

    RightResidualᴰ : RightResidual M a b → Type _
    RightResidualᴰ = RightAdjointAtᴰ (-⊗ᴰ aᴰ) bᴰ

    LeftResidualᴰSpec : Presheafᴰ (reindPsh (_⊗- M a) (M.C [-, b ])) Mᴰ.Cᴰ ℓCᴰ'
    LeftResidualᴰSpec = RightAdjointᴰSpec (aᴰ ⊗ᴰ-) bᴰ

    LeftResidualᴰ : LeftResidual M a b → Type _
    LeftResidualᴰ = RightAdjointAtᴰ (aᴰ ⊗ᴰ-) bᴰ

  AllRightResidualsᴰ : AllRightResiduals M → Type _
  AllRightResidualsᴰ residuals =
    ∀ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ])
      → RightResidualᴰ aᴰ bᴰ (residuals a b)

  AllLeftResidualsᴰ : AllLeftResiduals M → Type _
  AllLeftResidualsᴰ residuals =
    ∀ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ])
      → LeftResidualᴰ aᴰ bᴰ (residuals a b)

module RightResidualᴰNotation {M : MonoidalCategory ℓC ℓC'}
  {Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ'}
  {a b} {aᴰ} {bᴰ}
  (a⊸b : RightResidual M a b)
  (aᴰ⊸ᴰbᴰ : RightResidualᴰ Mᴰ aᴰ bᴰ a⊸b)
  where
  private
    module M = MonoidalCategory M
    module Mᴰ = MonoidalCategoryᴰ Mᴰ
    module Cᴰ = Fibers Mᴰ.Cᴰ
    module a⊸b = RightResidualNotation a⊸b
    module RA = RightAdjointᴰNotation {Fᴰ = -⊗ᴰ_ Mᴰ aᴰ} a⊸b aᴰ⊸ᴰbᴰ

  vertᴰ : Cᴰ.ob[ a⊸b.vert ]
  vertᴰ = RA.vertᴰ

  appᴰ : Mᴰ.Cᴰ [ a⊸b.app ][ vertᴰ Mᴰ.⊗ᴰ aᴰ , bᴰ ]
  appᴰ = RA.appᴰ

  ldaᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ Γ M.⊗ a , b ]}
    → Mᴰ.Cᴰ [ f ][ Γᴰ Mᴰ.⊗ᴰ aᴰ , bᴰ ]
    → Mᴰ.Cᴰ [ a⊸b.lda f ][ Γᴰ , vertᴰ ]
  ldaᴰ = RA.ldaᴰ

  βᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ Γ M.⊗ a , b ]}
    → (fᴰ : Mᴰ.Cᴰ [ f ][ Γᴰ Mᴰ.⊗ᴰ aᴰ , bᴰ ])
    → ((ldaᴰ fᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ) Cᴰ.⋆ᴰ appᴰ) Cᴰ.∫≡ fᴰ
  βᴰ = RA.βᴰ

  ηᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ Γ , a⊸b.vert ]}
    → (fᴰ : Mᴰ.Cᴰ [ f ][ Γᴰ , vertᴰ ])
    → fᴰ Cᴰ.∫≡ ldaᴰ ((fᴰ Mᴰ.⊗ₕᴰ Cᴰ.idᴰ) Cᴰ.⋆ᴰ appᴰ)
  ηᴰ = RA.ηᴰ

module LeftResidualᴰNotation {M : MonoidalCategory ℓC ℓC'}
  {Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ'}
  {a b} {aᴰ} {bᴰ}
  (b⟜a : LeftResidual M a b)
  (bᴰ⟜ᴰaᴰ : LeftResidualᴰ Mᴰ aᴰ bᴰ b⟜a)
  where
  private
    module M = MonoidalCategory M
    module Mᴰ = MonoidalCategoryᴰ Mᴰ
    module Cᴰ = Fibers Mᴰ.Cᴰ
    module b⟜a = LeftResidualNotation b⟜a
    module RA = RightAdjointᴰNotation {Fᴰ = _⊗ᴰ- Mᴰ aᴰ} b⟜a bᴰ⟜ᴰaᴰ

  vertᴰ : Cᴰ.ob[ b⟜a.vert ]
  vertᴰ = RA.vertᴰ

  appᴰ : Mᴰ.Cᴰ [ b⟜a.app ][ aᴰ Mᴰ.⊗ᴰ vertᴰ , bᴰ ]
  appᴰ = RA.appᴰ

  ldaᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ a M.⊗ Γ , b ]}
    → Mᴰ.Cᴰ [ f ][ aᴰ Mᴰ.⊗ᴰ Γᴰ , bᴰ ]
    → Mᴰ.Cᴰ [ b⟜a.lda f ][ Γᴰ , vertᴰ ]
  ldaᴰ = RA.ldaᴰ

  βᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ a M.⊗ Γ , b ]}
    → (fᴰ : Mᴰ.Cᴰ [ f ][ aᴰ Mᴰ.⊗ᴰ Γᴰ , bᴰ ])
    → ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ ldaᴰ fᴰ) Cᴰ.⋆ᴰ appᴰ) Cᴰ.∫≡ fᴰ
  βᴰ = RA.βᴰ

  ηᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{f : M.C [ Γ , b⟜a.vert ]}
    → (fᴰ : Mᴰ.Cᴰ [ f ][ Γᴰ , vertᴰ ])
    → fᴰ Cᴰ.∫≡ ldaᴰ ((Cᴰ.idᴰ Mᴰ.⊗ₕᴰ fᴰ) Cᴰ.⋆ᴰ appᴰ)
  ηᴰ = RA.ηᴰ

module RightResidualsᴰNotation {M : MonoidalCategory ℓC ℓC'}
  {Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ'}
  (residuals : AllRightResiduals M)
    (residualsᴰ : AllRightResidualsᴰ Mᴰ residuals)
  where
  private
    module Cᴰ = Fibers (MonoidalCategoryᴰ.Cᴰ Mᴰ)

  _⊸ᴰ_ : ∀ {a b} → Cᴰ.ob[ a ] → Cᴰ.ob[ b ]
    → Cᴰ.ob[ RightResidualsNotation._⊸_ residuals a b ]
  aᴰ ⊸ᴰ bᴰ = residualsᴰ aᴰ bᴰ .fst

  module _ {a b} {aᴰ : Cᴰ.ob[ a ]} {bᴰ : Cᴰ.ob[ b ]} where
    open RightResidualᴰNotation (residuals a b) (residualsᴰ aᴰ bᴰ) hiding
      (vertᴰ) public

module LeftResidualsᴰNotation {M : MonoidalCategory ℓC ℓC'}
  {Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ'}
  (residuals : AllLeftResiduals M) (residualsᴰ : AllLeftResidualsᴰ Mᴰ residuals)
  where
  private
    module Cᴰ = Fibers (MonoidalCategoryᴰ.Cᴰ Mᴰ)

  _⟜ᴰ_ : ∀ {a b} → Cᴰ.ob[ b ] → Cᴰ.ob[ a ]
    → Cᴰ.ob[ LeftResidualsNotation._⟜_ residuals b a ]
  bᴰ ⟜ᴰ aᴰ = residualsᴰ aᴰ bᴰ .fst

  module _ {a b} {aᴰ : Cᴰ.ob[ a ]} {bᴰ : Cᴰ.ob[ b ]} where
    open LeftResidualᴰNotation (residuals a b) (residualsᴰ aᴰ bᴰ) hiding (vertᴰ)
      public

module _ {M : MonoidalCategory ℓC ℓC'} (⟜s : AllLeftResiduals M)
  (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') (⟜sᴰ : AllLeftResidualsᴰ Mᴰ ⟜s)
  where
  private
    module M = MonoidalCategory M
    module Mᴰ = MonoidalCategoryᴰ Mᴰ
    module Cᴰ = Fibers Mᴰ.Cᴰ
    module ⟜ᴰ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ]) =
      LeftResidualᴰNotation (⟜s a b) (⟜sᴰ aᴰ bᴰ)
    module ⟜ueᴰ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ]) =
      UniversalElementᴰNotation Mᴰ.Cᴰ (reindPsh (_⊗- M a) (M.C [-, b ]))
        (LeftResidualᴰSpec Mᴰ aᴰ bᴰ) (⟜sᴰ aᴰ bᴰ)

  ⟜Functorᴰ : ∀ {a} → Cᴰ.ob[ a ] → Functorᴰ (⟜Functor M ⟜s a) Mᴰ.Cᴰ Mᴰ.Cᴰ
  ⟜Functorᴰ aᴰ .F-obᴰ bᴰ = ⟜ᴰ.vertᴰ aᴰ bᴰ
  ⟜Functorᴰ aᴰ .F-homᴰ {xᴰ = bᴰ} {yᴰ = bᴰ'} fᴰ =
    ⟜ᴰ.ldaᴰ aᴰ bᴰ' (⟜ᴰ.appᴰ aᴰ bᴰ Cᴰ.⋆ᴰ fᴰ)
  ⟜Functorᴰ aᴰ .F-idᴰ {xᴰ = bᴰ} = Cᴰ.rectify $ Cᴰ.≡out $
    ⟜ueᴰ.cong-introᴰ aᴰ bᴰ
      (Cᴰ.⋆IdR _
      ∙ sym (Cᴰ.⟨ ∫F (_⊗ᴰ- Mᴰ aᴰ) .F-id ⟩⋆⟨⟩ ∙ Cᴰ.⋆IdL _))
    ∙ sym (⟜ᴰ.ηᴰ aᴰ bᴰ Cᴰ.idᴰ)
  ⟜Functorᴰ aᴰ .F-seqᴰ {xᴰ = bᴰ} {yᴰ = bᴰ'} {zᴰ = bᴰ''} fᴰ gᴰ =
    Cᴰ.rectify $ Cᴰ.≡out $
      ⟜ueᴰ.cong-introᴰ aᴰ bᴰ''
        (sym (Cᴰ.⋆Assoc _ _ _)
        ∙ Cᴰ.⟨ sym (⟜ᴰ.βᴰ aᴰ bᴰ' _) ⟩⋆⟨⟩
        ∙ Cᴰ.⋆Assoc _ _ _
        ∙ Cᴰ.⟨⟩⋆⟨ sym (⟜ᴰ.βᴰ aᴰ bᴰ'' _) ⟩
        ∙ sym (Cᴰ.⋆Assoc _ _ _)
        ∙ Cᴰ.⟨ sym (∫F (_⊗ᴰ- Mᴰ aᴰ) .F-seq _ _) ⟩⋆⟨⟩)
      ∙ sym (⟜ᴰ.ηᴰ aᴰ bᴰ'' _)

module _ {M : MonoidalCategory ℓC ℓC'} (⊸s : AllRightResiduals M)
  (Mᴰ : MonoidalCategoryᴰ M ℓCᴰ ℓCᴰ') (⊸sᴰ : AllRightResidualsᴰ Mᴰ ⊸s)
  where
  private
    module M = MonoidalCategory M
    module Mᴰ = MonoidalCategoryᴰ Mᴰ
    module Cᴰ = Fibers Mᴰ.Cᴰ
    module ⊸ᴰ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ]) =
      RightResidualᴰNotation (⊸s a b) (⊸sᴰ aᴰ bᴰ)
    module ⊸ueᴰ {a b} (aᴰ : Cᴰ.ob[ a ]) (bᴰ : Cᴰ.ob[ b ]) =
      UniversalElementᴰNotation Mᴰ.Cᴰ (reindPsh (-⊗_ M a) (M.C [-, b ]))
        (RightResidualᴰSpec Mᴰ aᴰ bᴰ) (⊸sᴰ aᴰ bᴰ)

  ⊸Functorᴰ : ∀ {a} → Cᴰ.ob[ a ] → Functorᴰ (⊸Functor M ⊸s a) Mᴰ.Cᴰ Mᴰ.Cᴰ
  ⊸Functorᴰ aᴰ .F-obᴰ bᴰ = ⊸ᴰ.vertᴰ aᴰ bᴰ
  ⊸Functorᴰ aᴰ .F-homᴰ {xᴰ = bᴰ} {yᴰ = bᴰ'} fᴰ =
    ⊸ᴰ.ldaᴰ aᴰ bᴰ' (⊸ᴰ.appᴰ aᴰ bᴰ Cᴰ.⋆ᴰ fᴰ)
  ⊸Functorᴰ aᴰ .F-idᴰ {xᴰ = bᴰ} = Cᴰ.rectify $ Cᴰ.≡out $
    ⊸ueᴰ.cong-introᴰ aᴰ bᴰ
      (Cᴰ.⋆IdR _
      ∙ sym (Cᴰ.⟨ ∫F (-⊗ᴰ_ Mᴰ aᴰ) .F-id ⟩⋆⟨⟩ ∙ Cᴰ.⋆IdL _))
    ∙ sym (⊸ᴰ.ηᴰ aᴰ bᴰ Cᴰ.idᴰ)
  ⊸Functorᴰ aᴰ .F-seqᴰ {xᴰ = bᴰ} {yᴰ = bᴰ'} {zᴰ = bᴰ''} fᴰ gᴰ =
    Cᴰ.rectify $ Cᴰ.≡out $
      ⊸ueᴰ.cong-introᴰ aᴰ bᴰ''
        (sym (Cᴰ.⋆Assoc _ _ _)
        ∙ Cᴰ.⟨ sym (⊸ᴰ.βᴰ aᴰ bᴰ' _) ⟩⋆⟨⟩
        ∙ Cᴰ.⋆Assoc _ _ _
        ∙ Cᴰ.⟨⟩⋆⟨ sym (⊸ᴰ.βᴰ aᴰ bᴰ'' _) ⟩
        ∙ sym (Cᴰ.⋆Assoc _ _ _)
        ∙ Cᴰ.⟨ sym (∫F (-⊗ᴰ_ Mᴰ aᴰ) .F-seq _ _) ⟩⋆⟨⟩)
      ∙ sym (⊸ᴰ.ηᴰ aᴰ bᴰ'' _)
