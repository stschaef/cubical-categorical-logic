{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Monoidal.Residual where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Monoidal.Dual

private
  variable
    ℓC ℓC' : Level

module _ (M : MonoidalCategory ℓC ℓC') where
  private
    module M = MonoidalCategory M

  -⊗_ : M.ob → Functor M.C M.C
  -⊗ a = M.─⊗─ ∘F linj M.C M.C a

  _⊗- : M.ob → Functor M.C M.C
  a ⊗- = M.─⊗─ ∘F rinj M.C M.C a

  RightResidual : (a b : M.ob) → Type _
  RightResidual a b = UniversalElement M.C (reindPsh (-⊗ a) (M.C [-, b ]))

  LeftResidual : (a b : M.ob) → Type _
  LeftResidual a b = UniversalElement M.C (reindPsh (a ⊗-) (M.C [-, b ]))

  AllRightResiduals : Type _
  AllRightResiduals = ∀ a b → RightResidual a b

  AllLeftResiduals : Type _
  AllLeftResiduals = ∀ a b → LeftResidual a b

module RightResidualNotation {M : MonoidalCategory ℓC ℓC'} {a b}
  (a⊸b : RightResidual M a b) where
  private
    module M = MonoidalCategory M
  module ⊸ue = UniversalElementNotation a⊸b
  open ⊸ue

  vert : M.ob
  vert = vertex

  app : M.C [ vert M.⊗ a , b ]
  app = element

  lda : ∀ {Γ} → M.C [ Γ M.⊗ a , b ] → M.C [ Γ , vert ]
  lda = intro

module LeftResidualNotation {M : MonoidalCategory ℓC ℓC'} {a b}
  (b⟜a : LeftResidual M a b) where
  private
    module M = MonoidalCategory M
  module ⟜ue = UniversalElementNotation b⟜a
  open ⟜ue

  vert : M.ob
  vert = vertex

  app : M.C [ a M.⊗ vert , b ]
  app = element

  lda : ∀ {Γ} → M.C [ a M.⊗ Γ , b ] → M.C [ Γ , vert ]
  lda = intro

module RightResidualsNotation {M : MonoidalCategory ℓC ℓC'}
  (residuals : AllRightResiduals M) where
  private
    module M = MonoidalCategory M

  _⊸_ : M.ob → M.ob → M.ob
  a ⊸ b = residuals a b .UniversalElement.vertex

  module _ {a b : M.ob} where
    open RightResidualNotation (residuals a b) hiding (vert; module ⊸ue) public

  module ⊸ue a b = RightResidualNotation.⊸ue (residuals a b)

module LeftResidualsNotation {M : MonoidalCategory ℓC ℓC'}
  (residuals : AllLeftResiduals M) where
  private
    module M = MonoidalCategory M

  _⟜_ : M.ob → M.ob → M.ob
  b ⟜ a = residuals a b .UniversalElement.vertex

  module _ {a b : M.ob} where
    open LeftResidualNotation (residuals a b) hiding (vert; module ⟜ue) public

  module ⟜ue a b = LeftResidualNotation.⟜ue (residuals a b)

open UniversalElement

module _ {M : MonoidalCategory ℓC ℓC'} where
  ⊸s→⟜s^co : AllRightResiduals M → AllLeftResiduals (M ^co)
  ⊸s→⟜s^co ⊸s a b .vertex = ⊸s a b .vertex
  ⊸s→⟜s^co ⊸s a b .element = ⊸s a b .element
  ⊸s→⟜s^co ⊸s a b .universal = ⊸s a b .universal

  ⟜s→⊸s^co : AllLeftResiduals M → AllRightResiduals (M ^co)
  ⟜s→⊸s^co ⟜s a b .vertex = ⟜s a b .vertex
  ⟜s→⊸s^co ⟜s a b .element = ⟜s a b .element
  ⟜s→⊸s^co ⟜s a b .universal = ⟜s a b .universal

open Functor

module _ (M : MonoidalCategory ℓC ℓC') (⟜s : AllLeftResiduals M) where
  private
    module M = MonoidalCategory M
    module ⟜ (a b : M.ob) = LeftResidualNotation (⟜s a b)
    module ⟜ue (a b : M.ob) = UniversalElementNotation (⟜s a b)

  ⟜Functor : M.ob → Functor M.C M.C
  ⟜Functor a .F-ob b = ⟜.vert a b
  ⟜Functor a .F-hom {x = b} {y = b'} f = ⟜.lda a b' (⟜.app a b M.⋆ f)
  ⟜Functor a .F-id {x = b} = ⟜ue.intro≡ a b
    (M.⋆IdR _ ∙ sym (cong (M._⋆ ⟜.app a b) ((_⊗- M a) .F-id) ∙ M.⋆IdL _))
  ⟜Functor a .F-seq {x = b} {y = b'} {z = b''} f g = ⟜ue.intro≡ a b''
    (sym (M.⋆Assoc _ _ _)
    ∙ cong (M._⋆ g) (sym (⟜ue.β a b'))
    ∙ M.⋆Assoc _ _ _
    ∙ cong ((_⊗- M a) .F-hom (⟜.lda a b' (⟜.app a b M.⋆ f)) M.⋆_)
      (sym (⟜ue.β a b''))
    ∙ sym (M.⋆Assoc _ _ _)
    ∙ cong (M._⋆ ⟜.app a b'') (sym ((_⊗- M a) .F-seq _ _)))

module _ (M : MonoidalCategory ℓC ℓC') (⊸s : AllRightResiduals M) where
  private
    module M = MonoidalCategory M

  ⊸Functor : M.ob → Functor M.C M.C
  ⊸Functor = ⟜Functor (M ^co) (⊸s→⟜s^co ⊸s)
