{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.RightAdjointD
  where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Adjoint.UniversalElements
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Reindex
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓN ℓN' ℓL ℓL' ℓNᴰ ℓNᴰ' ℓLᴰ ℓLᴰ' : Level

open Functorᴰ

module _ {N : Category ℓN ℓN'} {L : Category ℓL ℓL'} {F : Functor N L}
  {Nᴰ : Categoryᴰ N ℓNᴰ ℓNᴰ'} {Lᴰ : Categoryᴰ L ℓLᴰ ℓLᴰ'}
  (Fᴰ : Functorᴰ F Nᴰ Lᴰ) where
  private
    module Lᴰ = Fibers Lᴰ

  module _ {a : L .Category.ob} (aᴰ : Lᴰ.ob[ a ]) where
    RightAdjointᴰSpec : Presheafᴰ (reindPsh F (L [-, a ])) Nᴰ ℓLᴰ'
    RightAdjointᴰSpec = reindPsh (_/Fᴰ_ {F = F} Fᴰ idPshHom) (Lᴰ [-][-, aᴰ ])

    RightAdjointAtᴰ : RightAdjointAt F a → Type _
    RightAdjointAtᴰ =
      UniversalElementᴰ Nᴰ (reindPsh F (L [-, a ])) RightAdjointᴰSpec

  RightAdjointᴰ : RightAdjoint F → Type _
  RightAdjointᴰ G = ∀ {a} (aᴰ : Lᴰ.ob[ a ]) → RightAdjointAtᴰ aᴰ (G a)

module RightAdjointᴰNotation
  {N : Category ℓN ℓN'} {L : Category ℓL ℓL'} {F : Functor N L}
  {Nᴰ : Categoryᴰ N ℓNᴰ ℓNᴰ'} {Lᴰ : Categoryᴰ L ℓLᴰ ℓLᴰ'}
  {Fᴰ : Functorᴰ F Nᴰ Lᴰ} {a} {aᴰ}
  (Ga : RightAdjointAt F a) (Gᴰaᴰ : RightAdjointAtᴰ Fᴰ aᴰ Ga)
  where
  private
    module N = Category N
    module L = Category L
    module Nᴰ = Fibers Nᴰ
    module Lᴰ = Fibers Lᴰ
    module Ga = UniversalElementNotation Ga
    module ueᴰ = UniversalElementᴰNotation Nᴰ (reindPsh F (L [-, a ]))
      (RightAdjointᴰSpec Fᴰ aᴰ) Gᴰaᴰ

  vertᴰ : Nᴰ.ob[ Ga.vertex ]
  vertᴰ = Gᴰaᴰ .fst

  appᴰ : Lᴰ [ Ga.element ][ Fᴰ .F-obᴰ vertᴰ , aᴰ ]
  appᴰ = ueᴰ.elementᴰ

  ldaᴰ : ∀ {Γ}{Γᴰ : Nᴰ.ob[ Γ ]}{f : L [ F ⟅ Γ ⟆ , a ]}
    → Lᴰ [ f ][ Fᴰ .F-obᴰ Γᴰ , aᴰ ]
    → Nᴰ [ Ga.intro f ][ Γᴰ , vertᴰ ]
  ldaᴰ = ueᴰ.introᴰ

  βᴰ : ∀ {Γ}{Γᴰ : Nᴰ.ob[ Γ ]}{f : L [ F ⟅ Γ ⟆ , a ]}
    → (fᴰ : Lᴰ [ f ][ Fᴰ .F-obᴰ Γᴰ , aᴰ ])
    → (Fᴰ .F-homᴰ (ldaᴰ fᴰ) Lᴰ.⋆ᴰ appᴰ) Lᴰ.∫≡ fᴰ
  βᴰ fᴰ = Lᴰ.reind-filler _ ∙ Lᴰ.≡in (ueᴰ.βᴰ fᴰ)

  ηᴰ : ∀ {Γ}{Γᴰ : Nᴰ.ob[ Γ ]}{f : N [ Γ , Ga.vertex ]}
    → (fᴰ : Nᴰ [ f ][ Γᴰ , vertᴰ ])
    → fᴰ Nᴰ.∫≡ ldaᴰ (Fᴰ .F-homᴰ fᴰ Lᴰ.⋆ᴰ appᴰ)
  ηᴰ fᴰ = Nᴰ.≡in (ueᴰ.ηᴰ fᴰ) ∙ ueᴰ.cong-introᴰ (sym (Lᴰ.reind-filler _))
