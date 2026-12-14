{-# OPTIONS --lossy-unification #-}
{- The inverse of roll for (displayed) initial algebras -}
module Cubical.Categories.Displayed.Limits.InitialAlgebra.Unroll where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.TotalCategory
open import Cubical.Categories.Displayed.Instances.FunctorAlgebras
open import Cubical.Categories.Displayed.Limits.InitialAlgebra

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open isIso

module _ {C : Category ℓC ℓC'} {F : Functor C C} (μF : InitialAlgebra F) where
  private
    module C = Category C
    module F = Functor F
    module μF = InitialAlgebraNotation μF

  unrolled : Algebra F
  unrolled .fst = F.F-ob μF.μF-carrier
  unrolled .snd = F.F-hom μF.in-alg

  unrollHom : ALG F [ μF.μF , unrolled ]
  unrollHom = μF.fold unrolled

  rollHom : ALG F [ unrolled , μF.μF ]
  rollHom .fst = μF.in-alg
  rollHom .snd = refl

  unroll : C [ μF.μF-carrier , F.F-ob μF.μF-carrier ]
  unroll = unrollHom .fst

  unroll-roll : unroll C.⋆ μF.in-alg ≡ C.id
  unroll-roll = cong fst (μF.fold-unique (unrollHom ⋆⟨ ALG F ⟩ rollHom) (ALG F .Category.id))

  roll-unroll : μF.in-alg C.⋆ unroll ≡ C.id
  roll-unroll = unrollHom .snd ∙ sym (F.F-seq _ _) ∙ cong F.F-hom unroll-roll ∙ F.F-id

  roll-isIso : isIso C μF.in-alg
  roll-isIso .inv = unroll
  roll-isIso .sec = unroll-roll
  roll-isIso .ret = roll-unroll

  unroll≡inv : (i : isIso C μF.in-alg) → unroll ≡ i .inv
  unroll≡inv i = sym (C.⋆IdR _) ∙ cong (unroll C.⋆_) (sym (i .ret)) ∙ sym (C.⋆Assoc _ _ _)
    ∙ cong (C._⋆ i .inv) unroll-roll ∙ C.⋆IdL _

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {F : Functor C C}
  {Fᴰ : Functorᴰ F Cᴰ Cᴰ} (μF : InitialAlgebra F) (μFᴰ : InitialAlgebraᴰ Fᴰ μF)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module μF = InitialAlgebraNotation μF
    module μFᴰ = InitialAlgebraᴰNotation μF μFᴰ
    module ∫F = Functor (∫F Fᴰ)
    module AO = Categoryᴰ (AlgebrasOver Fᴰ)

  unrolledᴰ : Categoryᴰ.ob[_] (AlgebrasOver Fᴰ) (unrolled μF)
  unrolledᴰ .fst = Fᴰ .Functorᴰ.F-obᴰ μFᴰ.carrierᴰ
  unrolledᴰ .snd = Fᴰ .Functorᴰ.F-homᴰ μFᴰ.rollᴰ

  private
    unrollHomᴰ : AlgebrasOver Fᴰ [ unrollHom μF ][ μFᴰ .fst , unrolledᴰ ]
    unrollHomᴰ = μFᴰ.foldᴰ unrolledᴰ

    rollHomᴰ : AlgebrasOver Fᴰ [ rollHom μF ][ unrolledᴰ , μFᴰ .fst ]
    rollHomᴰ .fst = μFᴰ.rollᴰ
    rollHomᴰ .snd = refl

    unrollᴰ' : Cᴰ [ unroll μF ][ μFᴰ.carrierᴰ , Fᴰ .Functorᴰ.F-obᴰ μFᴰ.carrierᴰ ]
    unrollᴰ' = unrollHomᴰ .fst

    endo : (unrollHom μF ⋆⟨ ALG F ⟩ rollHom μF , unrollHomᴰ AO.⋆ᴰ rollHomᴰ)
      ≡ (ALG F .Category.id , AO.idᴰ)
    endo = μFᴰ.foldᴰ-unique {f = unrollHom μF ⋆⟨ ALG F ⟩ rollHom μF} (unrollHomᴰ AO.⋆ᴰ rollHomᴰ)
      ∙ sym (μFᴰ.foldᴰ-unique {f = ALG F .Category.id} AO.idᴰ)

    unroll-rollᴰ : (unrollᴰ' Cᴰ.⋆ᴰ μFᴰ.rollᴰ) Cᴰ.∫≡ Cᴰ.idᴰ
    unroll-rollᴰ i = endo i .fst .fst , endo i .snd .fst

    roll-unrollᴰ : (μFᴰ.rollᴰ Cᴰ.⋆ᴰ unrollᴰ') Cᴰ.∫≡ Cᴰ.idᴰ
    roll-unrollᴰ = Cᴰ.≡in (unrollHomᴰ .snd)
      ∙ sym (∫F.F-seq _ _)
      ∙ cong ∫F.F-hom unroll-rollᴰ
      ∙ ∫F.F-id

  module _ (i : isIso C μF.in-alg) where
    private
      q : unroll μF ≡ i .inv
      q = unroll≡inv μF i

    roll-isIsoᴰ : isIsoᴰ Cᴰ i μFᴰ.rollᴰ
    roll-isIsoᴰ .isIsoᴰ.invᴰ = Cᴰ.reind q unrollᴰ'
    roll-isIsoᴰ .isIsoᴰ.secᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.⟨ sym (Cᴰ.reind-filler q) ⟩⋆⟨⟩ ∙ unroll-rollᴰ
    roll-isIsoᴰ .isIsoᴰ.retᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.reind-filler q) ⟩ ∙ roll-unrollᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {a b : Category.ob C}
  {f : C [ a , b ]} {i : isIso C f} {aᴰ : Categoryᴰ.ob[_] Cᴰ a}
  {bᴰ : Categoryᴰ.ob[_] Cᴰ b} {fᴰ : Cᴰ [ f ][ aᴰ , bᴰ ]}
  (fᴰ-isIso : isIsoᴰ Cᴰ i fᴰ)
  where
  private
    module Cᴰ = Fibers Cᴰ
    module fᴰ = isIsoᴰ fᴰ-isIso

  module _ (gᴰ : Cᴰ [ i .inv ][ bᴰ , aᴰ ])
    (gᴰ-secᴰ : PathP (λ j → Cᴰ [ i .sec j ][ bᴰ , bᴰ ]) (gᴰ Cᴰ.⋆ᴰ fᴰ) Cᴰ.idᴰ)
    where
    private
      gᴰ≡invᴰ : gᴰ Cᴰ.∫≡ fᴰ.invᴰ
      gᴰ≡invᴰ = sym (Cᴰ.⋆IdR _)
        ∙ Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.≡in fᴰ.retᴰ) ⟩
        ∙ sym (Cᴰ.⋆Assoc _ _ _)
        ∙ Cᴰ.⟨ Cᴰ.≡in gᴰ-secᴰ ⟩⋆⟨⟩
        ∙ Cᴰ.⋆IdL _

    sectionIsoᴰ : isIsoᴰ Cᴰ i fᴰ
    sectionIsoᴰ .isIsoᴰ.invᴰ = gᴰ
    sectionIsoᴰ .isIsoᴰ.secᴰ = gᴰ-secᴰ
    sectionIsoᴰ .isIsoᴰ.retᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.⟨⟩⋆⟨ gᴰ≡invᴰ ⟩ ∙ Cᴰ.≡in fᴰ.retᴰ
