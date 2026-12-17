{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Base where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.ChosenReind using (module ChosenReindCategoryᴰ)
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Codomain.Base

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

open Functor

module CodomainAlongNotation {M : Category ℓM ℓM'} {N : Category ℓN ℓN'}
  (W : Functor M N) where
  private
    module M = Category M
    module N = Category N

  Cᴰ : Categoryᴰ M (ℓ-max ℓN ℓN') (ℓ-max ℓN' ℓN')
  Cᴰ = ChosenReindCategoryᴰ.Cᴰ (reindexChosenReind (CodomainReind N) W)
  module Cᴰ = Categoryᴰ Cᴰ
  module Cᴰf = Fibers Cᴰ
  module Cᴰf^op = Fibers (Cᴰ ^opᴰ)

  Cᴰ≡ : ∀ {x y} {f g : M [ x , y ]} (q : f ≡ g) {P Q}
    {φ : Cᴰ.Hom[ f ][ P , Q ]} {ψ : Cᴰ.Hom[ g ][ P , Q ]}
    → φ .fst ≡ ψ .fst → PathP (λ i → Cᴰ.Hom[ q i ][ P , Q ]) φ ψ
  Cᴰ≡ q = Codomain≡ N (cong (W ⟪_⟫) q)

  Cᴰ^op≡ : ∀ {x y} {f g : M [ x , y ]} (q : f ≡ g) {P Q}
    {φ : (Cᴰ ^opᴰ) .Categoryᴰ.Hom[_][_,_] f Q P}
    {ψ : (Cᴰ ^opᴰ) .Categoryᴰ.Hom[_][_,_] g Q P}
    → φ .fst ≡ ψ .fst
    → PathP (λ i → (Cᴰ ^opᴰ) .Categoryᴰ.Hom[_][_,_] (q i) Q P) φ ψ
  Cᴰ^op≡ q = Codomain≡ N (cong (W ⟪_⟫) q)

  reind-fst : ∀ {x y} {f g : M [ x , y ]} {P Q} (e : f ≡ g)
    (φ : Cᴰ.Hom[ f ][ P , Q ]) → Cᴰf.reind e φ .fst ≡ φ .fst
  reind-fst e φ = cong (λ z → z .snd .fst) (sym (Cᴰf.reind-filler e))

  reind^op-fst : ∀ {x y} {f g : M [ x , y ]} {P Q} (e : f ≡ g)
    (φ : Cᴰ.Hom[ f ][ Q , P ]) → Cᴰf^op.reind e φ .fst ≡ φ .fst
  reind^op-fst e φ = cong (λ z → z .snd .fst) (sym (Cᴰf^op.reind-filler e))

  W-seq : ∀ {x y z} (f : M [ x , y ]) (g : M [ y , z ])
    → W ⟪ f ⟫ N.⋆ W ⟪ g ⟫ ≡ W ⟪ f M.⋆ g ⟫
  W-seq f g = sym (W .F-seq f g)
