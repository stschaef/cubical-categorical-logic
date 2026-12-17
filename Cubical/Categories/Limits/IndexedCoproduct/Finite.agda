{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedCoproduct.Finite where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Limits.IndexedProduct.Finite

private
  variable
    ℓC ℓC' ℓ : Level

module _ {C : Category ℓC ℓC'} (⊕s : IndexedCoproducts C ℓ) where
  IndexedCoproducts→Initial' : Initial' C
  IndexedCoproducts→Initial' = IndexedProducts→Terminal' ⊕s

  IndexedCoproducts→BinCoproducts : BinProducts (C ^op)
  IndexedCoproducts→BinCoproducts = IndexedProducts→BinProducts ⊕s
