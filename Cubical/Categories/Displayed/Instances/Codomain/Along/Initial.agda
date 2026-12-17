{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Instances.Codomain.Along.Initial where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.ChosenReind using (module ChosenReindCategoryᴰ)
open import Cubical.Categories.Displayed.Instances.Reindex.ChosenReind
open import Cubical.Categories.Displayed.Instances.Reindex.Cartesian
open import Cubical.Categories.Displayed.Instances.Codomain.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Colimits

private
  variable
    ℓB ℓB' ℓC ℓC' : Level

open UniversalElement

module _ {B : Category ℓB ℓB'} {C : Category ℓC ℓC'} (G : Functor B C)
  (initC : Initial' C) (initB : Initial' B) where

  InitialᴰCodomainAlong :
    Initialᴰ (ChosenReindCategoryᴰ.Cᴰ (reindexChosenReind (CodomainReind C) G)) initB
  InitialᴰCodomainAlong =
    Terminalⱽ→ᴰ _ initB
      (reindexInitialⱽ (CodomainReind C) G (initB .vertex)
        (InitialsⱽCodomain initC (G ⟅ initB .vertex ⟆)))
