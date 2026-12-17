{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.IndexedProduct.Finite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Bool.More
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.HSet

open import Cubical.Categories.Category
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed

private
  variable
    ℓC ℓC' ℓ : Level

open UniversalElement
open Iso

module _ {C : Category ℓC ℓC'} (&s : IndexedProducts C ℓ) where
  private
    module C = Category C
    module Π⊥ = ΠTyNotation ⊥.elim* (&s ⊥*Set ⊥.elim*)
    module Π2 (c c' : C.ob) =
      ΠTyNotation (binaryFamily c c') (&s Bool*Set (binaryFamily c c'))

  IndexedProducts→Terminal' : Terminal' C
  IndexedProducts→Terminal' .vertex = &s ⊥*Set ⊥.elim* .vertex
  IndexedProducts→Terminal' .element = tt
  IndexedProducts→Terminal' .universal Γ = isIsoToIsEquiv
    ( (λ _ → Π⊥.lda ⊥.elim*)
    , (λ _ → refl)
    , λ f → sym (Π⊥.Πη f ∙ cong Π⊥.lda (funExt λ ())))

  IndexedProducts→BinProducts : BinProducts C
  IndexedProducts→BinProducts (c , c') .vertex =
    &s Bool*Set (binaryFamily c c') .vertex
  IndexedProducts→BinProducts (c , c') .element =
    Π2.app c c' true* , Π2.app c c' false*
  IndexedProducts→BinProducts (c , c') .universal Γ = isIsoToIsEquiv
    ( (λ (f , g) → Π2.lda c c' (elimBool* f g))
    , (λ (f , g) → ΣPathP
        (Π2.Πβ c c' (elimBool* f g) true* , Π2.Πβ c c' (elimBool* f g) false*))
    , λ h → sym (Π2.Πη c c' h ∙ cong (Π2.lda c c') (sym (Bool*ΠIso .ret _))))
