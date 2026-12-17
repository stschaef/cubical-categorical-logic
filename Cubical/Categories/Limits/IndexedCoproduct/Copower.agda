{-# OPTIONS --lossy-unification #-}
-- Copowers X · c = ⊕[ x ∈ X ] c, left adjoint to the hom-set C [ c , - ]
module Cubical.Categories.Limits.IndexedCoproduct.Copower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Adjoint.UniversalElements using (RightAdjoint)

private
  variable
    ℓC ℓC' : Level

open Functor
open UniversalElement
open isIso

module _ {C : Category ℓC ℓC'} (⊕s : IndexedCoproducts C ℓC') (c : C .Category.ob)
  where
  private
    module C = Category C
    module ⊕ (X : hSet ℓC') = ⊕TyNotation (λ (_ : ⟨ X ⟩) → c) (⊕s X (λ _ → c))

  CopowerF : Functor (SET ℓC') C
  CopowerF .F-ob X = ⊕.vert X
  CopowerF .F-hom {X} {Y} f = ⊕.case X λ x → ⊕.inj Y (f x)
  CopowerF .F-id {X} = cong (⊕.case X) (funExt λ x → sym (C.⋆IdR _))
    ∙ sym (⊕.⊕η X C.id)
  CopowerF .F-seq {X} {Y} {Z} f g =
    cong (⊕.case X) (funExt λ x → sym (⊕.⊕β Y k (f x))
      ∙ cong (C._⋆ ⊕.case Y k) (sym (⊕.⊕β X h x)) ∙ C.⋆Assoc _ _ _)
    ∙ sym (⊕.⊕η X (⊕.case X h C.⋆ ⊕.case Y k))
    where
    h = λ x → ⊕.inj Y (f x)
    k = λ y → ⊕.inj Z (g y)

  HomRightAdjoint : RightAdjoint CopowerF
  HomRightAdjoint A .vertex = C [ c , A ] , C.isSetHom
  HomRightAdjoint A .element = ⊕.case (C [ c , A ] , C.isSetHom) λ f → f
  HomRightAdjoint A .universal X = isIsoToIsEquiv
    ( (λ h x → ⊕.inj X x C.⋆ h)
    , (λ h → ⊕.⊕η X _
        ∙ cong (⊕.case X) (funExt λ x →
            sym (C.⋆Assoc _ _ _)
            ∙ cong (C._⋆ ⊕.case H (λ f → f))
                (⊕.⊕β X (λ x → ⊕.inj H (⊕.inj X x C.⋆ h)) x)
            ∙ ⊕.⊕β H (λ f → f) _)
        ∙ sym (⊕.⊕η X h))
    , λ g → funExt λ x → sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ ⊕.case H (λ f → f)) (⊕.⊕β X (λ x → ⊕.inj H (g x)) x)
        ∙ ⊕.⊕β H (λ f → f) (g x))
    where
    H : hSet ℓC'
    H = C [ c , A ] , C.isSetHom

  CopowerUnit : CatIso C c (CopowerF ⟅ Unit* , isSetUnit* ⟆)
  CopowerUnit .fst = ⊕.inj (Unit* , isSetUnit*) tt*
  CopowerUnit .snd .inv = ⊕.case (Unit* , isSetUnit*) λ _ → C.id
  CopowerUnit .snd .sec = ⊕.⊕η (Unit* , isSetUnit*) _
    ∙ cong (⊕.case (Unit* , isSetUnit*)) (funExt λ _ →
        sym (C.⋆Assoc _ _ _)
        ∙ cong (C._⋆ ⊕.inj (Unit* , isSetUnit*) tt*)
            (⊕.⊕β (Unit* , isSetUnit*) _ tt*)
        ∙ C.⋆IdL _ ∙ sym (C.⋆IdR _))
    ∙ sym (⊕.⊕η (Unit* , isSetUnit*) C.id)
  CopowerUnit .snd .ret = ⊕.⊕β (Unit* , isSetUnit*) _ tt*
