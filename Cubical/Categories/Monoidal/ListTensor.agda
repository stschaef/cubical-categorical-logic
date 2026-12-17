{-# OPTIONS --lossy-unification #-}
-- The tensor of a list of objects, indexed by A so that ⨂[ x ∷ xs ] is A x ⊗ ⨂[ xs ] on the nose
module Cubical.Categories.Monoidal.ListTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation using (module NatIso)
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Properties using (id⊗-seq)

private
  variable
    ℓC ℓC' ℓX : Level

module ListTensor (M : MonoidalCategory ℓC ℓC') {X : Type ℓX}
  (A : X → MonoidalCategory.ob M) where
  private
    module M = MonoidalCategory M
  open M using (ob ; unit ; _⊗_ ; _⊗ₕ_ ; id ; _⋆_)
  open isIso

  ⨂[_] : List X → ob
  ⨂[ [] ] = unit
  ⨂[ x ∷ xs ] = A x ⊗ ⨂[ xs ]

  ⨂fold : ∀ {B} → M.C [ unit , B ] → (∀ x → M.C [ A x ⊗ B , B ])
    → ∀ xs → M.C [ ⨂[ xs ] , B ]
  ⨂fold n c [] = n
  ⨂fold n c (x ∷ xs) = (id ⊗ₕ ⨂fold n c xs) ⋆ c x

  ⨂split : ∀ xs ys → M.C [ ⨂[ xs ++ ys ] , ⨂[ xs ] ⊗ ⨂[ ys ] ]
  ⨂split [] ys = M.η⁻¹⟨ ⨂[ ys ] ⟩
  ⨂split (x ∷ xs) ys = (id ⊗ₕ ⨂split xs ys) ⋆ M.α⟨ A x , ⨂[ xs ] , ⨂[ ys ] ⟩

  ⨂join : ∀ xs ys → M.C [ ⨂[ xs ] ⊗ ⨂[ ys ] , ⨂[ xs ++ ys ] ]
  ⨂join [] ys = M.η⟨ ⨂[ ys ] ⟩
  ⨂join (x ∷ xs) ys = M.α⁻¹⟨ A x , ⨂[ xs ] , ⨂[ ys ] ⟩ ⋆ (id ⊗ₕ ⨂join xs ys)

  ⨂join-split : ∀ xs ys → ⨂join xs ys ⋆ ⨂split xs ys ≡ id
  ⨂join-split [] ys = M.η .NatIso.nIso _ .ret
  ⨂join-split (x ∷ xs) ys =
    M.⋆Assoc _ _ _
    ∙ cong (M.α⁻¹⟨ _ , _ , _ ⟩ ⋆_)
      ( sym (M.⋆Assoc _ _ _)
      ∙ cong (_⋆ M.α⟨ _ , _ , _ ⟩)
          (sym (id⊗-seq M _ _) ∙ cong (id ⊗ₕ_) (⨂join-split xs ys)
          ∙ M.─⊗─ .Functor.F-id)
      ∙ M.⋆IdL _)
    ∙ M.α .NatIso.nIso _ .sec

  ⨂split-join : ∀ xs ys → ⨂split xs ys ⋆ ⨂join xs ys ≡ id
  ⨂split-join [] ys = M.η .NatIso.nIso _ .sec
  ⨂split-join (x ∷ xs) ys =
    M.⋆Assoc _ _ _
    ∙ cong ((id ⊗ₕ ⨂split xs ys) ⋆_)
      ( sym (M.⋆Assoc _ _ _)
      ∙ cong (_⋆ (id ⊗ₕ ⨂join xs ys)) (M.α .NatIso.nIso _ .ret)
      ∙ M.⋆IdL _)
    ∙ sym (id⊗-seq M _ _) ∙ cong (id ⊗ₕ_) (⨂split-join xs ys)
    ∙ M.─⊗─ .Functor.F-id

  ⨂++ : ∀ xs ys → CatIso M.C ⨂[ xs ++ ys ] (⨂[ xs ] ⊗ ⨂[ ys ])
  ⨂++ xs ys = ⨂split xs ys , isiso (⨂join xs ys) (⨂join-split xs ys) (⨂split-join xs ys)
