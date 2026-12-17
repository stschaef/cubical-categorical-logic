module Cubical.Categories.Monoidal.Instances.Sets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Residual
open import Cubical.Categories.Presheaf.Representable

open Functor
open NatTrans
open NatIso
open isIso
open MonoidalCategory
open MonoidalStr
open TensorStr

module _ (ℓ : Level) where
  ×SET : Functor (SET ℓ ×C SET ℓ) (SET ℓ)
  ×SET .F-ob (X , Y) = (⟨ X ⟩ × ⟨ Y ⟩) , isSet× (X .snd) (Y .snd)
  ×SET .F-hom (f , g) z = f (z .fst) , g (z .snd)
  ×SET .F-id = refl
  ×SET .F-seq _ _ = refl

  SETMonoidal : MonoidalCategory (ℓ-suc ℓ) ℓ
  SETMonoidal .C = SET ℓ
  SETMonoidal .monstr .tenstr .─⊗─ = ×SET
  SETMonoidal .monstr .tenstr .unit = Unit* , isSetUnit*
  SETMonoidal .monstr .α .trans .N-ob _ z =
    (z .fst , z .snd .fst) , z .snd .snd
  SETMonoidal .monstr .α .trans .N-hom _ = refl
  SETMonoidal .monstr .α .nIso _ .inv z = z .fst .fst , z .fst .snd , z .snd
  SETMonoidal .monstr .α .nIso _ .sec = refl
  SETMonoidal .monstr .α .nIso _ .ret = refl
  SETMonoidal .monstr .η .trans .N-ob _ = snd
  SETMonoidal .monstr .η .trans .N-hom _ = refl
  SETMonoidal .monstr .η .nIso _ .inv x = tt* , x
  SETMonoidal .monstr .η .nIso _ .sec = refl
  SETMonoidal .monstr .η .nIso _ .ret = refl
  SETMonoidal .monstr .ρ .trans .N-ob _ = fst
  SETMonoidal .monstr .ρ .trans .N-hom _ = refl
  SETMonoidal .monstr .ρ .nIso _ .inv x = x , tt*
  SETMonoidal .monstr .ρ .nIso _ .sec = refl
  SETMonoidal .monstr .ρ .nIso _ .ret = refl
  SETMonoidal .monstr .pentagon _ _ _ _ = refl
  SETMonoidal .monstr .triangle _ _ = refl

  open UniversalElement

  RightResidualsSET : AllRightResiduals SETMonoidal
  RightResidualsSET a b .vertex = (⟨ a ⟩ → ⟨ b ⟩) , isSet→ (b .snd)
  RightResidualsSET a b .element z = z .fst (z .snd)
  RightResidualsSET a b .universal Γ = isIsoToIsEquiv
    ((λ h γ x → h (γ , x)) , (λ _ → refl) , (λ _ → refl))

  LeftResidualsSET : AllLeftResiduals SETMonoidal
  LeftResidualsSET a b .vertex = (⟨ a ⟩ → ⟨ b ⟩) , isSet→ (b .snd)
  LeftResidualsSET a b .element z = z .snd (z .fst)
  LeftResidualsSET a b .universal Γ = isIsoToIsEquiv
    ((λ h γ x → h (x , γ)) , (λ _ → refl) , (λ _ → refl))
