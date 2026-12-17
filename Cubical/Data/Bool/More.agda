module Cubical.Data.Bool.More where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary.Base using (Discrete)
open import Cubical.Relation.Nullary.Properties using (isoPresDiscrete)

private
  variable
    ℓ ℓA : Level

elimBool* : {A : Bool* {ℓ} → Type ℓA} → A true* → A false* → ∀ b → A b
elimBool* a a' (lift true) = a
elimBool* a a' (lift false) = a'

binaryFamily : {A : Type ℓA} → A → A → Bool* {ℓ} → A
binaryFamily {A = A} = elimBool* {A = λ _ → A}

binPath : {A : Bool* {ℓ} → Type ℓA} {h k : ∀ b → A b}
  → h true* ≡ k true* → h false* ≡ k false* → ∀ b → h b ≡ k b
binPath {h = h} {k = k} = elimBool* {A = λ b → h b ≡ k b}

Bool*Set : hSet ℓ
Bool*Set = Bool* , isOfHLevelLift 2 isSetBool

open Iso

Bool*ΠIso : {A : Bool* {ℓ} → Type ℓA} → Iso (∀ b → A b) (A true* × A false*)
Bool*ΠIso .fun p = p true* , p false*
Bool*ΠIso .inv (a , a') = elimBool* a a'
Bool*ΠIso .sec _ = refl
Bool*ΠIso .ret p = funExt λ where
  (lift true) → refl
  (lift false) → refl

discreteBool* : Discrete (Bool* {ℓ})
discreteBool* = isoPresDiscrete LiftIso _≟_
