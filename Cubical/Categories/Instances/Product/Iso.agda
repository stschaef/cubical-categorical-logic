-- TODO upstream to ccl
module Cubical.Categories.Instances.Product.Iso where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Product

private
  variable
    ℓA ℓC ℓC' : Level

open isIso

module _ {A : Type ℓA} {catC : A → Category ℓC ℓC'}
  {c c' : ΠC A catC .Category.ob} where
  CatIsoΠ : (∀ a → CatIso (catC a) (c a) (c' a)) → CatIso (ΠC A catC) c c'
  CatIsoΠ e .fst a = e a .fst
  CatIsoΠ e .snd .inv a = e a .snd .inv
  CatIsoΠ e .snd .sec = funExt λ a → e a .snd .sec
  CatIsoΠ e .snd .ret = funExt λ a → e a .snd .ret
