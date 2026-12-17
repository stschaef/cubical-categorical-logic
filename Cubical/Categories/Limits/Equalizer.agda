{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Limits.Equalizer where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Constructions.Equalizer

private
  variable
    ℓC ℓC' : Level

module _ (C : Category ℓC ℓC') where
  private
    module C = Category C

  EqualizerSpec : ∀ {a b} (f g : C [ a , b ]) → Presheaf C ℓC'
  EqualizerSpec {b = b} f g = EqualizerPsh (yoRec (C [-, b ]) f)
    (yoRec (C [-, b ]) g)

  Equalizer : ∀ {a b} (f g : C [ a , b ]) → Type _
  Equalizer f g = UniversalElement C (EqualizerSpec f g)

  Equalizers : Type _
  Equalizers = ∀ {a b} (f g : C [ a , b ]) → Equalizer f g

module EqualizerNotation {C : Category ℓC ℓC'} {a b} {f g : C [ a , b ]}
  (eq : Equalizer C f g) where
  private
    module C = Category C
  module eqzue = UniversalElementNotation eq
  open eqzue

  vert : C.ob
  vert = vertex

  eqπ : C [ vert , a ]
  eqπ = element .fst

  eqπ-eq : eqπ C.⋆ f ≡ eqπ C.⋆ g
  eqπ-eq = element .snd

  eqIntro : ∀ {Γ} (h : C [ Γ , a ]) → h C.⋆ f ≡ h C.⋆ g → C [ Γ , vert ]
  eqIntro h p = intro (h , p)

module EqualizersNotation {C : Category ℓC ℓC'} (eqs : Equalizers C) where
  private
    module C = Category C

  Eqz : ∀ {a b} (f g : C [ a , b ]) → C.ob
  Eqz f g = eqs f g .UniversalElement.vertex

  module _ {a b} {f g : C [ a , b ]} where
    open EqualizerNotation (eqs f g) hiding (vert; module eqzue) public

  module eqzue {a b} (f g : C [ a , b ]) = EqualizerNotation.eqzue (eqs f g)
