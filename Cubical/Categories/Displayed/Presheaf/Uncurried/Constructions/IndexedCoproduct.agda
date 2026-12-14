{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedCoproduct
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.IndexedCoproduct.Base
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Displayed.Base
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct

private
  variable
    ℓ ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  ⊕Tyᴰ : {X : Type ℓ} {c : X → C.ob} (aᴰ : ∀ x → Cᴰ.ob[ c x ]) → ⊕Ty C c
    → Type _
  ⊕Tyᴰ = &Tyᴰ (Cᴰ ^opᴰ)

  IndexedCoproductsᴰ : IndexedCoproducts C ℓ → Type _
  IndexedCoproductsᴰ = IndexedProductsᴰ (Cᴰ ^opᴰ)

  ⊕Tyⱽ : {X : Type ℓ} {c : C.ob} (aᴰ : X → Cᴰ.ob[ c ]) → Type _
  ⊕Tyⱽ = &Tyⱽ (Cᴰ ^opᴰ)

  IndexedCoproductsⱽ : (ℓ : Level) → Type _
  IndexedCoproductsⱽ = IndexedProductsⱽ (Cᴰ ^opᴰ)

module ⊕TyᴰNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {X : Type ℓ} {c : X → C .Category.ob} {aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ (c x)}
  (Σc : ⊕Ty C c) (Σᴰaᴰ : ⊕Tyᴰ Cᴰ aᴰ Σc)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Σc = ⊕TyNotation c Σc
    module Σᴰ = &TyᴰNotation {Cᴰ = Cᴰ ^opᴰ} Σc Σᴰaᴰ

  vertᴰ : Cᴰ.ob[ Σc.vert ]
  vertᴰ = Σᴰ.vertᴰ

  injᴰ : ∀ x → Cᴰ [ Σc.inj x ][ aᴰ x , vertᴰ ]
  injᴰ = Σᴰ.appᴰ

  caseᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → C [ c x , Γ ]}
    → (∀ x → Cᴰ [ f x ][ aᴰ x , Γᴰ ])
    → Cᴰ [ Σc.case f ][ vertᴰ , Γᴰ ]
  caseᴰ = Σᴰ.ldaᴰ

  ⊕βᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → C [ c x , Γ ]}
    → (fᴰ : ∀ x → Cᴰ [ f x ][ aᴰ x , Γᴰ ])
    → ∀ x → (injᴰ x Cᴰ.⋆ᴰ caseᴰ fᴰ) Cᴰ.∫≡ fᴰ x
  ⊕βᴰ = Σᴰ.&βᴰ

  ⊕ηᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Σc.vert , Γ ]}
    → (fᴰ : Cᴰ [ f ][ vertᴰ , Γᴰ ])
    → fᴰ Cᴰ.∫≡ caseᴰ (λ x → injᴰ x Cᴰ.⋆ᴰ fᴰ)
  ⊕ηᴰ = Σᴰ.&ηᴰ

  cong-caseᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f g : ∀ x → C [ c x , Γ ]}
    {fᴰ : ∀ x → Cᴰ [ f x ][ aᴰ x , Γᴰ ]} {gᴰ : ∀ x → Cᴰ [ g x ][ aᴰ x , Γᴰ ]}
    → (∀ x → fᴰ x Cᴰ.∫≡ gᴰ x)
    → caseᴰ fᴰ Cᴰ.∫≡ caseᴰ gᴰ
  cong-caseᴰ = Σᴰ.cong-ldaᴰ

  ⊕extᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f g : C [ Σc.vert , Γ ]}
    {fᴰ : Cᴰ [ f ][ vertᴰ , Γᴰ ]} {gᴰ : Cᴰ [ g ][ vertᴰ , Γᴰ ]}
    → (∀ x → (injᴰ x Cᴰ.⋆ᴰ fᴰ) Cᴰ.∫≡ (injᴰ x Cᴰ.⋆ᴰ gᴰ))
    → fᴰ Cᴰ.∫≡ gᴰ
  ⊕extᴰ = Σᴰ.&extᴰ

module IndexedCoproductsᴰNotation {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (⊕s : IndexedCoproducts C ℓ) (⊕sᴰ : IndexedCoproductsᴰ Cᴰ ⊕s)
  where
  ⊕ᴰ : ∀ (X : hSet ℓ) {c : ⟨ X ⟩ → C .Category.ob}
    → (∀ x → Categoryᴰ.ob[_] Cᴰ (c x))
      → Categoryᴰ.ob[_] Cᴰ (⊕s X c .UniversalElement.vertex)
  ⊕ᴰ X aᴰ = ⊕sᴰ X aᴰ .fst

  module _ (X : hSet ℓ) {c : ⟨ X ⟩ → C .Category.ob}
    {aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ (c x)} where
    open ⊕TyᴰNotation (⊕s X c) (⊕sᴰ X aᴰ) hiding (vertᴰ) public

module ⊕TyⱽNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {X : Type ℓ} {c : C .Category.ob} {aᴰ : X → Categoryᴰ.ob[_] Cᴰ c}
  (Σⱽaᴰ : ⊕Tyⱽ Cᴰ aᴰ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Σⱽ = &TyⱽNotation {Cᴰ = Cᴰ ^opᴰ} Σⱽaᴰ

  vertⱽ : Cᴰ.ob[ c ]
  vertⱽ = Σⱽ.vertⱽ

  caseⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ c , Γ ]}
    → (∀ x → Cᴰ [ f ][ aᴰ x , Γᴰ ])
    → Cᴰ [ f ][ vertⱽ , Γᴰ ]
  caseⱽ = Σⱽ.ldaⱽ

  inj⋆ⱽ_ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ c , Γ ]}
    → Cᴰ [ f ][ vertⱽ , Γᴰ ] → ∀ x → Cᴰ [ f ][ aᴰ x , Γᴰ ]
  inj⋆ⱽ_ = Σⱽ._⋆appⱽ_

  injⱽ : ∀ x → Cᴰ [ C.id ][ aᴰ x , vertⱽ ]
  injⱽ = Σⱽ.appⱽ

  ⊕βⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ c , Γ ]}
    → (fᴰ : ∀ x → Cᴰ [ f ][ aᴰ x , Γᴰ ])
    → ∀ x → (inj⋆ⱽ caseⱽ fᴰ) x ≡ fᴰ x
  ⊕βⱽ = Σⱽ.&βⱽ

  ⊕ηⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ c , Γ ]}
    → (fᴰ : Cᴰ [ f ][ vertⱽ , Γᴰ ])
    → fᴰ ≡ caseⱽ (inj⋆ⱽ fᴰ)
  ⊕ηⱽ = Σⱽ.&ηⱽ

module IndexedCoproductsⱽNotation {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (⊕sⱽ : IndexedCoproductsⱽ Cᴰ ℓ)
  where
  ⊕ⱽ : ∀ (X : hSet ℓ) {c : C .Category.ob}
    → (⟨ X ⟩ → Categoryᴰ.ob[_] Cᴰ c) → Categoryᴰ.ob[_] Cᴰ c
  ⊕ⱽ X aᴰ = ⊕sⱽ X aᴰ .fst

  module _ (X : hSet ℓ) {c : C .Category.ob} {aᴰ : ⟨ X ⟩ → Categoryᴰ.ob[_] Cᴰ c}
    where
    open ⊕TyⱽNotation (⊕sⱽ X aᴰ) hiding (vertⱽ) public
